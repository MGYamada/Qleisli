//! One bounded checker session at a time per project compilation.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use std::cell::RefCell;
use std::io::{self, Read, Write};
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::process::{ChildStdin, ChildStdout};
use std::rc::Rc;
use std::time::{Duration, Instant};

use rustix::event::{PollFd, PollFlags};

use super::{
    Error, Invocation, Result, exchange_once, nonblocking, spawn, time_remaining, wait_for_exit,
    wait_for_pipes,
};

const STREAM: &str = "--verify-request-stream";
const FRAME_LIMIT: usize = 256;
const LEGACY_USAGE: &[u8] = concat!(
    "{\"format\":\"qleisli.kernel-result\",\"version\":1,\"profile\":\"phase256-word-v1\",",
    "\"accepted\":false,\"code\":\"usage\",\"stage\":\"usage\"}\n",
)
.as_bytes();

thread_local! {
    static PROJECT: RefCell<Option<Project>> = const { RefCell::new(None) };
}

/// All ordinary and hierarchical calls for the selected checker use this
/// compilation's session. Checkers explicitly selected elsewhere are separate.
/// Dropping a failed compilation kills its worker and restores an outer scope.
pub(crate) struct ProjectRequests {
    prior: Option<Project>,
    active: bool,
    thread: PhantomData<Rc<()>>,
}

impl ProjectRequests {
    pub(crate) fn enter(path: &mut PathBuf) -> Self {
        // All project calls and the handles they produce must keep the same
        // resolved checker even if the original selection is a symlink.
        if let Ok(absolute) = std::fs::canonicalize(&*path) {
            *path = absolute;
        }
        let project = Project {
            executable: path.clone(),
            transport: Transport::Unknown,
        };
        let prior = PROJECT.with(|scope| scope.replace(Some(project)));
        Self {
            prior,
            active: true,
            thread: PhantomData,
        }
    }

    fn leave(&mut self) -> Option<Project> {
        if !self.active {
            return None;
        }
        self.active = false;
        PROJECT.with(|scope| scope.replace(self.prior.take()))
    }

    pub(crate) fn finish(mut self) -> Result<()> {
        match self.leave().expect("active compilation").transport {
            Transport::Stream(Some(worker)) => worker.finish(),
            Transport::Failed => Err(Error::new("io", "Lean native request stream failed")),
            _ => Ok(()),
        }
    }
}

impl Drop for ProjectRequests {
    fn drop(&mut self) {
        let _ = self.leave();
    }
}

struct Project {
    executable: PathBuf,
    transport: Transport,
}

enum Transport {
    Unknown,
    SingleRequest,
    Stream(Option<Worker>),
    Failed,
}

impl Project {
    fn exchange(
        &mut self,
        packet: &[u8],
        timeout: Duration,
        maximum: usize,
    ) -> Result<Option<Frame>> {
        if matches!(self.transport, Transport::Unknown) {
            // A clean empty stream advertises framing support without asking
            // for a decision. A legacy kernel explicitly rejects the option.
            let probe = exchange_once(
                &self.executable,
                &[STREAM],
                Vec::new(),
                timeout,
                LEGACY_USAGE.len(),
            )?;
            self.transport = match (probe.status.code(), probe.bytes.as_slice(), probe.written) {
                (Some(0), [], Ok(())) => Transport::Stream(None),
                (Some(2), LEGACY_USAGE, Ok(())) => Transport::SingleRequest,
                _ => {
                    return Err(Error::new(
                        "io",
                        "invalid Lean native stream capability reply",
                    ));
                }
            };
        }
        let worker = match &mut self.transport {
            Transport::Stream(worker) => worker,
            Transport::SingleRequest => return Ok(None),
            Transport::Failed => return Err(Error::new("io", "Lean native request stream failed")),
            Transport::Unknown => unreachable!("checker capability was selected"),
        };
        if worker
            .as_ref()
            .is_some_and(|worker| worker.frames == FRAME_LIMIT)
        {
            worker.take().expect("full session").finish()?;
        }
        if worker.is_none() {
            *worker = Some(Worker::start(&self.executable, timeout)?);
        }
        worker
            .as_mut()
            .expect("started worker")
            .exchange(packet, timeout, maximum)
            .map(Some)
    }
}

pub(super) fn exchange(
    executable: &Path,
    packet: &[u8],
    timeout: Duration,
    maximum: usize,
) -> Result<Option<Frame>> {
    PROJECT.with(|scope| {
        let mut scope = scope.borrow_mut();
        let Some(project) = scope
            .as_mut()
            .filter(|project| executable == project.executable)
        else {
            return Ok(None);
        };
        let result = project.exchange(packet, timeout, maximum);
        if result.is_err() {
            project.transport = Transport::Failed;
        }
        result
    })
}

pub(super) fn poison() {
    PROJECT.with_borrow_mut(|scope| {
        scope
            .as_mut()
            .expect("stream request has a scope")
            .transport = Transport::Failed;
    });
}

pub(super) struct Frame {
    pub(super) status: i32,
    pub(super) bytes: Vec<u8>,
}

struct Worker {
    child: Invocation,
    stdin: ChildStdin,
    stdout: ChildStdout,
    frames: usize,
    timeout: Duration,
}

impl Worker {
    fn start(executable: &Path, timeout: Duration) -> Result<Self> {
        let (child, stdin, stdout) = spawn(executable, &[STREAM])?;
        nonblocking(&stdin)?;
        nonblocking(&stdout)?;
        Ok(Self {
            child,
            stdin,
            stdout,
            frames: 0,
            timeout,
        })
    }

    fn exchange(&mut self, packet: &[u8], timeout: Duration, maximum: usize) -> Result<Frame> {
        self.timeout = timeout;
        let deadline = Instant::now() + timeout;
        let length = u32::try_from(packet.len())
            .map_err(|_| Error::limit("native stream request length"))?;
        write(&mut self.stdin, &length.to_le_bytes(), deadline)?;
        write(&mut self.stdin, packet, deadline)?;
        let mut header = [0; 5];
        read_exact(&mut self.stdout, &mut header, deadline)?;
        let status = header[0].into();
        let length = u32::from_le_bytes(header[1..].try_into().expect("frame length")) as usize;
        if length > maximum {
            return Err(Error::limit("native response exceeds limit"));
        }
        if length == 0 || !matches!(status, 0 | 1) {
            return Err(Error::format("invalid Lean native reply frame"));
        }
        let mut bytes = vec![0; length];
        read_exact(&mut self.stdout, &mut bytes, deadline)?;
        self.frames += 1;
        Ok(Frame { status, bytes })
    }

    fn finish(self) -> Result<()> {
        let Self {
            mut child,
            stdin,
            mut stdout,
            timeout,
            ..
        } = self;
        let deadline = Instant::now() + timeout;
        drop(stdin);
        if read(&mut stdout, &mut [0], deadline)? != 0 {
            return Err(Error::format(
                "unexpected bytes after Lean native stream reply",
            ));
        }
        if !wait_for_exit(&mut child, deadline)?.success() {
            return Err(Error::new("io", "Lean native stream did not close cleanly"));
        }
        Ok(())
    }
}

fn read_exact(pipe: &mut ChildStdout, mut bytes: &mut [u8], deadline: Instant) -> Result<()> {
    while !bytes.is_empty() {
        let size = read(pipe, bytes, deadline)?;
        if size == 0 {
            return Err(Error::format("truncated Lean native reply frame"));
        }
        bytes = &mut bytes[size..];
    }
    Ok(())
}

fn read(pipe: &mut ChildStdout, bytes: &mut [u8], deadline: Instant) -> Result<usize> {
    loop {
        time_remaining(deadline)?;
        match pipe.read(bytes) {
            Ok(size) => return Ok(size),
            Err(error) if interrupted(&error) => {
                wait_for_pipes(&mut [PollFd::new(&*pipe, PollFlags::IN)], deadline)?;
            }
            Err(error) => return Err(Error::new("io", format!("native output failed: {error}"))),
        }
    }
}

fn write(pipe: &mut ChildStdin, mut bytes: &[u8], deadline: Instant) -> Result<()> {
    while !bytes.is_empty() {
        time_remaining(deadline)?;
        match pipe.write(bytes) {
            Ok(0) => return Err(Error::new("io", "native input failed to make progress")),
            Ok(size) => bytes = &bytes[size..],
            Err(error) if interrupted(&error) => {
                wait_for_pipes(&mut [PollFd::new(&*pipe, PollFlags::OUT)], deadline)?;
            }
            Err(error) => return Err(Error::new("io", format!("native input failed: {error}"))),
        }
    }
    Ok(())
}

fn interrupted(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
    )
}
