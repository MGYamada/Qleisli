//! Host process transport, shared by finite and hierarchical native requests.
//! Unix invocations own a process group; nonblocking pipes need no IO threads.
//! This cleans up ordinary descendants, not executables that escape their group.
use std::cell::RefCell;
use std::io::{Read, Write};
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::{Error, Result, native_context::Mode};

mod limits;
pub(crate) use limits::TransportLimits;

#[cfg(unix)]
mod stream;

thread_local! {
    static PROJECT: RefCell<Option<Project>> = const { RefCell::new(None) };
}

/// A compilation or execution owns one lazy transport for its checker.
/// Dropping a failed operation kills its worker and restores the outer scope.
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
        Self::for_checker(path)
    }

    // Execution already holds the canonical path from the original check.
    pub(super) fn for_checker(path: &Path) -> Self {
        let project = Project {
            executable: path.to_owned(),
            #[cfg(unix)]
            transport: stream::Transport::Unknown,
            first_error: None,
        };
        let prior = PROJECT.with(|scope| scope.replace(Some(project)));
        Self {
            prior,
            active: true,
            thread: PhantomData,
        }
    }

    /// Caller-provided randomness may itself invoke the checker. Keep those
    /// requests separate, restoring the batch transport even on unwind.
    pub(super) fn outside<T>(&self, f: impl FnOnce() -> T) -> T {
        let _restore = Self {
            prior: PROJECT.with(|scope| scope.take()),
            active: true,
            thread: PhantomData,
        };
        f()
    }

    fn leave(&mut self) -> Option<Project> {
        if !self.active {
            return None;
        }
        self.active = false;
        PROJECT.with(|scope| scope.replace(self.prior.take()))
    }

    pub(crate) fn transport_error(&self) -> Option<Error> {
        PROJECT.with_borrow(|scope| {
            scope
                .as_ref()?
                .first_error
                .as_ref()
                .filter(|error| matches!(error.code, "io" | "kernel"))
                .cloned()
        })
    }

    pub(crate) fn finish(mut self) -> Result<()> {
        let project = self.leave().expect("active checker session");
        #[cfg(unix)]
        project.transport.finish()?;
        #[cfg(not(unix))]
        drop(project);
        Ok(())
    }
}

impl Drop for ProjectRequests {
    fn drop(&mut self) {
        let _ = self.leave();
    }
}

struct Project {
    executable: PathBuf,
    #[cfg(unix)]
    transport: stream::Transport,
    first_error: Option<Error>,
}

// Evidence adapters can reduce failures to a public ContractError containing
// only text. Keep the first typed failure for this compilation and executable.
// Optional diagnostic requests after a refusal must not replace its category.
pub(in crate::interchange) fn record_failure(executable: &Path, error: &Error) {
    PROJECT.with_borrow_mut(|scope| {
        if let Some(project) = scope
            .as_mut()
            .filter(|project| executable == project.executable)
        {
            project.first_error.get_or_insert_with(|| error.clone());
        }
    });
}

// A child stays owned until group cleanup has completed. Taking it before
// reaping also disarms Drop, so cleanup never signals a number after reaping it.
struct Invocation(Option<Child>);

fn stop_descendants(child: &mut Child) {
    #[cfg(all(test, unix, not(any(target_os = "openbsd", target_os = "redox"))))]
    {
        use rustix::process::{Pid, WaitId, WaitIdOptions, waitid};
        let pid = Pid::from_raw(child.id() as i32).unwrap();
        // Assert at the actual cleanup site, including the success path: a
        // future wait-before-signal regression must fail before sending KILL.
        let status = waitid(
            WaitId::Pid(pid),
            WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT,
        );
        assert_ne!(status.err(), Some(rustix::io::Errno::CHILD));
    }
    #[cfg(unix)]
    if let Some(group) = rustix::process::Pid::from_raw(child.id() as i32) {
        let _ = rustix::process::kill_process_group(group, rustix::process::Signal::KILL);
    }
    let _ = child.kill();
}

impl Invocation {
    fn child(&mut self) -> &mut Child {
        self.0.as_mut().expect("unreaped native child")
    }

    fn finish(&mut self) -> std::io::Result<ExitStatus> {
        let mut child = self.0.take().expect("unreaped native child");
        stop_descendants(&mut child);
        child.wait()
    }

    fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        #[cfg(all(unix, not(any(target_os = "openbsd", target_os = "redox"))))]
        {
            use rustix::process::{Pid, WaitId, WaitIdOptions, waitid};
            let pid = Pid::from_raw(self.child().id() as i32).expect("native child PID");
            // WNOWAIT keeps an exited leader waitable and reserves its PID/PGID
            // until finish has stopped descendants and reaped the leader.
            match waitid(
                WaitId::Pid(pid),
                WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT,
            ) {
                Ok(Some(_)) => self.finish().map(Some),
                Ok(None) => Ok(None),
                Err(error) if error == rustix::io::Errno::INTR => Ok(None),
                Err(error) if error == rustix::io::Errno::CHILD => {
                    // An external reaper violates our child-ownership premise.
                    // Do not signal a number whose reservation is now unknown.
                    self.0.take();
                    Err(error.into())
                }
                Err(error) => Err(error.into()),
            }
        }
        #[cfg(any(not(unix), target_os = "openbsd", target_os = "redox"))]
        {
            let status = self.child().try_wait()?;
            if status.is_some() {
                self.0.take();
            }
            Ok(status)
        }
    }
}

impl Drop for Invocation {
    fn drop(&mut self) {
        if self.0.is_some() {
            let _ = self.finish();
        }
    }
}

#[cfg(test)]
pub(super) fn invoke<T>(
    executable: &Path,
    packet: Vec<u8>,
    mode: &str,
    timeout: Duration,
    maximum: usize,
    decode: impl FnOnce(&[u8]) -> Result<T>,
) -> Result<T> {
    invoke_reply(executable, packet, mode, timeout, maximum, |bytes| {
        decode(bytes).map(Ok)
    })?
    .map_err(|rejection| rejection.diagnostic)
}

pub(super) struct Rejection {
    pub code: &'static str,
    pub diagnostic: Error,
    pub locator: Option<super::native::source_evidence::Locator>,
}

pub(super) type Reply<T> = std::result::Result<T, Rejection>;

impl Rejection {
    pub(super) fn unlocated(diagnostic: Error) -> Self {
        Self {
            code: diagnostic.code,
            diagnostic,
            locator: None,
        }
    }
}

/// Only the outer error describes a failed exchange. A bound refusal
/// carrying "format" describes the request and keeps the checker's code.
pub(super) fn classify_reply<T>(executable: &Path, reply: Result<Reply<T>>) -> Result<Reply<T>> {
    let reply = reply.map_err(|mut error| {
        if error.code == "format" {
            error.code = "io";
        }
        error
    });
    match &reply {
        Err(error) => record_failure(executable, error),
        Ok(Err(rejection)) => record_failure(executable, &rejection.diagnostic),
        Ok(Ok(_)) => {}
    }
    reply
}

pub(super) fn invoke_reply<T>(
    executable: &Path,
    packet: Vec<u8>,
    mode: &str,
    timeout: Duration,
    maximum: usize,
    decode: impl FnOnce(&[u8]) -> Result<Reply<T>>,
) -> Result<Reply<T>> {
    invoke_reply_with_work(
        executable,
        packet,
        mode,
        timeout,
        maximum,
        crate::contract::DEFAULT_EXACT_WORK,
        decode,
    )
}

pub(super) fn invoke_reply_with_work<T>(
    executable: &Path,
    packet: Vec<u8>,
    mode: &str,
    timeout: Duration,
    maximum: usize,
    work: usize,
    decode: impl FnOnce(&[u8]) -> Result<Reply<T>>,
) -> Result<Reply<T>> {
    #[cfg(test)]
    if mode == "--test" {
        return invoke_raw(
            executable,
            &[mode, env!("CARGO_PKG_VERSION")],
            packet,
            timeout,
            maximum,
            decode,
        );
    }
    let obligation = super::native_context::VerificationMode::parse(mode)?;
    let version = env!("CARGO_PKG_VERSION").as_bytes();
    let selector = obligation.argument();
    let selector = selector.as_bytes();
    if packet.len() > 64 << 20 || version.len() > 64 || selector.len() > 64 {
        return Err(Error::limit(
            "verification request exceeds transport limits",
        ));
    }
    let mut request = Vec::with_capacity(16 + version.len() + selector.len() + packet.len());
    request.extend_from_slice(b"QLR1");
    let work = u32::try_from(work).map_err(|_| Error::limit("exact-work allowance exceeds u32"))?;
    request.extend_from_slice(&work.to_le_bytes());
    request.extend_from_slice(&(version.len() as u32).to_le_bytes());
    request.extend_from_slice(&(selector.len() as u32).to_le_bytes());
    request.extend_from_slice(version);
    request.extend_from_slice(selector);
    request.extend_from_slice(&packet);
    let identity = crate::digest::sha256(&request);
    let trace = super::verification_trace::pending(&identity, obligation, &packet);
    drop(packet);
    let frame = format!("qleisli.native-result 4\n{identity}\n");
    // Profile consumers interpret the same typed payload after the common
    // exact-request check. Only the response header changed their wire shape.
    let inner = b"qleisli.native-result 3\n";
    let result = invoke_verification(
        executable,
        request,
        timeout,
        maximum + frame.len() - inner.len(),
        |bytes| {
            let body = bytes.strip_prefix(frame.as_bytes()).ok_or_else(|| {
                Error::format("native response protocol or request identity differs")
            })?;
            if let Some(failure) = work_refusal(body, work as usize, obligation.base)? {
                return Ok(Err(failure));
            }
            let mut projected = Vec::with_capacity(inner.len() + body.len());
            projected.extend_from_slice(inner);
            projected.extend_from_slice(body);
            decode(&projected)
        },
    );
    if let Some(trace) = trace {
        let error = match &result {
            Ok(Ok(_)) => None,
            Ok(Err(rejection)) => Some(&rejection.diagnostic),
            Err(error) => Some(error),
        };
        super::verification_trace::finish(trace, error);
    }
    result
}

// Counts are diagnostics in a negative, request-bound reply. The process
// status, protocol, digest and every affirmative profile field are still
// checked independently. Never manufacture a charge from a bare limit.
fn work_refusal(body: &[u8], allowance: usize, mode: Mode) -> Result<Option<Rejection>> {
    let Some(rest) = body.strip_prefix(b"error\nlimit\n") else {
        return Ok(None);
    };
    let invalid = || Error::format("malformed native work refusal");
    let mut fields = std::str::from_utf8(rest)
        .map_err(|_| invalid())?
        .split('\n');
    let (name, limit, diagnostic, source) = match fields.next() {
        Some("exact_work") => (
            "native_exact",
            allowance,
            "native exact matrix work budget exhausted",
            false,
        ),
        Some("source_work")
            if !mode.supports_finite_selection()
                && !matches!(
                    mode,
                    Mode::FiniteCoefficient(_)
                        | Mode::EngineeringPure
                        | Mode::EngineeringPureTensor
                        | Mode::EngineeringInstrument
                ) =>
        {
            return Err(invalid());
        }
        Some("source_work") => (
            "native_source",
            crate::contract::DEFAULT_EXACT_WORK,
            "native project source work budget exhausted",
            true,
        ),
        _ => return Ok(None),
    };
    let decimal = |text: &str| {
        !text.is_empty()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text.len() == 1 || !text.starts_with('0'))
    };
    let used = fields
        .next()
        .filter(|text| decimal(text))
        .and_then(|text| text.parse::<usize>().ok())
        .filter(|n| *n <= limit)
        .ok_or_else(invalid)?;
    let requested = fields
        .next()
        .filter(|text| decimal(text))
        .ok_or_else(invalid)?;
    // Lean Nat is unbounded. A request larger than usize is certainly over
    // this allowance. Preserve the refusal and leave that field unknown.
    let next = requested.parse::<usize>().ok();
    // A wide pure-leaf contract additionally checks its ordinary root with
    // the smaller default allowance. A nested refusal need not exhaust the
    // outer request. The reply does not expose that separate root subtotal.
    let minimum = if mode == Mode::Contract {
        limit.min(crate::contract::DEFAULT_EXACT_WORK)
    } else {
        limit
    };
    if fields.next() != Some("")
        || fields.next().is_some()
        || next == Some(0)
        || next.is_some_and(|amount| amount <= minimum.saturating_sub(used))
    {
        return Err(invalid());
    }
    crate::frontend::work::request(name, "work_units", limit, used, Some(next), source);
    if source {
        let requested = next.map_or_else(|| "unknown".to_owned(), |n| n.to_string());
        return Ok(Some(Rejection::unlocated(Error::limit(format!(
            "{diagnostic}. Used {used} of {limit} source work units, next requested {requested}"
        )))));
    }
    Ok(Some(Rejection::unlocated(Error::limit(diagnostic))))
}

fn invoke_verification<T>(
    executable: &Path,
    request: Vec<u8>,
    timeout: Duration,
    maximum: usize,
    decode: impl FnOnce(&[u8]) -> Result<Reply<T>>,
) -> Result<Reply<T>> {
    #[cfg(unix)]
    if let Some(response) = stream::exchange(executable, &request, timeout, maximum)? {
        let result = decode(&response.bytes)
            .and_then(|reply| bind_status(reply, Some(response.status), Ok(())));
        if result.is_err() {
            stream::poison();
        }
        return result;
    }
    invoke_raw(
        executable,
        &["--verify-request"],
        request,
        timeout,
        maximum,
        decode,
    )
}

fn invoke_raw<T>(
    executable: &Path,
    arguments: &[&str],
    packet: Vec<u8>,
    timeout: Duration,
    maximum: usize,
    decode: impl FnOnce(&[u8]) -> Result<Reply<T>>,
) -> Result<Reply<T>> {
    let response = exchange_once(executable, arguments, packet, timeout, maximum)?;
    bind_status(
        decode(&response.bytes)?,
        response.status.code(),
        response.written,
    )
}

fn bind_status<T>(
    reply: Reply<T>,
    status: Option<i32>,
    written: std::io::Result<()>,
) -> Result<Reply<T>> {
    match reply {
        // The reply already binds the entire request by digest, even if the
        // checker closed its input before the host observed the write complete.
        Err(rejection) if status == Some(1) => Ok(Err(rejection)),
        Err(_) => Err(Error::new(
            "io",
            "Lean native rejection and process status disagree",
        )),
        Ok(_) if status != Some(0) => Err(Error::new(
            "io",
            "failed Lean native checker returned acceptance",
        )),
        Ok(result) => {
            written.map_err(|e| Error::new("io", format!("native input failed: {e}")))?;
            Ok(Ok(result))
        }
    }
}

fn spawn(executable: &Path, arguments: &[&str]) -> Result<(Invocation, ChildStdin, ChildStdout)> {
    // rustix cannot provide a non-reaping wait on these Unix targets. Reject
    // before spawning rather than signal an unreserved process-group number.
    if cfg!(all(unix, any(target_os = "openbsd", target_os = "redox"))) {
        return Err(Error::new(
            "unsupported",
            "native process-group cleanup requires a non-reaping wait on this platform",
        ));
    }

    // Resolve relative selections in the caller's directory before fixing the
    // child's directory. Keep the selected link name and avoid PATH lookup.
    let executable = std::path::absolute(executable)
        .map_err(|e| Error::new("io", format!("cannot resolve Lean checker: {e}")))?;
    let mut command = Command::new(&executable);
    command
        .current_dir(
            executable
                .ancestors()
                .last()
                .expect("absolute checker path"),
        )
        .env_clear()
        .env("LEAN_ABORT_ON_PANIC", "1")
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    super::packaged::prepare_spawn(&executable)?;
    let mut child =
        Invocation(Some(command.spawn().map_err(|e| {
            Error::new("io", format!("cannot start Lean native checker: {e}"))
        })?));
    let stdin = child.child().stdin.take().expect("piped stdin");
    let stdout = child.child().stdout.take().expect("piped stdout");
    Ok((child, stdin, stdout))
}

struct ProcessReply {
    bytes: Vec<u8>,
    written: std::io::Result<()>,
    status: ExitStatus,
}

fn exchange_once(
    executable: &Path,
    arguments: &[&str],
    packet: Vec<u8>,
    timeout: Duration,
    maximum: usize,
) -> Result<ProcessReply> {
    let (mut child, stdin, stdout) = spawn(executable, arguments)?;
    let deadline = Instant::now() + timeout;
    #[cfg(unix)]
    let (bytes, written) = {
        use rustix::event::{PollFd, PollFlags};

        nonblocking(&stdin)?;
        nonblocking(&stdout)?;
        let mut stdin = Some(stdin);
        let mut stdout = stdout;
        let mut offset = 0;
        let mut written = Ok(());
        let mut bytes = Vec::new();
        let mut eof = false;
        loop {
            let before = (offset, bytes.len());
            if let Some(pipe) = &mut stdin {
                if offset < packet.len() {
                    match pipe.write(&packet[offset..]) {
                        Ok(0) => {
                            written = Err(std::io::ErrorKind::WriteZero.into());
                            stdin = None;
                        }
                        Ok(count) => offset += count,
                        Err(e)
                            if matches!(
                                e.kind(),
                                std::io::ErrorKind::WouldBlock | std::io::ErrorKind::Interrupted
                            ) => {}
                        Err(e) => {
                            written = Err(e);
                            stdin = None;
                        }
                    }
                }
                if offset == packet.len() {
                    stdin = None;
                }
            }
            if !eof {
                let mut buffer = [0; 8192];
                let count = buffer.len().min(maximum + 1 - bytes.len());
                match stdout.read(&mut buffer[..count]) {
                    Ok(0) => eof = true,
                    Ok(count) => bytes.extend_from_slice(&buffer[..count]),
                    Err(e)
                        if matches!(
                            e.kind(),
                            std::io::ErrorKind::WouldBlock | std::io::ErrorKind::Interrupted
                        ) => {}
                    Err(e) => return Err(Error::new("io", format!("native output failed: {e}"))),
                }
                if bytes.len() > maximum {
                    return Err(Error::limit("native response exceeds limit"));
                }
            }
            if eof && stdin.is_none() {
                break (bytes, written);
            }
            if before != (offset, bytes.len()) {
                time_remaining(deadline)?;
                continue;
            }
            let readable = PollFd::new(&stdout, PollFlags::IN);
            match (&stdin, eof) {
                (Some(pipe), false) => {
                    wait_for_pipes(&mut [readable, PollFd::new(pipe, PollFlags::OUT)], deadline)?;
                }
                (Some(pipe), true) => {
                    wait_for_pipes(&mut [PollFd::new(pipe, PollFlags::OUT)], deadline)?;
                }
                (None, _) => wait_for_pipes(&mut [readable], deadline)?,
            }
        }
    };
    // Other platforms retain the existing process/pipe trust assumption. Their
    // wait is bounded, but process-tree containment requires a platform job API.
    #[cfg(not(unix))]
    let (bytes, written) = {
        use std::sync::mpsc;
        let (tx, rx) = mpsc::channel();
        let (write_tx, write_rx) = mpsc::channel();
        std::thread::spawn(move || {
            let _ = write_tx.send({
                let mut stdin = stdin;
                stdin.write_all(&packet)
            });
        });
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let result = stdout
                .take((maximum + 1) as u64)
                .read_to_end(&mut bytes)
                .map(|_| bytes);
            let _ = tx.send(result);
        });
        let bytes = rx
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|_| Error::limit("Lean native checker timed out; no fallback"))?
            .map_err(|e| Error::new("io", format!("native output failed: {e}")))?;
        if bytes.len() > maximum {
            return Err(Error::limit("native response exceeds limit"));
        }
        let written = write_rx
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|_| Error::limit("Lean native checker timed out; no fallback"))?;
        (bytes, written)
    };
    let status = wait_for_exit(&mut child, deadline)?;
    Ok(ProcessReply {
        bytes,
        written,
        status,
    })
}

#[cfg(unix)]
fn nonblocking(fd: impl std::os::fd::AsFd) -> Result<()> {
    let flags = rustix::fs::fcntl_getfl(&fd)
        .map_err(|e| Error::new("io", format!("native pipe flags: {e}")))?;
    rustix::fs::fcntl_setfl(fd, flags | rustix::fs::OFlags::NONBLOCK)
        .map_err(|e| Error::new("io", format!("native nonblocking pipe: {e}")))
}

#[cfg(unix)]
fn time_remaining(deadline: Instant) -> Result<Duration> {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return Err(Error::limit("Lean native checker timed out; no fallback"));
    }
    Ok(remaining)
}

#[cfg(unix)]
fn wait_for_pipes(pipes: &mut [rustix::event::PollFd<'_>], deadline: Instant) -> Result<()> {
    use rustix::event::{Timespec, poll};

    let remaining = time_remaining(deadline)?;
    // Some Unix backends convert poll timeouts to a signed millisecond count.
    let timeout = Timespec::try_from(remaining.min(Duration::from_secs(60)))
        .expect("bounded native pipe poll timeout");
    match poll(pipes, Some(&timeout)) {
        Ok(_) | Err(rustix::io::Errno::INTR) => Ok(()),
        Err(error) => Err(Error::new(
            "io",
            format!("native pipe wait failed: {error}"),
        )),
    }
}

fn wait_for_exit(child: &mut Invocation, deadline: Instant) -> Result<ExitStatus> {
    loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|e| Error::new("io", format!("native wait failed: {e}")))?
        {
            return Ok(status);
        }
        if Instant::now() >= deadline {
            return Err(Error::limit("Lean native checker timed out; no fallback"));
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

#[cfg(all(test, unix, not(any(target_os = "openbsd", target_os = "redox"))))]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use std::os::unix::process::CommandExt;

    #[test]
    fn project_transport_diagnostics_preserve_the_first_failure_and_its_scope() {
        let mut checker = PathBuf::from("/bin/sh");
        let transport = Error::new("io", "unusable reply");
        let outer = ProjectRequests::enter(&mut checker);
        record_failure(Path::new("/another/checker"), &transport);
        assert!(outer.transport_error().is_none());
        {
            let inner = ProjectRequests::enter(&mut checker);
            record_failure(&checker, &transport);
            assert_eq!(inner.transport_error().as_ref(), Some(&transport));
        }
        assert!(outer.transport_error().is_none());
        outer.outside(|| record_failure(&checker, &transport));
        assert!(outer.transport_error().is_none());
        record_failure(&checker, &Error::format("bound refusal"));
        record_failure(&checker, &transport);
        assert!(outer.transport_error().is_none());
        outer.finish().unwrap();
    }

    #[test]
    fn work_refusals_are_canonical_bounded_and_never_positive() {
        let frame = |suffix: &str| {
            work_refusal(
                format!("error\nlimit\n{suffix}").as_bytes(),
                8,
                Mode::Ordinary,
            )
        };
        for invalid in [
            "exact_work\n",
            "exact_work\n8\n0\n",
            "exact_work\n0\n8\n",
            "exact_work\n9\n1\n",
            "exact_work\n08\n1\n",
            "exact_work\n8\n01\n",
            "exact_work\n8\n1",
            "exact_work\n8\n1\ntrailing\n",
            "source_work\n7\n2\n",
        ] {
            assert!(frame(invalid).is_err(), "{invalid:?}");
        }
        for valid in [
            "exact_work\n8\n1\n",
            "exact_work\n7\n2\n",
            "exact_work\n0\n99999999999999999999999999999\n",
            "source_work\n20000000\n1\n",
        ] {
            assert_eq!(frame(valid).unwrap().unwrap().code, "limit");
        }
        assert!(frame("").unwrap().is_none());
        let refusal = b"error\nlimit\nexact_work\n19999999\n2\n";
        let wide = crate::contract::WIDE_PURE_LEAF_EXACT_WORK;
        assert!(
            work_refusal(refusal, wide - 1, Mode::Contract)
                .unwrap()
                .is_some()
        );
        assert!(work_refusal(refusal, wide - 1, Mode::Hierarchy).is_err());
        assert!(work_refusal(b"error\nlimit\nexact_work\n1\n1\n", wide, Mode::Contract).is_err());
        assert!(
            work_refusal(
                b"error\nlimit\nsource_work\n20000000\n1\n",
                8,
                Mode::Hierarchy
            )
            .is_err()
        );
    }

    #[test]
    fn each_transport_profile_accepts_its_exact_byte_limit_and_rejects_one_more() {
        let executable = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/transport-limit.sh");
        for (limits, maximum) in [
            (TransportLimits::FINITE, 256),
            (TransportLimits::FINITE.with_source_evidence(false), 300),
            (TransportLimits::FINITE.with_source_evidence(true), 337),
            (TransportLimits::HIERARCHY_INSPECTION, 1_100_000),
            (TransportLimits::HIERARCHY_REQUEST, 2_200_000),
        ] {
            let limits = limits.with_timeout(Duration::from_secs(5));
            let accepted = limits
                .invoke(
                    &executable,
                    format!("{maximum}\n").into_bytes(),
                    "--test",
                    |bytes| Ok(bytes.len()),
                )
                .unwrap();
            assert_eq!(accepted, maximum);
            let refused = limits
                .invoke(
                    &executable,
                    format!("{}\n", maximum + 1).into_bytes(),
                    "--test",
                    |_| -> Result<()> { panic!("oversized reply reached decoder") },
                )
                .unwrap_err();
            assert_eq!(refused.code, "limit");
            assert_eq!(refused.message, "native response exceeds limit");
        }
    }

    #[test]
    fn exited_leader_remains_waitable_until_cleanup_and_disarms_after_reaping() {
        use rustix::process::{Pid, WaitId, WaitIdOptions, waitid};
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "exit 0"]).process_group(0);
        let mut invocation = Invocation(Some(command.spawn().unwrap()));
        let pid = Pid::from_raw(invocation.child().id() as i32).unwrap();
        let options = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        let deadline = Instant::now() + Duration::from_secs(2);
        while waitid(WaitId::Pid(pid), options).unwrap().is_none() {
            assert!(Instant::now() < deadline, "leader did not exit");
            std::thread::sleep(Duration::from_millis(1));
        }

        // Cleanup must leave the leader's PID reserved until the final wait.
        stop_descendants(invocation.child());
        assert!(waitid(WaitId::Pid(pid), options).unwrap().is_some());
        assert!(invocation.try_wait().unwrap().unwrap().success());
        assert!(invocation.0.is_none());
        assert!(matches!(
            waitid(WaitId::Pid(pid), options),
            Err(rustix::io::Errno::CHILD)
        ));
        // No PID remains owned: dropping the guard must perform no cleanup.
        drop(invocation);
    }

    #[test]
    fn failed_leader_cannot_authorize_a_successful_response() {
        let result = invoke(
            Path::new("/usr/bin/false"),
            vec![],
            "--test",
            Duration::from_secs(2),
            256,
            |_| Ok(()),
        );
        assert_eq!(result.unwrap_err().code, "io");
    }

    #[test]
    fn inherited_pipes_do_not_leave_descendants_or_transport_threads() {
        let root = std::env::temp_dir().join(format!(
            "qleisli-process-tree-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir(&root).unwrap();
        struct Cleanup(std::path::PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(root.clone());
        let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v029/process-tree.sh");
        let pidfile = root.join("pid");
        // Test code is immutable even while other library tests fork. A link
        // supplies the private directory and case without executable writes.
        for case in ["exit", "wait"] {
            let executable = root.join(case);
            symlink(&fixture, &executable).unwrap();
            let start = Instant::now();
            let error = invoke(
                &executable,
                vec![0; 131072],
                "--test",
                Duration::from_secs(2),
                256,
                |_| Ok(()),
            )
            .unwrap_err();
            assert_eq!(error.code, "limit");
            assert!(start.elapsed() < Duration::from_secs(4));
            let pid = std::fs::read_to_string(&pidfile).unwrap();
            let deadline = Instant::now() + Duration::from_secs(2);
            loop {
                let status = Command::new("ps")
                    .args(["-p", pid.trim(), "-o", "stat="])
                    .output()
                    .unwrap();
                assert!(status.stderr.is_empty(), "ps failed: {status:?}");
                let state = String::from_utf8(status.stdout).unwrap();
                if state.trim().is_empty() || state.trim().starts_with('Z') {
                    break;
                }
                assert!(
                    Instant::now() < deadline,
                    "descendant {} still running: {state}",
                    pid.trim()
                );
                std::thread::sleep(Duration::from_millis(10));
            }
            // Unix transport uses no reader/writer threads; inherited handles
            // therefore cannot retain detached transport threads after return.
        }
        let executable = root.join("ok");
        symlink(&fixture, &executable).unwrap();
        assert_eq!(
            invoke(
                &executable,
                vec![1; 16384],
                "--test",
                Duration::from_secs(2),
                256,
                |bytes| Ok(bytes.to_vec())
            )
            .unwrap(),
            b"ok\n"
        );
    }
}
