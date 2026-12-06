//! Optional observations for CLI routing. No observation grants acceptance.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use std::cell::RefCell;

use super::{
    Error,
    native_context::{Mode, VerificationMode},
};

#[derive(Default)]
pub struct Trace {
    pub requests: Vec<Request>,
    pub omitted: usize,
}

pub struct Request {
    pub identity: String,
    pub subject: Option<String>,
    pub obligation: String,
    pub edition: Option<u32>,
    pub scope: Option<&'static str>,
    pub decision: &'static str,
    pub diagnostic: Option<&'static str>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

pub fn capture<T>(action: impl FnOnce() -> T) -> (T, Trace) {
    struct Restore(Option<Trace>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.replace(self.0.take());
        }
    }

    let _restore = Restore(ACTIVE.replace(Some(Trace::default())));
    let result = action();
    (result, ACTIVE.take().expect("active trace"))
}

pub(super) fn pending(
    identity: &str,
    mode: impl Into<VerificationMode>,
    packet: &[u8],
) -> Option<Request> {
    ACTIVE.with_borrow_mut(|active| {
        let trace = active.as_mut()?;
        if trace.requests.len() >= 128 {
            trace.omitted += 1;
            return None;
        }
        let mode = mode.into();
        let source = if mode.base == Mode::OpenQasmPlacement {
            packet.strip_prefix(b"QTP1").and_then(|body| {
                let length = word(body, 0)? as usize;
                body.get(12..12usize.checked_add(length)?)
            })
        } else {
            Some(packet)
        };
        let envelope = source.and_then(|source| source.strip_prefix(b"QLV3"));
        let subject = envelope
            .and_then(|source| source.get(24..24usize.checked_add(word(source, 8)? as usize)?))
            .map(crate::digest::sha256);
        let scope = match envelope.and_then(|source| word(source, 4)) {
            Some(0) => Some("inspection"),
            Some(1) => Some("execution"),
            Some(2) => Some("caller"),
            _ => None,
        };
        Some(Request {
            identity: identity.to_owned(),
            subject,
            obligation: mode.argument().into_owned(),
            edition: envelope.and_then(|source| word(source, 0)),
            scope,
            decision: mode.base.status(),
            diagnostic: None,
        })
    })
}

fn word(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        bytes.get(offset..offset + 4)?.try_into().ok()?,
    ))
}

pub(super) fn finish(mut trace: Request, error: Option<&Error>) {
    if let Some(error) = error {
        trace.decision = "failed";
        trace.diagnostic = Some(error.code);
    }
    ACTIVE.with_borrow_mut(|active| {
        if let Some(active) = active {
            active.requests.push(trace);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::{Error, Mode, capture, finish, pending};

    #[test]
    fn malformed_placement_headers_keep_the_requests_and_diagnostics() {
        let mut overlong = [0; 16];
        overlong[..4].copy_from_slice(b"QTP1");
        overlong[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        let packets = [("short", b"QTP1".as_slice()), ("overlong", &overlong)];
        let error = Error::format("invalid placement header");

        let (_, trace) = capture(|| {
            for (identity, packet) in packets {
                let request = pending(identity, Mode::OpenQasmPlacement, packet).unwrap();
                finish(request, Some(&error));
            }
        });

        assert_eq!(trace.omitted, 0);
        assert_eq!(trace.requests.len(), packets.len());
        for (request, (identity, _)) in trace.requests.iter().zip(packets) {
            assert_eq!(request.identity, identity);
            assert_eq!(request.obligation, Mode::OpenQasmPlacement.argument());
            assert_eq!(request.subject, None);
            assert_eq!(request.edition, None);
            assert_eq!(request.scope, None);
            assert_eq!(request.decision, "failed");
            assert_eq!(request.diagnostic, Some(error.code));
        }
    }

    #[test]
    fn placement_trace_reads_the_nested_source_envelope() {
        let source = [
            b"QLV3".as_slice(),
            &2026u32.to_le_bytes(),
            &1u32.to_le_bytes(),
            &3u32.to_le_bytes(),
            &[0; 12],
            b"raw",
        ]
        .concat();
        let packet = [
            b"QTP1".as_slice(),
            &(source.len() as u32).to_le_bytes(),
            &[0; 8],
            &source,
        ]
        .concat();
        let (_, trace) = capture(|| {
            let request = pending("placement", Mode::OpenQasmPlacement, &packet).unwrap();
            finish(request, None);
        });

        assert_eq!(trace.omitted, 0);
        assert_eq!(trace.requests.len(), 1);
        let request = &trace.requests[0];
        assert_eq!(request.subject, Some(crate::digest::sha256(b"raw")));
        assert_eq!(request.edition, Some(2026));
        assert_eq!(request.scope, Some("execution"));
        assert_eq!(request.diagnostic, None);
    }
}
