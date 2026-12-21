//! Host transport capacities, separate from native acceptance/exact-work budgets.
//! These fixed response ceilings preserve the existing wire compatibility limits;
//! they are neither producer allowances nor program resource certificates.
use std::time::Duration;

/// Finite and hierarchical adapters select named transport profiles. An
/// arithmetic/acceptance work count cannot be passed as bytes to this API.
#[derive(Clone, Copy)]
pub(crate) struct TransportLimits {
    timeout: Duration,
    response_bytes: usize,
}

impl TransportLimits {
    pub(crate) const FINITE: Self = Self {
        timeout: Duration::from_secs(60),
        response_bytes: 256,
    };
    pub(crate) const HIERARCHY_INSPECTION: Self = Self {
        timeout: Duration::from_secs(60),
        response_bytes: 1_100_000,
    };
    pub(crate) const HIERARCHY_REQUEST: Self = Self {
        timeout: Duration::from_secs(60),
        response_bytes: 2_200_000,
    };

    /// The source evidence response can carry three digests and a typed locator.
    /// The common request digest has its own allowance in the outer framing.
    pub(in crate::interchange) fn with_source_evidence(self, qmatch: bool) -> Self {
        Self {
            // The v5 Meaning locator can include four colon-separated u32 offsets/indices.
            response_bytes: if qmatch { 337 } else { 300 },
            ..self
        }
    }

    #[cfg(test)]
    pub(crate) fn invoke<T>(
        self,
        executable: &std::path::Path,
        packet: Vec<u8>,
        mode: &str,
        decode: impl FnOnce(&[u8]) -> super::Result<T>,
    ) -> super::Result<T> {
        super::invoke(
            executable,
            packet,
            mode,
            self.timeout,
            self.response_bytes,
            decode,
        )
    }

    /// Keep the decision separate until framing, identity and status agree.
    pub(in crate::interchange) fn invoke_decision<T>(
        self,
        executable: &std::path::Path,
        packet: Vec<u8>,
        mode: &str,
        decode: impl FnOnce(&[u8]) -> super::Result<super::Reply<T>>,
    ) -> super::Result<T> {
        let reply = super::invoke_reply(
            executable,
            packet,
            mode,
            self.timeout,
            self.response_bytes,
            decode,
        );
        super::classify_reply(executable, reply)?.map_err(|rejection| rejection.diagnostic)
    }

    pub(in crate::interchange) fn invoke_reply_with_work<T>(
        self,
        executable: &std::path::Path,
        packet: Vec<u8>,
        mode: &str,
        work: usize,
        decode: impl FnOnce(&[u8]) -> super::Result<super::Reply<T>>,
    ) -> super::Result<super::Reply<T>> {
        super::invoke_reply_with_work(
            executable,
            packet,
            mode,
            self.timeout,
            self.response_bytes,
            work,
            decode,
        )
    }

    // Test deadlines may be shorter without changing any production profile.
    #[cfg(test)]
    pub(crate) fn with_timeout(self, timeout: Duration) -> Self {
        Self { timeout, ..self }
    }
}
