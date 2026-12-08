//! Private identity metadata on a request-correlated native refusal.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use crate::digest::{Sha256, sha256};
use crate::interchange::{Error, Result, json, sources};

const HEADER: &[u8] = b"qleisli.native-result 3\nerror\ndecoded_view\n";

#[derive(Debug)]
pub(in crate::interchange) struct IdentityLocator {
    request: String,
    artifact: String,
    snapshot: String,
}

impl IdentityLocator {
    pub(super) fn read(bytes: &[u8]) -> Result<Option<Self>> {
        let Some(extra) = bytes.strip_prefix(HEADER) else {
            return Ok(None);
        };
        if extra.is_empty() {
            return Ok(None);
        }
        let text = std::str::from_utf8(extra)
            .map_err(|_| Error::format("invalid native source evidence locator UTF-8"))?;
        let fields: Vec<_> = text.split('\n').collect();
        let [
            "qleisli.source-evidence-locator 1",
            request,
            artifact,
            snapshot,
            "invalid_evidence",
            "identity",
            "-",
            "",
        ] = fields.as_slice()
        else {
            return Err(Error::format("malformed native source evidence locator"));
        };
        if [request, artifact, snapshot].iter().any(|value| {
            value.len() != 64
                || !value
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        }) {
            return Err(Error::format(
                "invalid native source evidence locator digest",
            ));
        }
        Ok(Some(Self {
            request: (*request).into(),
            artifact: (*artifact).into(),
            snapshot: (*snapshot).into(),
        }))
    }

    pub(super) fn matches(&self, artifact: &[u8], request: &[u8]) -> Result<bool> {
        if self.request != sha256(request) {
            return Err(Error::format(
                "native source evidence request identity differs",
            ));
        }
        Ok(self.artifact == sha256(artifact)
            && snapshot_digest(artifact).is_some_and(|digest| digest == self.snapshot))
    }
}

fn snapshot_digest(artifact: &[u8]) -> Option<String> {
    let document = json::parse(artifact).ok()?;
    let rows = sources(document.field("sources").ok()?).ok()?;
    let mut digest = Sha256::new();
    digest.update(b"qleisli.source-evidence-snapshot-v1\0");
    for (name, source) in rows {
        for value in [name, source] {
            digest.update(&u32::try_from(value.len()).ok()?.to_le_bytes());
            digest.update(value.as_bytes());
        }
    }
    Some(digest.finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_locator_requires_exact_framing_and_a_unique_original_snapshot() {
        let request = b"typed request";
        let ambiguous = br#"{"sources":[{"path":"main","text":"a"},{"path":"main","text":"a"}]}"#;
        let other = br#"{"sources":[{"path":"main","text":"b"}]}"#;
        let request_digest = sha256(request);
        let artifact_digest = sha256(ambiguous);
        let snapshot = snapshot_digest(other).unwrap();
        let text = format!(
            "qleisli.native-result 3\nerror\ndecoded_view\nqleisli.source-evidence-locator 1\n{request_digest}\n{artifact_digest}\n{snapshot}\ninvalid_evidence\nidentity\n-\n"
        );
        assert!(IdentityLocator::read(HEADER).unwrap().is_none());
        let locator = IdentityLocator::read(text.as_bytes()).unwrap().unwrap();
        assert!(!locator.matches(ambiguous, request).unwrap());
        for malformed in [
            text.replace("locator 1", "locator 2"),
            text.replace("invalid_evidence\n", ""),
            text.replace(&request_digest, "01"),
            format!("{text}trailing\n"),
        ] {
            assert!(IdentityLocator::read(malformed.as_bytes()).is_err());
        }
    }
}
