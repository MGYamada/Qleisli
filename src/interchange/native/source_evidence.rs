//! Private request-correlated native refusal metadata.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use crate::digest::{Sha256, sha256};
use crate::interchange::{Error, Result, json, sources};

const IDENTITY_HEADER: &[u8] = b"qleisli.native-result 3\nerror\ndecoded_view\n";
const MEANING_HEADER: &[u8] = b"qleisli.native-result 3\nerror\ncontract\n";

#[derive(Debug)]
pub(in crate::interchange) struct Locator {
    request: String,
    artifact: String,
    snapshot: String,
    meaning: Option<MeaningOccurrence>,
}

#[derive(Debug)]
struct MeaningOccurrence {
    // The row in the original checked queue identifies the instantiation and duty.
    _queue_row: usize,
    source_row: usize,
    start: usize,
    end: usize,
    _missing_evidence: bool,
}

impl Locator {
    pub(super) fn read(bytes: &[u8]) -> Result<Option<Self>> {
        let (extra, meaning) = if let Some(extra) = bytes.strip_prefix(IDENTITY_HEADER) {
            (extra, false)
        } else if let Some(extra) = bytes.strip_prefix(MEANING_HEADER) {
            (extra, true)
        } else {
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
            class,
            obligation,
            occurrence,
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
        let meaning = match (meaning, *class, *obligation, *occurrence) {
            (false, "invalid_evidence", "identity", "-") => None,
            (true, class @ ("missing_evidence" | "invalid_evidence"), "meaning", occurrence) => {
                Some(MeaningOccurrence::read(
                    occurrence,
                    class == "missing_evidence",
                )?)
            }
            _ => return Err(Error::format("malformed native source evidence locator")),
        };
        Ok(Some(Self {
            request: (*request).into(),
            artifact: (*artifact).into(),
            snapshot: (*snapshot).into(),
            meaning,
        }))
    }

    pub(super) fn code(&self) -> &'static str {
        if self.meaning.is_some() {
            "contract"
        } else {
            "decoded_view"
        }
    }

    pub(super) fn matches(&self, artifact: &[u8], request: &[u8]) -> Result<bool> {
        if self.request != sha256(request) {
            return Err(Error::format(
                "native source evidence request identity differs",
            ));
        }
        if self.artifact != sha256(artifact) {
            return Ok(false);
        }
        let Some(rows) = source_rows(artifact) else {
            return Ok(false);
        };
        Ok(
            snapshot_digest(&rows).is_some_and(|digest| digest == self.snapshot)
                && self
                    .meaning
                    .as_ref()
                    .is_none_or(|site| site.valid_span(&rows)),
        )
    }
}

impl MeaningOccurrence {
    fn read(text: &str, missing_evidence: bool) -> Result<Self> {
        let mut fields = text.split(':');
        let [
            Some(queue_row),
            Some(source_row),
            Some(start),
            Some(end),
            None,
        ] = std::array::from_fn(|_| fields.next())
        else {
            return Err(Error::format("malformed native Meaning occurrence"));
        };
        let number = |part: &str| {
            if part.is_empty()
                || part.len() > 10
                || !part.bytes().all(|byte| byte.is_ascii_digit())
                || part.len() > 1 && part.starts_with('0')
            {
                return Err(Error::format("noncanonical native Meaning occurrence"));
            }
            part.parse::<u32>()
                .map(|value| value as usize)
                .map_err(|_| Error::format("native Meaning occurrence exceeds u32"))
        };
        Ok(Self {
            _queue_row: number(queue_row)?,
            source_row: number(source_row)?,
            start: number(start)?,
            end: number(end)?,
            _missing_evidence: missing_evidence,
        })
    }

    fn valid_span(&self, rows: &[(String, String)]) -> bool {
        self.start < self.end
            && rows
                .get(self.source_row)
                .and_then(|(_, text)| text.get(self.start..self.end))
                .is_some()
    }
}

fn source_rows(artifact: &[u8]) -> Option<Vec<(String, String)>> {
    let document = json::parse(artifact).ok()?;
    sources(document.field("sources").ok()?).ok()
}

fn snapshot_digest(rows: &[(String, String)]) -> Option<String> {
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
        let snapshot = snapshot_digest(&source_rows(other).unwrap()).unwrap();
        let text = format!(
            "qleisli.native-result 3\nerror\ndecoded_view\nqleisli.source-evidence-locator 1\n{request_digest}\n{artifact_digest}\n{snapshot}\ninvalid_evidence\nidentity\n-\n"
        );
        assert!(Locator::read(IDENTITY_HEADER).unwrap().is_none());
        let locator = Locator::read(text.as_bytes()).unwrap().unwrap();
        assert!(!locator.matches(ambiguous, request).unwrap());
        for malformed in [
            text.replace("locator 1", "locator 2"),
            text.replace("invalid_evidence\n", ""),
            text.replace(&request_digest, "01"),
            format!("{text}trailing\n"),
        ] {
            assert!(Locator::read(malformed.as_bytes()).is_err());
        }
    }

    #[test]
    fn meaning_refusal_uses_the_correlated_original_utf8_range() {
        let request = b"typed qmatch request";
        let artifact = "{\"sources\":[{\"path\":\"main\",\"text\":\"π checked_op\"}]}".as_bytes();
        let request_digest = sha256(request);
        let artifact_digest = sha256(artifact);
        let snapshot = snapshot_digest(&source_rows(artifact).unwrap()).unwrap();
        let text = format!(
            "qleisli.native-result 3\nerror\ncontract\nqleisli.source-evidence-locator 1\n{request_digest}\n{artifact_digest}\n{snapshot}\nmissing_evidence\nmeaning\n17:0:3:13\n"
        );
        assert!(Locator::read(MEANING_HEADER).unwrap().is_none());
        let read = |text: &str| Locator::read(text.as_bytes()).unwrap().unwrap();
        let locator = read(&text);
        assert_eq!(locator.code(), "contract");
        let occurrence = locator.meaning.as_ref().unwrap();
        assert_eq!(occurrence._queue_row, 17);
        assert!(occurrence._missing_evidence);
        assert!(locator.matches(artifact, request).unwrap());
        assert!(locator.matches(artifact, b"different request").is_err());
        for unavailable in [
            text.replace("17:0:3:13", "17:0:1:13"),
            text.replace("17:0:3:13", "17:0:3:3"),
            text.replace("17:0:3:13", "17:1:3:13"),
            text.replace(&snapshot, &"0".repeat(64)),
        ] {
            assert!(!read(&unavailable).matches(artifact, request).unwrap());
        }
        for malformed in [
            text.replace("17:0:3:13", "17:00:3:13"),
            text.replace("17:0:3:13", "17:0:3:4294967296"),
            text.replace("17:0:3:13", "17:0:3:13:1"),
            text.replace("contract", "decoded_view"),
        ] {
            assert!(Locator::read(malformed.as_bytes()).is_err());
        }
    }
}
