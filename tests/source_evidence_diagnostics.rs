//! Stage 1 fixture consumer. The production dispatcher and renderers do not use it.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use qleisli::frontend::{ast::Span, diagnostic::SourceLocation};
use std::path::Path;

mod common;

#[path = "../src/bin/qleisli/digest.rs"]
mod digest;

const REQUEST: &[u8] = include_bytes!("fixtures/source_evidence_v031/main.qlr");
const ARTIFACT: &[u8] = include_bytes!("fixtures/source_evidence_v031/main.qirf");
const REPLY: &str = include_str!("fixtures/source_evidence_v031/refusal.txt");
const MANIFEST: &str = include_str!("fixtures/source_evidence_v031/Qlirgo.toml");
const SOURCES: [(&str, &str); 3] = [
    (
        "main.qli",
        include_str!("fixtures/source_evidence_v031/main.qli"),
    ),
    (
        "bridge.qli",
        include_str!("fixtures/source_evidence_v031/bridge.qli"),
    ),
    (
        "leaf.qli",
        include_str!("fixtures/source_evidence_v031/leaf.qli"),
    ),
];
const MAX_REPLY_BYTES: usize = 2048;
const MAX_OCCURRENCES: usize = 64;
const MAX_FRAMES: usize = 16;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Identity {
    request: String,
    snapshot: String,
    artifact: String,
}

fn fixture_identity() -> Identity {
    let mut snapshot = b"qleisli.stage1-fixture-source-v1\0".to_vec();
    for (name, source) in SOURCES.into_iter().chain([("Qlirgo.toml", MANIFEST)]) {
        for data in [name.as_bytes(), source.as_bytes()] {
            snapshot.extend_from_slice(&u32::try_from(data.len()).unwrap().to_le_bytes());
            snapshot.extend_from_slice(data);
        }
    }
    Identity {
        request: digest::sha256(REQUEST),
        snapshot: digest::sha256(&snapshot),
        artifact: digest::sha256(ARTIFACT),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Obligation {
    Identity,
    SourceJudgment,
    Specialization,
    Lowering,
    Ownership,
    Effect,
    Capability,
    Meaning,
    PhaseOrder,
    Observation,
    Workspace,
    Bounds,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RefusalClass {
    UnsupportedProfile,
    MissingEvidence,
    InvalidEvidence,
    ResourceLimit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Occurrence(u32, u32);

#[derive(Debug, Eq, PartialEq)]
struct Refusal<'a> {
    code: &'a str,
    kind: RefusalClass,
    obligation: Obligation,
    key: Option<Occurrence>,
    detail: &'a str,
}

#[derive(Debug, Eq, PartialEq)]
enum ProtocolError {
    Malformed,
    MismatchedRequest,
}

fn natural(value: &str) -> Result<u32, ProtocolError> {
    let parsed = value.parse::<u32>().map_err(|_| ProtocolError::Malformed)?;
    (parsed.to_string() == value)
        .then_some(parsed)
        .ok_or(ProtocolError::Malformed)
}

fn parse_refusal<'a>(bytes: &'a str, identity: &Identity) -> Result<Refusal<'a>, ProtocolError> {
    if bytes.len() > MAX_REPLY_BYTES {
        return Err(ProtocolError::Malformed);
    }
    let fields: Vec<_> = bytes.split('\n').collect();
    let [
        "qleisli.source-evidence-fixture 1",
        request,
        snapshot,
        artifact,
        code,
        kind,
        obligation,
        key,
        detail,
        "",
    ] = fields.as_slice()
    else {
        return Err(ProtocolError::Malformed);
    };
    if [request, snapshot, artifact].iter().any(|hash| {
        hash.len() != 64
            || !hash
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    }) || !matches!(
        *code,
        "contract" | "invalid_ir" | "limit" | "unsupported" | "clean_workspace" | "dirty_workspace"
    ) {
        return Err(ProtocolError::Malformed);
    }
    let kind = match *kind {
        "unsupported_profile" => RefusalClass::UnsupportedProfile,
        "missing_evidence" => RefusalClass::MissingEvidence,
        "invalid_evidence" => RefusalClass::InvalidEvidence,
        "resource_limit" => RefusalClass::ResourceLimit,
        _ => return Err(ProtocolError::Malformed),
    };
    let obligation = match *obligation {
        "identity" => Obligation::Identity,
        "source_judgment" => Obligation::SourceJudgment,
        "specialization" => Obligation::Specialization,
        "lowering" => Obligation::Lowering,
        "ownership" => Obligation::Ownership,
        "effect" => Obligation::Effect,
        "capability" => Obligation::Capability,
        "meaning" => Obligation::Meaning,
        "phase_order" => Obligation::PhaseOrder,
        "observation" => Obligation::Observation,
        "workspace" => Obligation::Workspace,
        "bounds" => Obligation::Bounds,
        _ => return Err(ProtocolError::Malformed),
    };
    let key = if *key == "-" {
        None
    } else {
        let (instance, event) = key.split_once(' ').ok_or(ProtocolError::Malformed)?;
        Some(Occurrence(natural(instance)?, natural(event)?))
    };
    if (*request, *snapshot, *artifact)
        != (
            identity.request.as_str(),
            identity.snapshot.as_str(),
            identity.artifact.as_str(),
        )
    {
        return Err(ProtocolError::MismatchedRequest);
    }
    Ok(Refusal {
        code,
        kind,
        obligation,
        key,
        detail,
    })
}

#[derive(Clone, Copy)]
struct Site {
    key: Occurrence,
    source: usize,
    span: Span,
    caller: Option<Occurrence>,
    calls: Option<u32>,
}

fn unique_site(sites: &[Site], key: Occurrence) -> Option<&Site> {
    let mut candidates = sites.iter().filter(|site| site.key == key);
    let site = candidates.next()?;
    candidates.next().is_none().then_some(site)
}

fn location(site: &Site) -> Option<SourceLocation> {
    let (path, source) = SOURCES.get(site.source)?;
    if site.span.start >= site.span.end {
        return None;
    }
    SourceLocation::from_span(Path::new(path), source, site.span)
}

#[derive(Debug, Default)]
struct Locations {
    primary: Option<SourceLocation>,
    callers: Vec<SourceLocation>,
    complete: bool,
}

fn locate(
    refusal: &Refusal<'_>,
    checked: &Identity,
    provenance: &Identity,
    sites: &[Site],
) -> Locations {
    let mut locations = Locations::default();
    if provenance != checked || sites.len() > MAX_OCCURRENCES {
        return locations;
    }
    let Some(mut site) = refusal.key.and_then(|key| unique_site(sites, key)) else {
        return locations;
    };
    locations.primary = location(site);
    if locations.primary.is_none() {
        return locations;
    }
    let mut visited = vec![site.key];
    let root_instantiation = 1; // Root of this exact fixture request.
    while site.key.0 != root_instantiation && locations.callers.len() < MAX_FRAMES {
        let Some(caller) = site.caller.and_then(|key| unique_site(sites, key)) else {
            break;
        };
        if caller.calls != Some(site.key.0) || visited.contains(&caller.key) {
            break;
        }
        let Some(mapped) = location(caller) else {
            break;
        };
        locations.callers.push(mapped);
        visited.push(caller.key);
        site = caller;
    }
    locations.complete = site.key.0 == root_instantiation && site.caller.is_none();
    locations
}

fn site(
    key: Occurrence,
    source: usize,
    text: &str,
    occurrence: usize,
    caller: Option<Occurrence>,
    calls: Option<u32>,
) -> Site {
    let start = SOURCES[source]
        .1
        .match_indices(text)
        .nth(occurrence)
        .unwrap()
        .0;
    Site {
        key,
        source,
        span: Span {
            start,
            end: start + text.len(),
        },
        caller,
        calls,
    }
}

fn sites() -> Vec<Site> {
    vec![
        site(Occurrence(1, 2), 0, "forward(q)", 0, None, Some(2)),
        site(Occurrence(1, 3), 0, "forward(q)", 1, None, Some(3)),
        site(
            Occurrence(2, 0),
            1,
            "apply_h(q)",
            0,
            Some(Occurrence(1, 2)),
            Some(4),
        ),
        site(
            Occurrence(3, 0),
            1,
            "apply_h(q)",
            0,
            Some(Occurrence(1, 3)),
            Some(5),
        ),
        site(Occurrence(4, 0), 2, "h(q)", 0, Some(Occurrence(2, 0)), None),
        site(Occurrence(5, 0), 2, "h(q)", 0, Some(Occurrence(3, 0)), None),
    ]
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn the_current_compiler_emits_the_retained_caller_artifact() {
    let root = common::SourceRoot::new(SOURCES[0].1);
    root.write("Qlirgo.toml", MANIFEST);
    for (path, source) in &SOURCES[1..] {
        root.write(path, source);
    }
    let artifact = root.0.join("current.qirf");
    let compiled = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("emit-ir")
        .arg(&root.0)
        .arg(format!("--output={}", artifact.display()))
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    assert_eq!(std::fs::read(artifact).unwrap(), ARTIFACT);
}

fn check_paired_reply(request: &[u8], reply: &str, version: &[u8]) -> Identity {
    let version_start = 16;
    let version_end =
        version_start + u32::from_le_bytes(REQUEST[8..12].try_into().unwrap()) as usize;
    assert_eq!(&request[..version_start], &REQUEST[..version_start]);
    assert_eq!(&REQUEST[version_start..version_end], b"0.3.1");
    assert_eq!(&request[version_start..version_end], version);
    assert_eq!(&request[version_end..], &REQUEST[version_end..]);

    let historical = fixture_identity();
    let current = Identity {
        request: digest::sha256(request),
        ..historical.clone()
    };
    assert_eq!(
        parse_refusal(reply, &historical),
        Err(ProtocolError::MismatchedRequest)
    );
    assert_eq!(
        parse_refusal(REPLY, &current),
        Err(ProtocolError::MismatchedRequest)
    );
    assert_eq!(
        parse_refusal(reply, &current).unwrap(),
        parse_refusal(REPLY, &historical).unwrap()
    );
    current
}

#[test]
fn versioned_replies_bind_their_own_requests_to_the_same_source_and_artifact() {
    let fixtures: [(&[u8], &str, &[u8]); 5] = [
        (
            include_bytes!("fixtures/source_evidence_v032/main.qlr"),
            include_str!("fixtures/source_evidence_v032/refusal.txt"),
            b"0.3.2",
        ),
        (
            include_bytes!("fixtures/source_evidence_v033/main.qlr"),
            include_str!("fixtures/source_evidence_v033/refusal.txt"),
            b"0.3.3",
        ),
        (
            include_bytes!("fixtures/source_evidence_v034/main.qlr"),
            include_str!("fixtures/source_evidence_v034/refusal.txt"),
            b"0.3.4",
        ),
        (
            include_bytes!("fixtures/source_evidence_v035/main.qlr"),
            include_str!("fixtures/source_evidence_v035/refusal.txt"),
            b"0.3.5",
        ),
        (
            include_bytes!("fixtures/source_evidence_v036/main.qlr"),
            include_str!("fixtures/source_evidence_v036/refusal.txt"),
            b"0.3.6",
        ),
    ];
    for (request, reply, version) in fixtures {
        let identity = check_paired_reply(request, reply, version);
        for (_, other, other_version) in fixtures {
            if version != other_version {
                assert_eq!(
                    parse_refusal(other, &identity),
                    Err(ProtocolError::MismatchedRequest)
                );
            }
        }
    }
}

#[test]
fn nested_reply_selects_the_exact_second_caller_and_original_unicode_column() {
    let identity = fixture_identity();
    let refusal = parse_refusal(REPLY, &identity).unwrap();
    let locations = locate(&refusal, &identity, &identity, &sites());
    let primary = locations.primary.unwrap();
    assert_eq!(primary.path, Path::new("leaf.qli"));
    assert_eq!((primary.line, primary.column), (4, 13));
    let callers: Vec<_> = locations
        .callers
        .iter()
        .map(|loc| (loc.path.as_path(), loc.line))
        .collect();
    assert_eq!(
        callers,
        [(Path::new("bridge.qli"), 5), (Path::new("main.qli"), 8)]
    );
    assert!(locations.complete);
    let first = REPLY.replace("5 0", "4 0");
    let first = parse_refusal(&first, &identity).unwrap();
    let first = locate(&first, &identity, &identity, &sites());
    assert_eq!(first.callers[1].line, 7);
}

#[test]
fn unusable_provenance_keeps_the_reason_and_stops_at_the_first_unresolved_link() {
    let identity = fixture_identity();
    let refusal = parse_refusal(REPLY, &identity).unwrap();
    let mut rows = sites();
    rows.push(rows[1]);
    let ambiguous = locate(&refusal, &identity, &identity, &rows);
    assert_eq!(ambiguous.callers.len(), 1);
    assert!(!ambiguous.complete);

    let mut rows = sites();
    rows[3].caller = Some(Occurrence(1, 2));
    let contradictory = locate(&refusal, &identity, &identity, &rows);
    assert_eq!(contradictory.callers.len(), 1);
    assert!(!contradictory.complete);

    let mut rows = sites();
    let inner_byte = SOURCES[2].1.find('θ').unwrap() + 1;
    rows[5].span.start = inner_byte;
    let stale = Identity {
        snapshot: "0".repeat(64),
        ..identity.clone()
    };
    let absent = REPLY.replace("5 0", "-");
    let absent = parse_refusal(&absent, &identity).unwrap();
    for missing in [
        locate(&refusal, &identity, &identity, &rows),
        locate(&refusal, &identity, &stale, &sites()),
        locate(&absent, &identity, &identity, &sites()),
    ] {
        assert!(missing.primary.is_none() && missing.callers.is_empty());
    }
    assert_eq!(refusal.code, "contract");
    assert_eq!(refusal.kind, RefusalClass::InvalidEvidence);
    assert_eq!(refusal.obligation, Obligation::Meaning);
    assert_eq!(
        refusal.detail,
        "The exact Meaning claim differs at the selected occurrence"
    );
}

#[test]
fn malformed_or_cross_request_reply_is_a_protocol_error() {
    let identity = fixture_identity();
    let malformed = REPLY.replace("5 0", "+5 0");
    assert_eq!(
        parse_refusal(&malformed, &identity),
        Err(ProtocolError::Malformed)
    );
    assert_eq!(
        parse_refusal(&REPLY.repeat(10), &identity),
        Err(ProtocolError::Malformed)
    );
    for stale in [
        Identity {
            request: "0".repeat(64),
            ..identity.clone()
        },
        Identity {
            artifact: "0".repeat(64),
            ..identity.clone()
        },
        Identity {
            snapshot: "0".repeat(64),
            ..identity.clone()
        },
    ] {
        assert_eq!(
            parse_refusal(REPLY, &stale),
            Err(ProtocolError::MismatchedRequest)
        );
    }
}

#[test]
fn refusal_classes_are_separate_from_the_existing_native_code() {
    let identity = fixture_identity();
    for (spelling, expected) in [
        ("unsupported_profile", RefusalClass::UnsupportedProfile),
        ("missing_evidence", RefusalClass::MissingEvidence),
        ("invalid_evidence", RefusalClass::InvalidEvidence),
        ("resource_limit", RefusalClass::ResourceLimit),
    ] {
        let bytes = REPLY.replacen("invalid_evidence", spelling, 1);
        let refusal = parse_refusal(&bytes, &identity).unwrap();
        assert_eq!((refusal.kind, refusal.code), (expected, "contract"));
    }
}
