//! Development CLI integration. JSON comparisons use the Python standard library.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{SourceRoot, run_cli_report};
use qleisli::{edition::Edition, frontend::compile::ParsedProgram};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

const SOURCE: &str =
    include_str!("../fixtures/authoring_sessions/analysis-v036/first-source/main.qli");

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn shared_measurements_documentation_and_ordered_replay() {
    let output = Command::new("python3")
        .args([
            "-I",
            "-B",
            "tests/analysis_cli/v036.py",
            env!("CARGO_BIN_EXE_qleisli"),
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn ordered_ir_replay_never_infers_source_coordinates() {
    let files = SourceRoot::new(SOURCE);
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), SOURCE.into())]),
    )
    .unwrap();
    let artifact = files.0.join("actual.ir");
    let request = files.0.join("requested.ir");
    let report = files.0.join("prior.json");
    let emit = |entry: &str| {
        let proposal = parsed
            .instantiate(entry, BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower_composition_hierarchy(false)
            .unwrap();
        fs::write(&artifact, proposal.payload()).unwrap();
        fs::write(&request, proposal.comparison_request()).unwrap();
    };
    let run = |prior: Option<&Path>, status| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cmd.args([
            "debug",
            "--edition=2026",
            "--claim=I",
            "--exact",
            "--format=json",
        ])
        .arg(format!("--artifact={}", artifact.display()))
        .arg(format!("--request={}", request.display()));
        if let Some(prior) = prior {
            cmd.arg(format!("--replay={}", prior.display()));
        }
        run_cli_report(&mut cmd, status)
    };
    emit("main::crossed");
    let result = run(None, 0);
    assert!(result.contains(r#""kind":"axis_order""#), "{result}");
    assert!(result.contains(r#""source_map":null"#));
    assert!(result.contains(r#""pointer":"/definitions/"#));
    assert!(!result.contains("main.qli") && !result.contains(r#""line":"#));
    fs::write(&report, &result).unwrap();
    assert_eq!(result, run(Some(&report), 0));
    let original_request = fs::read(&request).unwrap();
    emit("main::ordered");
    assert!(run(Some(&report), 1).contains("invalid_replay"));
    assert!(run(None, 0).contains(r#""status":"equal""#));
    fs::write(&request, original_request).unwrap();
    let refused = run(None, 1);
    assert!(!refused.contains(r#""comparison":"#), "{refused}");
}
