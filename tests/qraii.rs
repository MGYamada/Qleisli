//! Separate CLI invocations, including strict offline replay of untrusted proposals.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
use common::SourceRoot;
use std::{fs, process::Command};

const PHASE: &str = include_str!("fixtures/authoring_sessions/qraii-746/phase/main.qli");
const GROVER: &str = include_str!("fixtures/authoring_sessions/qraii-746/grover/main.qli");

fn cli() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_qleisli"));
    cmd.env_remove("CODEX_API_KEY").env_remove("OPENAI_API_KEY");
    cmd
}
fn invoke(root: &SourceRoot, args: &[&str], success: bool) -> String {
    let output = cli().current_dir(&root.0).args(args).output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 1 }),
        "{args:?}: {output:?}"
    );
    if success {
        String::from_utf8(output.stdout).unwrap()
    } else {
        assert!(output.stdout.is_empty());
        String::from_utf8(output.stderr).unwrap()
    }
}
fn think(root: &SourceRoot, ok: bool) -> String {
    invoke(
        root,
        &[
            "think",
            "uncompute",
            ".",
            "--method=baseline",
            "--out=exit.json",
        ],
        ok,
    )
}
fn replay(root: &SourceRoot, ok: bool) -> String {
    invoke(root, &["run", ".", "--qraii=exit.json"], ok)
}
#[test]
fn explicit_online_options_are_required() {
    let root = SourceRoot::new(PHASE);
    for args in [
        &[
            "think",
            "uncompute",
            ".",
            "--method=codex",
            "--out=exit.json",
        ][..],
        &["run", ".", "--qraii=exit.json", "--method=codex"],
        &[
            "think",
            "uncompute",
            ".",
            "--method=baseline",
            "--out=exit.json",
            "--run",
        ],
    ] {
        assert!(invoke(&root, args, false).contains("Experimental qRAII"))
    }
    assert!(!root.0.join("exit.json").exists());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_unchanged_baseline_is_deterministic_and_replay_is_opt_in() {
    for (source, gate, outcome) in [(PHASE, "cnot", "1"), (GROVER, "toffoli", "11")] {
        let root = SourceRoot::new(source);
        let (manifest, diagnostic) = if gate == "cnot" {
            (
                include_str!("fixtures/authoring_sessions/qraii-746/phase/Qlirgo.toml"),
                include_str!("fixtures/authoring_sessions/qraii-746/phase.txt"),
            )
        } else {
            (
                include_str!("fixtures/authoring_sessions/qraii-746/grover/Qlirgo.toml"),
                include_str!("fixtures/authoring_sessions/qraii-746/grover.txt"),
            )
        };
        assert_eq!(manifest, include_str!("Qargo.toml"));
        for cmd in ["check", "run"] {
            let actual = invoke(&root, &[cmd, "."], false);
            assert!(
                actual.ends_with(diagnostic.split_once('/').unwrap().1),
                "{actual}"
            );
        }
        assert!(think(&root, true).contains("\"launches\":0"));
        let first = fs::read_to_string(root.0.join("exit.json")).unwrap();
        assert!(first.contains(&format!("\"gate\":\"{gate}\"")));
        invoke(
            &root,
            &[
                "think",
                "uncompute",
                ".",
                "--method=baseline",
                "--out=other.json",
            ],
            true,
        );
        assert_eq!(
            fs::read_to_string(root.0.join("other.json")).unwrap(),
            first
        );
        for _ in 0..2 {
            let text = replay(&root, true);
            assert!(
                text.lines()
                    .any(|line| line == format!("{outcome}: 1.000000000000e0")),
                "{text}"
            );
        }
        assert!(invoke(&root, &["run", "."], false).contains("ownership"));
        assert_eq!(fs::read_to_string(root.0.join("main.qli")).unwrap(), source);
        let missing = cli()
            .current_dir(&root.0)
            .env("QLEISLI_KERNEL", root.0.join("missing-checker"))
            .args(["run", ".", "--qraii=exit.json"])
            .output()
            .unwrap();
        assert!(!missing.status.success() && missing.stdout.is_empty());
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn rejects_stale_subject_wrong_witness_and_untrusted_claims() {
    let root = SourceRoot::new(PHASE);
    think(&root, true);
    let saved = fs::read_to_string(root.0.join("exit.json")).unwrap();
    for (from, to, reason) in [
        ("[0,1]", "[1,0]", "wiring"),
        ("\"gate\":\"cnot\"", "\"gate\":\"reset\"", "wiring"),
        ("\"action\":\"inverse\"", "\"action\":\"discard\"", "wiring"),
        ("\"occurrence\":0", "\"occurrence\":1", "witness"),
        (
            "\"occurrence\":0",
            "\"occurrence\":1,\"occurrence\":0",
            "duplicate",
        ),
        ("\"candidate\":{", "\"candidate\":{\"release\":2,", "wiring"),
        ("qleisli.qraii.v1", "qleisli.qraii.v2", "version"),
        ("\"exit\":[", "\"exit\":[1,", "exit"),
        (
            "dependencies_sha256\":\"",
            "dependencies_sha256\":\"bad",
            "dependencies",
        ),
        ("root_sha256\":\"", "root_sha256\":\"bad", "evidence"),
        (
            "\"occurrence\":0,\"operation\":{\"axes\":[0,1],\"gate\":\"cnot\"",
            "\"occurrence\":1,\"operation\":{\"axes\":[1],\"gate\":\"z\"",
            "apply_contract",
        ),
    ] {
        let tampered = saved.replacen(from, to, 1);
        assert_ne!(tampered, saved, "{from}");
        root.write("exit.json", &tampered);
        let err = replay(&root, false);
        assert!(err.contains(reason), "{from} -> {err}");
    }
    for bogus in ["{\"verified\":true}".to_string(), " ".repeat(16385)] {
        root.write("exit.json", &bogus);
        replay(&root, false);
    }
    root.write("exit.json", &saved);
    root.write("main.qli", &PHASE.replace("z(q)", "h(q)"));
    assert!(replay(&root, false).contains("specification"));
    root.write("main.qli", &format!("{PHASE}\n// changed caller"));
    assert!(replay(&root, false).contains("source_sha256"));
    root.write("main.qli", PHASE);
    root.write(
        "Qargo.toml",
        &format!("{}\n# changed manifest", include_str!("Qargo.toml")),
    );
    assert!(replay(&root, false).contains("dependencies"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn local_provenance_and_independent_specification_required() {
    for source in [
        PHASE.replace(
            "apply_contract(phase_oracle, logical_phase, q)",
            "phase_oracle(q)",
        ),
        PHASE.replace("z(q)", "phase_oracle(q)"),
        PHASE.replace("z(q)", "h(q)"),
        PHASE.replace("phase_oracle, logical_phase", "phase_oracle, phase_oracle"),
        PHASE.replace("measure_z(h(q))", "measure_z(phase_oracle(q))"),
        PHASE.replace("cnot(q, init0())", "cnot(init0(), q)"),
        PHASE.replace("let a = z(a);", "let a = z(a); discard(a);"),
        PHASE.replace("let a = z(a);", "let a = z(q);"),
        PHASE.replace("let a = z(a);", "let a = z(a); let a = z(a);"),
        GROVER.replace("toffoli(x, y, init0())", "toffoli(y, x, init0())"),
        GROVER.replace("join(x, y)", "join(y, x)"),
    ] {
        let root = SourceRoot::new(&source);
        think(&root, false);
        assert!(!root.0.join("exit.json").exists());
    }
    let renamed = PHASE
        .replace(
            "let (q, a) = cnot(q, init0());",
            "let tmp = init0(); let (q, a) = cnot(q, tmp);",
        )
        .replace("let a = z(a);", "let finished = z(a);")
        .replace("phase_oracle", "mark");
    let root = SourceRoot::new(&renamed);
    think(&root, true);
    assert!(
        fs::read_to_string(root.0.join("exit.json"))
            .unwrap()
            .contains("\"local\":\"finished\"")
    );
    replay(&root, true);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn bell_references_survive_replay_and_unsupported_marks_leave_no_plan() {
    macro_rules! input {
        ($name:literal) => {
            include_str!(concat!(
                "fixtures/authoring_sessions/qraii-generalization/attempt-03/",
                $name,
                ".qli"
            ))
        };
    }

    // Each datum is half of a Bell pair. The caller undoes the logical
    // phase and decodes the pairs, so loss of coherence changes readout.
    for (source, zero) in [(input!("bell"), "00"), (input!("two_bells"), "0000")] {
        let root = SourceRoot::new(source);
        assert!(invoke(&root, &["check", "."], false).contains("ownership"));
        assert!(think(&root, true).contains("\"launches\":0"));
        assert!(
            replay(&root, true)
                .lines()
                .any(|row| row == format!("{zero}: 1.000000000000e0"))
        );
        assert_eq!(fs::read_to_string(root.0.join("main.qli")).unwrap(), source);
    }

    // A valid completion can exist outside the current source profile.
    for (source, reason) in [
        (input!("phase_first"), "expected direct cnot"),
        (input!("quarter"), "expected direct z"),
        (input!("subset"), "expected direct toffoli"),
        (input!("reverse"), "reordered owner"),
        (input!("parity"), "expected a compute"),
        (input!("masked"), "expected a compute"),
        (input!("chain"), "expected a compute"),
        (input!("parity3"), "expected Q<Bit>"),
        (input!("negated"), "exact equation"),
        (input!("erased"), "exact equation"),
    ] {
        let root = SourceRoot::new(source);
        assert!(think(&root, false).contains(reason));
        assert!(!root.0.join("exit.json").exists());
    }
}
