//! Untrusted CLI observations on freshly checked subjects.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
#[path = "analysis_cli/v036.rs"]
#[doc = include_str!("fixtures/authoring_sessions/analysis-v036/README.md")]
mod v036;
use common::{SourceRoot, run_cli_report};
use std::{fs, path::Path, process::Command};

const FIRST: &str = "tests/fixtures/authoring_sessions/analysis-v033/first-source";
const SOURCE: &str =
    include_str!("fixtures/authoring_sessions/analysis-v033/first-source/main.qli");
const PROTOCOLS: &str =
    include_str!("fixtures/authoring_sessions/analysis-v033/simulation/main.qli");
const TESTS: &str =
    include_str!("fixtures/authoring_sessions/analysis-v033/simulation/tests/protocols.qlt");
const IMPORTS: &str = "use qli::main::echo; use qlt::math::permutation;";
const ASSERT: &str = "assert_eq!(denote(echo),permutation([0,1]));";

fn project(source: &str) -> SourceRoot {
    let root = SourceRoot::new(source);
    fs::create_dir(root.0.join("tests")).unwrap();
    root
}

fn suite(root: &Path, expected: i32) -> String {
    run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("test")
            .arg(root)
            .arg("--format=json"),
        expected,
    )
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[doc = include_str!("fixtures/qlt-transport-v034/README.md")]
fn repeated_gate_transport_preserves_distribution_phase_and_charge() {
    const STD: &str = include_str!("fixtures/qlt-transport-v034/std/main.qli");
    const COMPACT: &str = include_str!("fixtures/qlt-transport-v034/compact/main.qli");
    const CHECKS: &str = include_str!("fixtures/qlt-transport-v034/checks.qli");
    const TEST: &str = include_str!("fixtures/qlt-transport-v034/transport.qlt");
    const EXACT: &str = include_str!("fixtures/qlt-transport-v034/exact.qlt");
    for source in [STD, COMPACT] {
        let root = project(source);
        root.write("tests/transport.qlt", TEST);
        let report = suite(&root.0, 0);
        assert!(report.contains(r#""passed":1"#), "{report}");
        root.write(
            "tests/transport.qlt",
            &TEST.replace("[0,2,1,0,1,0,0,0]", "[0,1,1,0,2,0,0,0]"),
        );
        let reversed = suite(&root.0, 1);
        assert!(
            reversed.contains("mismatch")
                && reversed.contains(r#""bits":"100","expected":"0.25","index":1"#),
            "{reversed}"
        );

        root.write("main.qli", &format!("{source}\n{CHECKS}"));
        root.write("tests/transport.qlt", EXACT);
        let exact = suite(&root.0, 0);
        assert!(exact.contains(r#""passed":2"#), "{exact}");
    }
    // An additional bit flip retains unitarity and the echo but changes charge.
    let broken = STD.replace("join(s(h(a)),s(h(b)))", "join(x(s(h(a))),s(h(b)))");
    let root = project(&format!("{broken}\n{CHECKS}"));
    root.write("tests/conservation.qlt", EXACT);
    let mismatch = suite(&root.0, 1);
    for detail in [
        r#""passed":1"#,
        r#""test":"conservation""#,
        r#""actual":"i","expected":"1""#,
    ] {
        assert!(mismatch.contains(detail), "{mismatch}");
    }
}

fn qrate_suite(root: &Path, expected: i32) -> String {
    run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args(["test", "--qrate"])
            .arg(root)
            .arg("--format=json"),
        expected,
    )
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn unselected_qrate_root_suggests_a_working_command_before_suite_loading() {
    let root = project("use util::g; pub observe fn main()->Bit{measure_z(g(init0()))}");
    fs::create_dir(root.0.join("src")).unwrap();
    fs::rename(root.0.join("main.qli"), root.0.join("src/main.qli")).unwrap();
    fs::rename(root.0.join("Qargo.toml"), root.0.join("Qlirgo.toml")).unwrap();
    root.write(
        "Qlirgo.toml",
        "schema-version=2\n[qrate]\nedition='2026'\n[source]\nroot='src'\n[tests]\nroot='tests'\n",
    );
    root.write(
        "src/util.qli",
        "pub unitary fn g(q:Q<Bit>)->Q<Bit>{h(h(q))}",
    );
    root.write("tests/test.qlt", "use qli::util::g; use qlt::math::permutation; #[test] fn ok(){ assert_eq!(denote(g),permutation([0,1])); }");
    let run = |args: &str, success: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .current_dir(&root.0)
            .args(args.split_whitespace())
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8(out.stdout).unwrap(),
            String::from_utf8(out.stderr).unwrap()
        );
        assert_eq!(
            out.status.code(),
            Some(if success { 0 } else { 1 }),
            "{args}: {text}"
        );
        text
    };
    for (bad, good) in [
        ("run .", "run . --qrate"),
        (
            "sample . --shots=1 --seed=0",
            "sample . --qrate --shots=1 --seed=0",
        ),
        ("test .", "test . --qrate"),
        ("check .", "check . --qrate"),
        ("profile . --entry=util::g", "profile ./src --entry=util::g"),
        (
            "debug . --entry=util::g --claim=I",
            "debug ./src --entry=util::g --claim=I",
        ),
    ] {
        let error = run(bad, false);
        assert!(
            error.contains("missing module `util`")
                && error.contains("declares source root")
                && error.contains(&format!("qleisli {good}")),
            "{bad}: {error}"
        );
        run(good, true);
    }
    root.write(
        "src/main.qli",
        "use nonexistent::g; pub observe fn main()->Bit{measure_z(g(init0()))}",
    );
    assert!(!run("run .", false).contains("--qrate"));
    root.write(
        "src/main.qli",
        "pub observe fn main()->Bit{measure_z(init0())}",
    );
    let error = run("run .", false);
    for args in [
        "profile . --entry=util::g",
        "debug . --entry=util::g --claim=Z",
    ] {
        let correction = args.replace(" . ", " ./src ");
        let report = run(args, false);
        assert!(report.contains(&correction), "{report}");
        run(&correction, true);
    }
    assert!(
        error.contains("invalid_entry") && error.contains("qleisli run . --qrate"),
        "{error}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn standard_library_qlt_suite() {
    let report = qrate_suite(Path::new("stdlib"), 0);
    for module in ["gate", "prelude", "structure", "transform"] {
        assert!(
            report.contains(&format!(r#""file":"tests/{module}.qlt""#)),
            "{report}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_recursion_limits_point_to_the_original_call_in_both_profiles() {
    let demo = Path::new("tests/fixtures/authoring_sessions/qlt-depth-v033/attempt-01/recursive");
    let report = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .current_dir(demo)
            .args(["test", "."]),
        1,
    );
    assert!(report.contains("1/3 assertions passed"), "{report}");
    assert!(report.contains("exact_nine#1") && report.contains("exact-permutation-r3-v1 passed"));
    assert_eq!(
        report.matches("work_limit: main.qli:3:37:").count(),
        2,
        "{report}"
    );
    assert_eq!(report.matches("main::flips").count(), 2, "{report}");
    assert!(report.contains("combined concrete traversal depth exceeds 64"));
    assert!(report.contains("depth limit of 16"));
    assert!(!report.contains("136..137"));

    let source = fs::read_to_string(demo.join("main.qli")).unwrap();
    let tests = fs::read_to_string(demo.join("tests/depth.qlt")).unwrap();
    let root = qrate_project("[tests]\nroot='pkg/qa'");
    fs::create_dir_all(root.0.join("pkg/qa")).unwrap();
    root.write("pkg/src/main.qli", &source.replace('\n', "\r\n"));
    root.write("pkg/qa/depth.qlt", &tests);
    let json = qrate_suite(&root.0, 1);
    assert_eq!(json.matches("pkg/src/main.qli:3:37:").count(), 2, "{json}");
    assert_eq!(json.matches("\"outcome\":\"work_limit\"").count(), 2);
    assert!(json.contains("pkg/qa/depth.qlt"));
    assert!(!json.contains(root.0.to_str().unwrap()));

    // Both examples one step below the observed refusals must still work.
    root.write("pkg/src/main.qli", &source.replace("flips[3]", "flips[2]"));
    let tests = tests
        .replace("flips[10]", "flips[8]")
        .replace("distribution([0, 1]", "distribution([1, 0]");
    root.write("pkg/qa/depth.qlt", &tests);
    assert!(qrate_suite(&root.0, 0).contains("\"passed\":3"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn probabilities_uses_the_checked_computed_body_and_keeps_cleanup_refusals() {
    let original =
        Path::new("tests/fixtures/authoring_sessions/selected-controls-v033/attempt-01/computed");
    let passed = suite(original, 0);
    assert!(passed.contains("\"entry\":\"main::deutsch\""), "{passed}");
    assert!(passed.contains("\"native_request_sha256\":\""), "{passed}");
    let source = fs::read_to_string(original.join("main.qli")).unwrap();
    let root = project(&source.replace("not b", "0"));
    fs::copy(
        original.join("tests/deutsch.qlt"),
        root.0.join("tests/deutsch.qlt"),
    )
    .unwrap();
    assert!(suite(&root.0, 1).contains("\"outcome\":\"mismatch\""));
    root.write("main.qli", &source.replace("z(ancilla)", "x(ancilla)"));
    let refused = suite(&root.0, 1);
    assert!(refused.contains("\"outcome\":\"unsupported\""), "{refused}");
    assert!(refused.contains("diagonal ancilla action"), "{refused}");
    assert!(refused.contains("\"subject\":null"), "{refused}");
    assert!(!refused.contains("\"message\":\"unsupported:"), "{refused}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn probabilities_checks_an_imported_transform_on_a_uniform_pair() {
    let root = project(
        "use std::transform::qft2;
        pub observe fn main() -> (Bit, Bit) {
            let (a, b) = split(adjoint(qft2)(join(h(init0()), h(init0()))));
            (measure_z(a), measure_z(b))
        }",
    );
    root.write(
        "tests/inverse.qlt",
        "use qli::main::main;
        use qlt::sim::distribution;
        #[test] fn inverse_uniform() {
            assert_close!(probabilities(main), distribution([1, 0, 0, 0], 1));
        }",
    );
    assert!(suite(&root.0, 0).contains("\"outcome\":\"passed\""));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn probabilities_distinguishes_adjoint_from_forward_and_transpose() {
    // For G = SH, G†G gives |0>, GG is balanced and GᵀG = HZH gives |1>.
    let root = project("");
    root.write(
        "tests/roundtrip.qlt",
        "use qli::main::main;
         use qlt::sim::distribution;
         #[test] fn roundtrip() {
             assert_close!(probabilities(main), distribution([1, 0], 1));
         }",
    );
    for (operation, status, outcome) in [
        ("adjoint(g)", 0, "passed"),
        ("g", 1, "mismatch"),
        ("transpose_g", 1, "mismatch"),
    ] {
        root.write(
            "main.qli",
            &format!(
                "use std::gate::s;
                 unitary fn g(q: Q<Bit>) -> Q<Bit> {{ s(h(q)) }}
                 unitary fn transpose_g(q: Q<Bit>) -> Q<Bit> {{ h(s(q)) }}
                 pub observe fn main() -> Bit {{ measure_z({operation}(g(init0()))) }}"
            ),
        );
        let output = suite(&root.0, status);
        assert!(
            output.contains(&format!("\"outcome\":\"{outcome}\"")),
            "{output}"
        );
    }
}

fn qrate_project(tests: &str) -> SourceRoot {
    let root = SourceRoot::new("outside the selected roots");
    fs::create_dir_all(root.0.join("pkg/src")).unwrap();
    root.write("pkg/src/main.qli", SOURCE);
    root.write(
        "Qargo.toml",
        &format!("schema-version=2\n[qrate]\nedition='2026'\n[source]\nroot='pkg/src'\n{tests}"),
    );
    root
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn qrate_discovers_only_the_declared_roots_and_keeps_relative_identities() {
    let demo = Path::new("tests/fixtures/authoring_sessions/qrate-tests-v033/attempt-01/qrate");
    let report = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .current_dir(demo)
            .args(["test", ".", "--qrate"]),
        0,
    );
    assert!(
        report.contains("tests/zero.qlt:6 zero_reads_zero"),
        "{report}"
    );
    assert!(report.contains("1/1 assertions passed"));
    let without_flag = suite(demo, 1);
    assert!(without_flag.contains("unknown or private function lib::zero"));
    assert!(
        without_flag.contains("qleisli test . --qrate")
            && without_flag.contains("src")
            && without_flag.contains("tests"),
        "{without_flag}"
    );
    assert!(suite(&demo.join("src"), 1).contains("no_tests"));

    let run = || {
        let root = qrate_project("[tests]\nroot='./pkg/qa/./'");
        for name in ["tests", "pkg/src/tests", "pkg/qa/z", "pkg/qa/target"] {
            fs::create_dir_all(root.0.join(name)).unwrap();
        }
        for name in [
            "tests/bad.qlt",
            "pkg/src/tests/bad.qlt",
            "pkg/qa/target/bad.qlt",
            "pkg/qa/ignored.qli",
        ] {
            root.write(name, "bad");
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(root.0.join("tests"), root.0.join("pkg/qa/link")).unwrap();
        for name in ["pkg/qa/z/b.qlt", "pkg/qa/a.qlt"] {
            root.write(
                name,
                &format!("{IMPORTS} #[test] fn echo_test(){{{ASSERT}}}"),
            );
        }
        let report = qrate_suite(&root.0, 0);
        assert!(report.find("pkg/qa/a.qlt").unwrap() < report.find("pkg/qa/z/b.qlt").unwrap());
        assert!(report.contains("\"passed\":2"));
        assert!(!report.contains(root.0.to_str().unwrap()));
        report
    };
    assert_eq!(run(), run());
}

#[test]
fn qrate_suite_requires_disjoint_bounded_edition_checked_directories() {
    for setting in ["", "[tests]\nroot=42"] {
        assert!(qrate_suite(&qrate_project(setting).0, 1).contains("[tests].root"));
    }
    for path in [
        "",
        ".",
        "..",
        "/absolute",
        "TaRgEt",
        "pkg/../qa",
        "pkg",
        "pkg/src",
        "pkg/src/sub",
    ] {
        let root = qrate_project(&format!("[tests]\nroot='{path}'"));
        fs::create_dir(root.0.join("pkg/src/sub")).unwrap();
        let report = qrate_suite(&root.0, 1);
        assert!(report.contains("[tests].root"), "{path}: {report}");
    }
    let root = qrate_project("[tests]\nroot='qa'");
    assert!(qrate_suite(&root.0, 1).contains("source_error"));
    #[cfg(unix)]
    {
        let link = root.0.join("qa");
        std::os::unix::fs::symlink(root.0.join("pkg"), &link).unwrap();
        assert!(qrate_suite(&root.0, 1).contains("non-symlink"));
        fs::remove_file(link).unwrap();
    }
    fs::create_dir(root.0.join("qa")).unwrap();
    assert!(qrate_suite(&root.0, 1).contains("no_tests"));
    root.write("qa/bad.qlt", &" ".repeat(65537));
    assert!(qrate_suite(&root.0, 1).contains("work_limit"));
    root.write(
        "qa/Qlirgo.toml",
        "schema-version=2\n[qrate]\nedition='1999'",
    );
    assert!(qrate_suite(&root.0, 1).contains("edition"));
    let duplicate = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args(["test", "--qrate", "--qrate", "--format=json"])
            .arg(&root.0),
        2,
    );
    assert!(duplicate.contains("\"code\":\"usage\""));
}

fn profile(root: &Path, entry: &str, extra: &[&str], expected: i32) -> String {
    run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("profile")
            .arg(root)
            .arg(format!("--entry=main::{entry}"))
            .args(extra)
            .arg("--format=json"),
        expected,
    )
}

#[test]
fn help_is_offline_and_usage_cannot_be_a_pass() {
    for command in ["test", "profile"] {
        let help = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .env_remove("QLEISLI_KERNEL")
            .args([command, "--help"])
            .output()
            .unwrap();
        assert!(help.status.success());
        let usage = String::from_utf8(help.stdout).unwrap();
        assert!(usage.contains(&format!("qleisli {command} <source-root>")));
        assert_eq!(
            usage.contains("--lean-kernel=PATH"),
            !cfg!(feature = "packaged-kernel"),
            "{usage}"
        );
        let report = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli")).args([command, "--format=json"]),
            2,
        );
        assert!(report.contains("\"code\":\"usage\""));
        assert_eq!(
            report.contains("--lean-kernel=PATH"),
            !cfg!(feature = "packaged-kernel"),
            "{report}"
        );
    }
    let invalid = profile(Path::new(FIRST), "flip", &["--nat=n=0", "--nat=n=3"], 2);
    assert!(invalid.contains("\"code\":\"usage\""));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn analysis_checker_override_respects_the_build() {
    let kernel = std::env::var("QLEISLI_KERNEL").unwrap();
    let paired = cfg!(feature = "packaged-kernel");
    for command in ["test", "profile"] {
        let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cli.env_remove("QLEISLI_KERNEL")
            .args([command, FIRST, "--format=json"])
            .arg(format!("--lean-kernel={kernel}"));
        if command == "profile" {
            cli.arg("--entry=main::shared");
        }
        let report = run_cli_report(&mut cli, i32::from(paired));
        if paired {
            assert!(report.contains("\"code\":\"checker_error\""), "{report}");
            assert!(report.contains("bundled Lean checker"), "{report}");
        } else {
            assert!(report.contains("\"outcome\":\"ok\""), "{report}");
        }
    }
}

#[test]
fn malformed_and_oversized_suites_fail_before_execution() {
    let root = project(SOURCE);
    let reject = |code: &str| {
        let out = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("test")
                .arg(&root.0)
                .env_remove("QLEISLI_KERNEL")
                .arg("--format=json"),
            1,
        );
        assert!(out.contains(code), "{out}");
        assert!(!out.contains("case_id"));
    };
    reject("no_tests");
    for body in [
        "#[test] fn empty() {}",
        "#[test] fn bad() { assert_eq!(denote(unknown), permutation([0,1])); }",
        "#[test] fn bad() { assert_eq!(denote(echo), later); }",
        "#[test] fn bad() { assert_eq!(denote(echo[]), permutation([0,1])); }",
        "#[test] fn bad() { assert_close!(probabilities(echo), permutation([0,1])); }",
    ] {
        root.write("tests/bad.qlt", &format!("{IMPORTS}\n{body}"));
        reject("tests/bad.qlt:2:");
    }
    root.write(
        "tests/bad.qlt",
        &format!("{IMPORTS} #[test] fn many(){{{}}}", ASSERT.repeat(257)),
    );
    reject("work_limit");
    root.write("tests/bad.qlt", &" ".repeat(65537));
    reject("work_limit");
    for i in 0..17 {
        root.write(&format!("tests/{i}.qlt"), &" ".repeat(65536));
    }
    root.write("tests/bad.qlt", "");
    reject("work_limit");
    for i in 0..256 {
        root.write(&format!("tests/{i}.qlt"), "");
    }
    reject("256 files");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn stable_discovery_and_closed_nat_arguments() {
    let original = suite(Path::new(FIRST), 0);
    assert_eq!(original, suite(Path::new(FIRST), 0));
    assert!(original.find("exact_echo").unwrap() < original.find("odd_power").unwrap());
    assert!(original.contains("\"passed\":2"));
    let copy = project(SOURCE);
    for name in ["tests/nested", "tests/target"] {
        fs::create_dir(copy.0.join(name)).unwrap();
    }
    for name in ["tests/echo.qlt", "tests/nested/static.qlt"] {
        fs::copy(Path::new(FIRST).join(name), copy.0.join(name)).unwrap();
    }
    copy.write("ignored.qlt", "bad");
    copy.write("tests/target/generated.qlt", "bad");
    #[cfg(unix)]
    std::os::unix::fs::symlink(copy.0.join("ignored.qlt"), copy.0.join("tests/link.qlt")).unwrap();
    assert_eq!(original, suite(&copy.0, 0));
    copy.write(
        "tests/echo.qlt",
        &format!("{IMPORTS} #[test] fn z(){{{ASSERT}{ASSERT}}} #[test] fn a(){{{ASSERT}}}"),
    );
    let report = suite(&copy.0, 0);
    assert!(report.find("\"test\":\"z\"").unwrap() < report.find("\"test\":\"a\"").unwrap());
    assert_eq!(report.matches("\"case_id\":").count(), 4);
    let ids = report
        .split("\"case_id\":\"")
        .skip(1)
        .map(|s| &s[..64])
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(ids.len(), 4);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_mismatch_invalid_reference_and_unsupported_are_distinct() {
    let root = project(&format!(
        "{SOURCE}\npub unitary fn wide(q: Q<Bits<7>>) -> Q<Bits<7>> {{ q }}"
    ));
    root.write(
        "tests/witness.qlt",
        &format!(
            "{IMPORTS} use qli::main::wide;
        #[test] fn wrong() {{
            assert_eq!(denote(echo),permutation([1,0]));
            assert_eq!(denote(echo),permutation([0,0]));
            assert_eq!(denote(wide),permutation([0,1]));
            {ASSERT}
        }}"
        ),
    );
    let result = suite(&root.0, 1);
    for word in [
        "\"input_column\":0",
        "\"output_row\":0",
        "\"actual\":\"1\"",
        "\"expected\":\"0\"",
        "\"outcome\":\"mismatch\"",
        "\"outcome\":\"invalid_reference\"",
        "\"outcome\":\"unsupported\"",
        "\"passed\":1",
    ] {
        assert!(result.contains(word), "{word}: {result}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn logical_profiles_bind_the_selected_domain_without_claiming_a_target() {
    let root = Path::new("tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01/fourier");
    let three = profile(root, "f3", &[], 0);
    assert_eq!(profile(root, "f3", &["--paradigm=R_3"], 0), three);
    assert!(three.contains("\"coefficient_paradigm\":\"R_3\""));
    assert!(three.contains("\"logical_width\":3,"));
    assert!(three.contains("\"primitive_operations\":6,"));

    let refusal = profile(root, "f4", &["--paradigm=R_3"], 1);
    assert_eq!(profile(root, "f4", &[], 1), refusal);
    assert!(refusal.contains("\"code\":\"unsupported\""), "{refusal}");
    assert!(refusal.contains("main.qli:3:1: coefficient_domain:"));
    assert_eq!(refusal.matches("coefficient_domain").count(), 1);
    assert!(!refusal.contains("target_t_count"));

    let wide = profile(root, "f4", &["--paradigm=R_infty"], 0);
    assert_eq!(profile(root, "f4", &["--paradigm=R_infinity"], 0), wide);
    for field in [
        "\"coefficient_paradigm\":\"R_infty\"",
        "\"logical_width\":4,",
        "\"primitive_operations\":10,",
        "\"target_t_count\":null",
        "\"target_t_count_reason\":\"no target decomposition\"",
    ] {
        assert!(wide.contains(field), "{field}: {wide}");
    }
    let malformed = SourceRoot::new("pub unitary fn f4(");
    let invalid = profile(&malformed.0, "f4", &["--paradigm=R_infty"], 1);
    assert!(invalid.contains("\"code\":\"source_error\""));
}

#[test]
fn profile_domain_is_explicit_and_unique() {
    for args in [
        vec!["--paradigm="],
        vec!["--paradigm=R_4"],
        vec!["--paradigm=R_3", "--paradigm=R_infty"],
    ] {
        let result = profile(Path::new(FIRST), "shared", &args, 2);
        assert!(result.contains("\"code\":\"usage\""));
        assert!(result.contains("--paradigm=R_3|R_infty"));
    }
    let other = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli")).args([
            "test",
            FIRST,
            "--paradigm=R_infty",
            "--format=json",
        ]),
        2,
    );
    assert!(other.contains("\"code\":\"usage\""));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn profiling_checks_only_control_obligations_of_the_selected_implementation() {
    let roots = Path::new("tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01");
    let swap = roots.join("swap");
    let together = profile(&swap, "swap3", &[], 0);
    assert!(profile(&swap, "cx_reg", &[], 0).contains("\"controls\":1,"));
    let other = profile(&roots.join("without"), "swap3", &[], 0);
    for report in [together, other] {
        assert!(report.contains("\"controls\":3,"));
        assert!(report.contains("\"stored_primitive_operations\":3,"));
        assert!(report.contains("\"primitive_operations\":9,"));
        assert_eq!(report.matches("\"gate\":").count(), 3);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn standard_cnot_reports_the_checked_h_phase_h_storage() {
    let root = Path::new("tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01/cnot");
    let report = profile(root, "one_cnot", &[], 0);
    for field in [
        "\"primitive_operations\":3,",
        "\"controls\":1,",
        "\"definition_calls\":23,",
        "\"entry_source_call_sites\":1,",
        "\"compact_definitions\":24,",
        "\"stored_definition_counts\":{\"control\":1,\"dyadic_phase\":1,\"leaf\":2,\"rewire\":10,\"sequence\":10}",
        "\"gate\":\"dyadic_phase\",\"j\":1,\"k\":1",
    ] {
        assert!(report.contains(field), "{field}: {report}");
    }
    let gates: Vec<_> = report
        .split("\"gate\":\"")
        .skip(1)
        .map(|rest| rest.split_once('"').unwrap().0)
        .collect();
    assert_eq!(gates, ["h", "dyadic_phase", "h"]);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn compact_counts_match_shared_controlled_and_repeated_entries() {
    let root = Path::new(FIRST);
    for (entry, args, count, controls, repeats, iterations) in [
        ("shared", vec![], 4, 0, 0, 0),
        ("empty", vec![], 0, 0, 0, 0),
        ("controlled_pair", vec![], 3, 1, 0, 0),
        ("flip", vec!["--nat=n=0"], 0, 0, 1, 0),
        ("flip", vec!["--nat=n=3"], 9, 0, 1, 3),
    ] {
        let out = profile(root, entry, &args, 0);
        for (key, value) in [
            ("primitive_operations", count),
            ("controls", controls),
            ("repetitions", repeats),
            ("iterations", iterations),
        ] {
            assert!(out.contains(&format!("\"{key}\":{value},")), "{out}");
        }
        assert!(out.contains("\"target_t_count\":null"));
        if entry == "shared" {
            assert!(out.contains("\"entry_source_call_sites\":2,"));
            assert!(out.contains("\"stored_primitive_operations\":2,"));
        }
    }
    let scaled = SourceRoot::new(&format!(
        "{SOURCE}
        pub unitary fn medium(q: Q<Bit>) -> Q<Bit> {{ power(echo, 256)(q) }}
        pub unitary fn huge(q: Q<Bit>) -> Q<Bit> {{ power(medium, 256)(q) }}"
    ));
    let report = profile(&scaled.0, "huge", &[], 0);
    assert_eq!(report.matches("\"gate\":").count(), 2, "{report}");
    for metric in [
        "\"primitive_operations\":131072,",
        "\"repetitions\":257,",
        "\"iterations\":65792,",
        "\"stored_primitive_operations\":2,",
        "\"work_limit\":8192,",
    ] {
        assert!(report.contains(metric), "{report}");
    }
}

fn assert_probability_list(report: &str, expected: &[f64]) {
    let (_, tail) = report.split_once("\"probabilities\":[").unwrap();
    let (list, _) = tail.split_once(']').unwrap();
    let values: Vec<f64> = list
        .split(',')
        .map(|value| value.trim_matches('"').parse().unwrap())
        .collect();
    assert_eq!(values.len(), expected.len());
    for (value, expected) in values.iter().zip(expected) {
        assert!((value - expected).abs() < 1e-12, "{report}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn distribution_and_permutation_give_the_first_axis_weight_one() {
    let fixtures = Path::new("tests/fixtures/authoring_sessions/qlt-outcomes-v033/attempt-01");
    let ordinal = suite(&fixtures.join("ordinal"), 0);
    assert!(ordinal.contains("\"passed\":2"), "{ordinal}");
    assert!(ordinal.contains("\"profile\":\"exact-permutation-r3-v1\""));
    assert!(ordinal.contains("\"profile\":\"closed-probabilities-f64-v2\""));
    assert!(ordinal.contains("\"probability_order\":\"basis_ordinal\""));
    assert_probability_list(&ordinal, &[0., 1., 0., 0.]);

    // The reported reversed list must fail. Both the numeric witness and
    // the written key describe the same first differing measurement.
    let wrong = suite(&fixtures.join("reported"), 1);
    assert!(wrong.contains("\"passed\":1"));
    assert!(wrong.contains("\"outcome\":\"mismatch\""));
    assert!(wrong.contains("\"index\":1"), "{wrong}");
    assert!(wrong.contains("\"bits\":\"10\""));
    assert!(wrong.contains("outcome 10:"));
    assert_probability_list(&wrong, &[0., 1., 0., 0.]);

    let nested = suite(&fixtures.join("nested"), 0);
    assert_probability_list(&nested, &[0., 0.5, 0., 0.5, 0., 0., 0., 0.]);
    let old_protocol = suite(&fixtures.join("protocols"), 1);
    assert!(old_protocol.contains("\"passed\":1"), "{old_protocol}");
    assert!(old_protocol.contains("\"bits\":\"100\""));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[doc = include_str!("fixtures/authoring_sessions/shor21-budgets-v034/README.md")]
fn probabilities_lowers_three_bit_shor21_within_the_project_work_budget() {
    const BEFORE: &str =
        include_str!("fixtures/authoring_sessions/shor21-budgets-v034/shor21-t3-test.json");
    const MAIN: &str =
        include_str!("fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/shor21/main.qli");
    const TABLES: &str = include_str!(
        "fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/shor21/mod21anf.qli"
    );
    const SHOR: &str = include_str!(
        "fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/shor21/shor21_t3.qli"
    );
    const TEST: &str = include_str!(
        "fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/shor21/tests/readings.qlt"
    );
    assert!(BEFORE.contains("work_limit") && BEFORE.contains("producer work limit of 100000"));

    // The reading y has probability (2 + cos(3 pi y / 2)) / 16.
    let root = project(MAIN);
    root.write("mod21anf.qli", TABLES);
    root.write("shor21_t3.qli", SHOR);
    root.write("tests/readings.qlt", TEST);
    let report = suite(&root.0, 0);
    assert!(report.contains("\"passed\":1"), "{report}");
    assert_probability_list(&report, &[3., 2., 1., 2., 3., 2., 1., 2.].map(|w| w / 16.));

    // The same weights listed by printed word differ at the reading one.
    let printed = TEST.replace("[3, 2, 1, 2, 3, 2, 1, 2]", "[3, 3, 1, 1, 2, 2, 2, 2]");
    assert_ne!(printed, TEST);
    root.write("tests/readings.qlt", &printed);
    let wrong = suite(&root.0, 1);
    assert!(wrong.contains("\"outcome\":\"mismatch\""), "{wrong}");
    assert!(
        wrong.contains("\"bits\":\"100\"") && wrong.contains("\"index\":1"),
        "{wrong}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn simulation_catches_ghz_phase_and_missing_teleportation_correction() {
    let root = project(PROTOCOLS);
    root.write("tests/protocols.qlt", TESTS);
    let original = suite(&root.0, 0);
    assert_eq!(suite(&root.0, 0), original);
    assert_eq!(
        original
            .matches("\"assurance\":\"numerical_observation\"")
            .count(),
        2
    );
    assert!(original.contains("\"passed\":2"));
    for (mutant, key) in [
        (
            PROTOCOLS.replace("measure_z(h(a))", "measure_z(h(z(a)))"),
            "000",
        ),
        (
            PROTOCOLS.replace("    let bob = if phase_bit { z(bob) } else { bob };", ""),
            "100",
        ),
    ] {
        root.write("main.qli", &mutant);
        let out = suite(&root.0, 1);
        assert_eq!(out.matches("\"outcome\":\"mismatch\"").count(), 1, "{out}");
        assert!(out.contains(&format!("\"bits\":\"{key}\"")), "{out}");
        assert!(out.contains("\"expected\":\"0.25\""));
        assert!(out.contains("\"passed\":1"));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn distribution_reference_and_suite_allowance_are_checked() {
    let root = project("pub observe fn coin() -> Bit { measure_z(h(init0())) }");
    let input =
        |body: &str| {
            root.write("tests/coin.qlt",&format!(
        "use qli::main::coin; use qlt::sim::distribution; #[test] fn coin_test(){{{body}}}"))
        };
    input("assert_close!(probabilities(coin), distribution([1,1],3));");
    assert!(suite(&root.0, 1).contains("invalid_reference"));
    input(&"assert_close!(probabilities(coin), distribution([1,1],2));".repeat(11));
    let result = suite(&root.0, 1);
    assert!(result.contains("\"passed\":10"), "{result}");
    assert_eq!(
        result
            .matches("\"simulation_steps_reserved\":1000000")
            .count(),
        10
    );
    assert!(result.contains("\"outcome\":\"work_limit\""));
    let measured = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("test")
            .arg(&root.0)
            .args(["--format=json", "--work"]),
        1,
    );
    let (prefix, work) = measured.split_once(",\"work\":").unwrap();
    assert_eq!(result, format!("{prefix}}}\n\n"));
    assert_eq!(work.matches("\"assertion\":").count(), 11);
    assert_eq!(work.matches("\"name\":\"simulation\"").count(), 10);
    assert_eq!(work.matches("\"name\":\"suite_reservations\"").count(), 1);
    let shared = work
        .split_once("\"name\":\"suite_reservations\"")
        .unwrap()
        .1
        .split_once('}')
        .unwrap()
        .0;
    for field in [
        "\"scope\":\"suite\"",
        "\"state\":\"refused\"",
        "\"used\":10000000",
        "\"remaining\":0",
        "\"next_requested\":1000000",
    ] {
        assert!(shared.contains(field), "{shared}");
    }
    assert!(
        result.contains("1000000")
            && result.contains("10000000")
            && result.contains("at most 10")
            && result.contains("probabilities"),
        "{result}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn probabilities_checks_the_named_transform_before_comparing_outcomes() {
    let root = project("");
    let reference = |weights: &str| {
        root.write(
            "tests/flip.qlt",
            &format!(
                "use qli::main::main; use qlt::sim::distribution;
                 #[test] fn flipped() {{
                     assert_close!(probabilities(main), distribution([{weights}], 1));
                 }}"
            ),
        );
    };
    for (expression, bit) in [
        ("flip(init0())", 1),
        ("power(flip, 3)(init0())", 1),
        ("power(flip, 2)(init0())", 0),
        ("power(flip, 0)(x(init0()))", 1),
        ("adjoint(flip)(init0())", 1),
    ] {
        root.write(
            "main.qli",
            &format!(
                "unitary fn flip(q: Q<Bit>) -> Q<Bit> {{ x(q) }}
                 pub observe fn main() -> Bit {{ measure_z({expression}) }}"
            ),
        );
        let out = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("run")
                .arg(&root.0),
            0,
        );
        assert_eq!(out, format!("{bit}: 1.000000000000e0\n"), "{expression}");
        reference(if bit == 1 { "0, 1" } else { "1, 0" });
        assert!(suite(&root.0, 0).contains("\"outcome\":\"passed\""));

        reference(if bit == 1 { "1, 0" } else { "0, 1" });
        let wrong = suite(&root.0, 1);
        assert!(
            wrong.contains("\"outcome\":\"mismatch\""),
            "{expression}: {wrong}"
        );
        assert!(wrong.contains("\"bits\":\"0\""), "{wrong}");
    }
}

const ANALYSIS_034: &str = "tests/fixtures/authoring_sessions/analysis-v034/attempt-02";
const SOURCE_034: &str =
    include_str!("fixtures/authoring_sessions/analysis-v034/attempt-02/main.qli");

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_fourier_sign_axis_phase_and_arithmetic() {
    let report = suite(Path::new(ANALYSIS_034), 0);
    assert_eq!(report.matches("exact-dft-r3-v1").count(), 2, "{report}");
    assert!(report.contains("\"passed\":3"), "{report}");
    let root = project(SOURCE_034);
    let tests = root.0.join("tests/faults.qlt");
    let faults = include_str!("fixtures/authoring_sessions/analysis-v034/faults.qlt");
    fs::write(&tests, faults).unwrap();
    let mismatches = suite(&root.0, 1);
    assert_eq!(
        mismatches.matches("\"outcome\":\"mismatch\"").count(),
        3,
        "{mismatches}"
    );
    assert_eq!(
        mismatches.matches("\"input_column\":").count(),
        3,
        "{mismatches}"
    );
    assert!(
        mismatches.contains("\"outcome\":\"invalid_reference\""),
        "{mismatches}"
    );

    let test = "use qli::main::four; use qlt::math::dft; #[test] fn f() { assert_eq!(denote(four), dft(4)); }";
    fs::write(&tests, test).unwrap();
    let original = suite(&root.0, 0);
    let edited = SOURCE_034.replacen("{ qft2(q) }", "{ q }", 1);
    let changed = project(&edited);
    fs::write(changed.0.join("tests/faults.qlt"), test).unwrap();
    let result = suite(&changed.0, 1);
    let field = |s: &str, key: &str| {
        s.split_once(key)
            .unwrap()
            .1
            .split('"')
            .next()
            .unwrap()
            .to_owned()
    };
    assert!(result.contains("\"outcome\":\"mismatch\""), "{result}");
    for key in ["\"case_id\":\"", "\"artifact_sha256\":\""] {
        assert_ne!(field(&original, key), field(&result, key));
    }
    assert_eq!(
        field(&original, "\"reference_sha256\":\""),
        field(&result, "\"reference_sha256\":\"")
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn workspace_schedule_matches_hand_traces() {
    let root = Path::new(ANALYSIS_034);
    for (entry, live, scratch, actions, depth) in [
        ("parallel", 2, 0, 2, 1),
        ("serial", 1, 0, 2, 2),
        ("work", 2, 1, 3, 3),
        ("reuse", 2, 1, 6, 6),
    ] {
        let output = profile(root, entry, &["--lifetimes"], 0);
        for field in [
            format!("\"peak_live\":{live},"),
            format!("\"peak_workspace\":{scratch},"),
            format!("\"dependency_depth\":{depth},"),
            format!("\"logical_actions\":{actions},"),
            "\"expected_depth\":null".into(),
            "\"expected_depth_reason\":\"no branch probability model\"".into(),
        ] {
            assert!(output.contains(&field), "{field}: {output}");
        }
        if entry == "reuse" {
            assert_eq!(output.matches("\"slot\":0").count(), 2);
            for part in [
                "\"first_layer\":1,\"last_layer\":3",
                "\"first_layer\":4,\"last_layer\":6",
            ] {
                assert!(output.contains(part), "{output}");
            }
        }
    }
    // Source qif lowers to a controlled circuit, not RawOp::QuantumIf.
    let coherent = project(
        "unitary fn keep(q: Q<Bit>) -> Q<Bit> { q }
         pub unitary fn choose(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
             qif(c, q) { 0 => keep, 1 => h }
         }",
    );
    let output = profile(&coherent.0, "choose", &["--lifetimes"], 0);
    for field in [
        "\"logical_actions\":1,",
        "\"dependency_depth\":1,",
        "\"peak_live\":2,",
        "\"peak_workspace\":0,",
    ] {
        assert!(output.contains(field), "{field}: {output}");
    }
    for (entry, flags) in [
        ("branch", vec!["--lifetimes"]),
        ("work", vec!["--lifetimes", "--paradigm=R_infty"]),
    ] {
        let output = profile(root, entry, &flags, 1);
        assert!(output.contains("\"code\":\"unsupported\""), "{output}");
    }
    assert!(
        profile(root, "serial", &["--lifetimes", "--lifetimes"], 2).contains("\"code\":\"usage\"")
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn structural_compute_profiles_the_literal_words_and_keeps_source_errors() {
    let study = Path::new("tests/fixtures/authoring_sessions/analysis-v034");
    for (case, entry, depth, live, work) in [
        ("attempt-01", "work", 3, 2, 11),
        ("direct-phase", "work", 3, 2, 11),
        ("direct-single", "work", 3, 2, 11),
        ("direct-standalone", "work", 3, 2, 11),
        ("direct-pair", "keep", 5, 5, 20),
    ] {
        for flags in [&[][..], &["--lifetimes"]] {
            let output = profile(&study.join(case), entry, flags, 0);
            for field in [
                format!(
                    "\"first_layer\":1,\"last_layer\":{depth},\"operation\":0,\"scope_form\":\"structural_xor\",\"slot\":0"
                ),
                format!("\"dependency_depth\":{depth},"),
                format!("\"logical_actions\":{depth},"),
                format!("\"peak_live\":{live},\"peak_workspace\":1,"),
                format!("\"work_used\":{work}}}"),
            ] {
                assert!(output.contains(&field), "{case}, {field}: {output}");
            }
        }
    }
    // The first two sources import qft3. Its unused fold no longer blocks
    // this entry. Keep the historical refusal below and exercise a false
    // data-action claim for the negative control.
    let phase = include_str!("fixtures/authoring_sessions/analysis-v034/direct-phase/main.qli");
    let wrong_action = SourceRoot::new(&phase.replace(
        "with_computed(q, predicate)",
        "let q = clean(q, x) { |d,w| (d,w) }; with_computed(q, predicate)",
    ));
    for flags in [&[][..], &["--lifetimes"]] {
        let refused = profile(&wrong_action.0, "work", flags, 1);
        assert!(refused.contains("\"code\":\"source_error\""), "{refused}");
        assert!(
            refused.contains("contract: clean workspace restoration failed")
                && !refused.contains("dependency_depth"),
            "{refused}"
        );
    }
}

#[test]
fn direct_scope_study_preserves_sources_and_prior_results() {
    let first = include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/main.qli");
    let phase = include_str!("fixtures/authoring_sessions/analysis-v034/direct-phase/main.qli");
    let single = include_str!("fixtures/authoring_sessions/analysis-v034/direct-single/main.qli");
    let standalone =
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-standalone/main.qli");
    assert_eq!(first.replace("|a| z(a)", "|a| phase[1,1](a)"), phase);
    assert!(single.contains("|a| z(a)") && standalone.contains("|a| phase[1,1](a)"));
    assert!(
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-phase/result.json")
            .contains("invalid_ir: contract")
    );
    for result in [
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-single/result.json"),
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-standalone/result.json"),
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-pair/result.json"),
    ] {
        assert!(result.contains("operation has no prototype depth rule"));
    }
    for manifest in [
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-phase/Qlirgo.toml"),
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-single/Qlirgo.toml"),
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-standalone/Qlirgo.toml"),
        include_str!("fixtures/authoring_sessions/analysis-v034/direct-pair/Qlirgo.toml"),
    ] {
        assert_eq!(
            manifest,
            include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/Qlirgo.toml")
        );
    }
}

#[test]
fn workspace_study_preserves_the_original_request_and_refusal_stages() {
    let note = include_str!("fixtures/authoring_sessions/analysis-v034/README.md");
    let first = include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/main.qli");
    let initial = include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/initial.json");
    let projection = include_str!("fixtures/authoring_sessions/analysis-v034/initial-work.json");
    let native = include_str!("fixtures/authoring_sessions/analysis-v034/native-work.json");
    assert!(initial.contains("malformed_test") && initial.contains("tests/exact.qlt:4:20"));
    assert!(projection.contains("unsupported") && projection.contains("sized preparation profile"));
    assert!(native.contains("invalid_ir: contract") && native.contains("main::work"));
    assert!(first.contains("pub unitary fn work") && first.contains("work(work(q))"));
    assert!(SOURCE_034.contains("scoped(scoped(q))"));
    assert!(note.contains("1–3, 4–6") && note.contains("native-work.json"));
    // Changing the selected entry must not change the Fourier or arithmetic oracle.
    assert_eq!(
        include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/tests/exact.qlt"),
        include_str!("fixtures/authoring_sessions/analysis-v034/attempt-02/tests/exact.qlt"),
    );
    assert_eq!(
        include_str!("fixtures/authoring_sessions/analysis-v034/attempt-01/Qlirgo.toml"),
        include_str!("fixtures/authoring_sessions/analysis-v034/attempt-02/Qlirgo.toml"),
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn grouped_qlt_imports_explain_the_supported_form() {
    let root = project(SOURCE);
    root.write("tests/group.qlt", "use qli::main::{a, b};");
    let report = suite(&root.0, 1);
    assert!(report.contains("one import per `use`"), "{report}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn lifetime_profile_keeps_the_raw_refusal_location() {
    let root = project("pub unitary fn fine(q: Q<Bit>) -> Q<Bit> {\n    phase[1,4](q)\n}");
    let report = profile(&root.0, "fine", &["--lifetimes"], 1);
    for text in [
        "\"code\":\"unsupported\"",
        "main.qli:2:5:",
        "finite Raw phase",
    ] {
        assert!(report.contains(text), "{report}");
    }
    assert!(!report.contains("dependency_depth"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn both_profiles_report_the_actual_computed_form_in_both_entry_shapes() {
    let root = project(
        "use std::gate::z;
classical fn marked(((a, b), c): ((Bit, Bit), Bit)) -> Bit { a and not b and c }
pub unitary fn oracle(q: Q<((Bit, Bit), Bit)>) -> Q<((Bit, Bit), Bit)> {
    with_computed(q, marked) { |flag| z(flag) }
}
pub unitary fn wrapped(q: Q<((Bit, Bit), Bit)>) -> Q<((Bit, Bit), Bit)> { oracle(q) }
pub unitary fn unrelated(q: Q<Bit>) -> Q<Bit> { h(q) }",
    );
    let plain = profile(&root.0, "unrelated", &[], 0);
    assert!(
        plain.contains("\"profile\":\"hierarchy-logical-v1\""),
        "{plain}"
    );
    for (entry, form, depth) in [("oracle", "structural_xor", 5), ("wrapped", "xor_table", 3)] {
        let report = finite_schedule(&root.0, entry, 3, 1, depth, depth);
        assert!(
            report.contains(&format!("\"scope_form\":\"{form}\"")),
            "{report}"
        );
        let text = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("profile")
                .arg(&root.0)
                .arg(format!("--entry=main::{entry}"))
                .arg("--lifetimes"),
            0,
        );
        assert!(text.contains(form), "{text}");
    }
}

fn finite_schedule(
    root: &Path,
    entry: &str,
    width: usize,
    scratch: usize,
    actions: usize,
    depth: usize,
) -> String {
    let logical = profile(root, entry, &[], 0);
    let lifetime = profile(root, entry, &["--lifetimes"], 0);
    assert!(
        logical.contains("\"profile\":\"finite-logical-v1\""),
        "{logical}"
    );
    assert!(
        logical.contains(&format!("\"logical_width\":{width},")),
        "{logical}"
    );
    assert!(logical.contains("\"target_t_count\":null"), "{logical}");
    assert!(
        lifetime.contains("\"profile\":\"raw-workspace-v1\""),
        "{lifetime}"
    );
    for report in [&logical, &lifetime] {
        for field in [
            format!("\"data_width\":{width},"),
            format!("\"peak_workspace\":{scratch},"),
            format!("\"peak_live\":{},", width + scratch),
            format!("\"logical_actions\":{actions},"),
            format!("\"dependency_depth\":{depth},"),
            "\"native_request_sha256\":\"".into(),
            "\"coefficient_paradigm\":\"R_3\"".into(),
        ] {
            assert!(report.contains(&field), "{field}: {report}");
        }
    }
    fn subject(report: &str) -> &str {
        report
            .split_once("\"subject\":{")
            .unwrap()
            .1
            .split_once('}')
            .unwrap()
            .0
    }
    assert_eq!(subject(&logical), subject(&lifetime));
    logical
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn reversible_table_counts_one_layer_and_preserves_the_other_profile_boundaries() {
    let root = project(
        "classical fn add_low((a,b): (Bit,Bit)) -> (Bit,Bit) { (a, a xor b) }
pub unitary fn table(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> {
    basis q as z { add_low(z) }
}
pub unitary fn wrapped(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> {
    let (a,b) = split(q);
    let (a,b) = split(table(join(h(a),b)));
    join(a,h(b))
}
pub unitary fn empty(q: Q<Unit>) -> Q<Unit> { basis q as z { z } }
pub isometry fn conservative(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> { table(q) }
pub observe fn drop_work() -> Bit { discard(init0()); measure_z(init0()) }
pub observe fn read() -> Bit { measure_z(init0()) }",
    );
    let table = finite_schedule(&root.0, "table", 2, 0, 1, 1);
    assert!(table.contains("\"lifetimes\":[]"), "{table}");
    finite_schedule(&root.0, "wrapped", 2, 0, 3, 3);
    let wide = profile(&root.0, "table", &["--paradigm=R_infty"], 0);
    assert!(
        wide.contains("\"coefficient_paradigm\":\"R_infty\""),
        "{wide}"
    );
    let target = profile(&root.0, "table", &["--target=clifford-t"], 1);
    for field in [
        "\"outcome\":\"failed\"",
        "\"outcome\":\"unsupported\"",
        "\"target_t_count\":null",
        "\"logical_actions\":1,",
    ] {
        assert!(target.contains(field), "{field}: {target}");
    }
    let plain = profile(&root.0, "empty", &[], 0);
    assert!(
        plain.contains("\"profile\":\"hierarchy-logical-v1\""),
        "{plain}"
    );
    let zero = profile(&root.0, "empty", &["--lifetimes"], 0);
    assert!(zero.contains("\"logical_actions\":0,") && zero.contains("\"data_width\":0,"));
    let actual = profile(&root.0, "conservative", &["--lifetimes"], 0);
    assert!(actual.contains("\"logical_actions\":1,"), "{actual}");
    for entry in ["drop_work", "read", "conservative"] {
        let result = profile(&root.0, entry, &[], 1);
        assert!(
            result.contains("pure unitary") && result.contains("\"code\":\"unsupported\""),
            "{result}"
        );
    }
    if !cfg!(feature = "packaged-kernel") {
        let missing = format!("--lean-kernel={}", root.0.join("absent").display());
        for flags in [&[missing.as_str()][..], &["--lifetimes", &missing]] {
            let failed = profile(&root.0, "table", flags, 1);
            assert!(failed.contains("cannot resolve Lean checker"), "{failed}");
            assert!(!failed.contains("logical_actions"));
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn raw_schedule_expands_the_checked_control_and_tracks_both_owners() {
    let root = project(
        "pub unitary fn cx(c: Q<Bit>, t: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
            cnot(ctrl c, excl t);
            (c,t)
        }
        pub unitary fn linked(c: Q<Bit>, t: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
            let (c,t) = cx(h(c),t);
            (h(c),phase[1,3](t))
        }
        unitary fn pair(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> {
            let (a,b) = split(q);
            let (a,b) = cnot(a,b);
            join(a,h(b))
        }
        pub unitary fn reversed(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> {
            let (a,b) = split(q);
            adjoint(pair)(join(h(a),b))
        }",
    );
    // The control's first H precedes the controlled H/phase/H. Afterwards
    // the final two operations can run in parallel on the returned owners.
    // The adjoint moves the final target H before the CNOT. Only that order
    // allows the two H gates on opposite wires to share the first layer.
    for (entry, actions, depth) in [("cx", 3, 3), ("linked", 6, 5), ("reversed", 5, 4)] {
        let report = profile(&root.0, entry, &["--lifetimes"], 0);
        for field in [
            format!("\"logical_actions\":{actions},"),
            format!("\"dependency_depth\":{depth},"),
            "\"peak_live\":2,".into(),
            "\"peak_workspace\":0,".into(),
        ] {
            assert!(report.contains(&field), "{field}: {report}");
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn profiling_refuses_erased_workspace_even_alongside_visible_scratch() {
    let root = project(
        "use std::gate::z;
use std::state::init0;
classical fn both((a, b): (Bit, Bit)) -> Bit { a and b }
pub unitary fn keep(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { q }
pub unitary fn oracle(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { with_computed(q, both) { |f| z(f) } }
pub unitary fn step(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {
    let (a, b) = split(oracle(q));
    oracle(join(h(a), h(b)))
}
pub unitary fn direct1(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { oracle(q) }
pub unitary fn power1(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { power(oracle, 1)(q) }
pub unitary fn adjoint1(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { adjoint(oracle)(q) }
pub unitary fn direct3(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { step(step(step(q))) }
pub unitary fn power3(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { power(step, 3)(q) }
pub unitary fn arm(c: Q<Bit>, q: Q<(Bit, Bit)>) -> (Q<Bit>, Q<(Bit, Bit)>) { qif(c, q) { 0 => keep, 1 => oracle } }
pub unitary fn matched(c: Q<Bit>, q: Q<(Bit, Bit)>) -> (Q<Bit>, Q<(Bit, Bit)>) {
    qmatch(c, q) { 0 => keep, 1 => oracle }
}
pub unitary fn mixed(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { adjoint(oracle)(oracle(q)) }
pub unitary fn zero(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { power(oracle, 0)(q) }",
    );
    finite_schedule(&root.0, "direct1", 2, 1, 3, 3);
    finite_schedule(&root.0, "direct3", 2, 1, 24, 21);
    for entry in ["adjoint1", "power1", "power3", "arm", "matched", "mixed"] {
        for flags in [&[][..], &["--lifetimes"]] {
            let msg = profile(&root.0, entry, flags, 1);
            assert!(
                msg.contains("main.qli:") && msg.contains("hides workspace"),
                "{entry}: {msg}"
            );
            assert!(!msg.contains("peak_workspace") && !msg.contains("logical_actions"));
        }
    }
    finite_schedule(&root.0, "zero", 2, 0, 0, 0);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn profiling_identifies_the_scalar_in_the_selected_helper() {
    let root = project(
        "unitary fn scalar(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(h(q)) }
         pub unitary fn outer(q: Q<Bit>) -> Q<Bit> { scalar(q) }
         pub unitary fn plain(q: Q<Bit>) -> Q<Bit> { h(q) }",
    );
    for flags in [&[][..], &["--lifetimes"], &["--target=clifford-t"]] {
        let msg = profile(&root.0, "outer", flags, 1);
        assert!(
            msg.contains("main.qli:1:") && msg.contains("global_phase_eighth"),
            "{msg}"
        );
        assert!(!msg.contains("logical_actions") && !msg.contains("target_t_count"));
        profile(&root.0, "plain", flags, 0);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn finite_profiles_keep_native_and_resource_refusals() {
    let collision = project(
        "classical fn collapse((a,b): (Bit,Bit)) -> (Bit,Bit) { (a,a) }
         pub unitary fn test(q: Q<(Bit,Bit)>) -> Q<(Bit,Bit)> { basis q as z { collapse(z) } }",
    );
    let hidden = project(
        "classical fn mark(b: Bit) -> Bit { b }
         unitary fn oracle(q: Q<Bit>) -> Q<Bit> {
             with_computed(q, mark) { |a| phase[1,1](a) }
         }
         pub unitary fn test(c: Q<Bit>, t: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
             controlled(oracle)(c,t)
         }",
    );
    let fine = project(
        "classical fn mark(b: Bit) -> Bit { b }
         pub unitary fn test(q: Q<Bit>) -> Q<Bit> {
             let q = with_computed(q, mark) { |a| phase[1,1](a) };
             phase[1,4](q)
         }",
    );
    for (root, reason) in [
        (collision, "not injective"),
        (
            hidden,
            "contract scheduling requires a straight-line body without workspace",
        ),
        (fine, "finite Raw phase"),
    ] {
        for flags in [&[][..], &["--lifetimes"], &["--paradigm=R_infty"]] {
            let refusal = profile(&root.0, "test", flags, 1);
            assert!(refusal.contains(reason), "{refusal}");
            assert!(!refusal.contains("logical_actions") && !refusal.contains("peak_live"));
        }
    }
}

const V035: &str = "tests/fixtures/authoring_sessions/analysis-v035/first-source";

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn debug_tracks_reordered_wires_and_stops_unsupported_thinking_before_launch() {
    const SOURCE: &str = "tests/fixtures/authoring_sessions/analysis-v035/survey/source";
    for (entry, expected) in [
        ("low", r#"["ZI"]"#),
        ("high", r#"["IZ"]"#),
        ("back", r#"["HZ","HZ"]"#),
        ("turned_phase", r#"["IZ","HZ","HZ"]"#),
        ("uncompute", r#"["X","H","Z","Z","H","X"]"#),
    ] {
        let report = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli")).args([
                "debug",
                SOURCE,
                &format!("--entry=main::{entry}"),
                "--claim=I",
                "--format=json",
            ]),
            0,
        );
        assert!(
            report.contains(&format!(r#""matrix_product":{expected}"#)),
            "{report}"
        );
    }
    for entry in ["turn", "control", "eighth"] {
        let report = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli")).args([
                "debug",
                SOURCE,
                &format!("--entry=main::{entry}"),
                "--claim=I",
                "--format=json",
                "--thinking",
                "--qptl=/not-configured",
                "--codex=/not-configured",
            ]),
            1,
        );
        assert!(report.contains(r#""code":"unsupported""#), "{report}");
        assert!(!report.contains(r#""api":"#));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn clifford_t_counts_each_emitted_t_or_inverse_t_once() {
    let root = project(
        "use std::gate::{s, sdg, t, tdg, z, cnot};
pub unitary fn one_t(q: Q<Bit>) -> Q<Bit> { t(q) }
pub unitary fn one_tdg(q: Q<Bit>) -> Q<Bit> { tdg(q) }
pub unitary fn one_s(q: Q<Bit>) -> Q<Bit> { s(q) }
pub unitary fn one_sdg(q: Q<Bit>) -> Q<Bit> { sdg(q) }
pub unitary fn tdg_as_words(q: Q<Bit>) -> Q<Bit> { z(t(t(t(q)))) }
pub unitary fn seven_t(a: Q<Bit>, b: Q<Bit>, c: Q<Bit>) -> ((Q<Bit>, Q<Bit>), Q<Bit>) {
    let (b, c) = cnot(b, h(c));
    let (a, c) = cnot(a, tdg(c));
    let (b, c) = cnot(b, t(c));
    let (a, c) = cnot(a, tdg(c));
    let (b, c) = (t(b), h(t(c)));
    let (a, b) = cnot(a, b);
    let (a, b) = cnot(t(a), tdg(b));
    ((a, b), c)
}
pub unitary fn again(q: Q<Bit>) -> Q<Bit> { adjoint(one_tdg)(q) }
pub unitary fn inverse_pair(q: Q<Bit>) -> Q<Bit> { adjoint(pair)(q) }
unitary fn pair(q: Q<Bit>) -> Q<Bit> { s(t(q)) }",
    );
    let flags = ["--target=clifford-t"];
    for (entry, gate, count) in [
        ("one_s", "S", 0),
        ("one_sdg", "Sdg", 0),
        ("one_t", "T", 1),
        ("one_tdg", "Tdg", 1),
        ("again", "T", 1),
    ] {
        let out = profile(&root.0, entry, &flags, 0);
        for expected in [
            format!(r#""op":"{gate}""#),
            format!(r#""target_t_count":{count}"#),
            r#""gate_count":1"#.to_owned(),
        ] {
            assert!(out.contains(&expected), "{entry}: {out}");
        }
    }
    let pair = profile(&root.0, "inverse_pair", &flags, 0);
    assert!(
        pair.contains(
            r#""gates":[{"layer":1,"op":"Sdg","wires":[0]},{"layer":2,"op":"Tdg","wires":[0]}]"#
        ),
        "{pair}"
    );
    for (entry, count) in [("tdg_as_words", 3), ("seven_t", 7)] {
        let out = profile(&root.0, entry, &flags, 0);
        assert!(
            out.contains(&format!(r#""target_t_count":{count}"#)),
            "{out}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn clifford_t_uses_the_emitted_schedule_and_preserves_unsupported_logical_results() {
    let target = ["--target=clifford-t"];
    let output = profile(Path::new(V035), "hct", &target, 0);
    assert_eq!(profile(Path::new(V035), "hct", &target, 0), output);
    for value in [
        r#""gates":[{"layer":1,"op":"H","wires":[0]},{"layer":2,"op":"CNOT","wires":[0,1]},{"layer":3,"op":"T","wires":[1]}]"#,
        r#""output_order":[0,1]"#,
        r#""width":2"#,
        r#""depth":3"#,
        r#""target_t_count":1"#,
        r#""ancillas":0"#,
        r#""binding_sha256":"#,
    ] {
        assert!(output.contains(value), "{value}: {output}");
    }
    let root = Path::new("tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01/fourier");
    let refusal = profile(root, "f4", &["--paradigm=R_infty", target[0]], 1);
    for value in [
        r#""logical_width":4"#,
        r#""target_t_count":null"#,
        r#""outcome":"unsupported""#,
        "dyadic phase",
    ] {
        assert!(refusal.contains(value), "{value}: {refusal}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn debug_binds_the_actual_matrix_order_without_implicit_search() {
    for (entry, claim, word) in [
        ("hh", "I", r#"["H","H"]"#),
        ("hx", "Z", r#"["H","X","H"]"#),
        ("neg", "I", r#"["Z","X","Z","X"]"#),
    ] {
        let result = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli")).args([
                "debug",
                V035,
                &format!("--entry=main::{entry}"),
                &format!("--claim={claim}"),
                "--format=json",
            ]),
            0,
        );
        for value in [
            word,
            r#""status":"inconclusive""#,
            r#""phase":"exact""#,
            r#""native_request_sha256":""#,
        ] {
            assert!(result.contains(value), "{value}: {result}");
        }
        assert!(!result.contains(r#""api":"#));
    }
    for option in [
        "--thinking",
        "--codex=/somewhere",
        "--method=enumerate",
        "--replay=file",
    ] {
        let err = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli")).args([
                "debug",
                V035,
                "--entry=main::hh",
                "--claim=I",
                option,
                "--format=json",
            ]),
            2,
        );
        assert!(err.contains(r#""code":"usage""#));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn analysis_syntax_errors_keep_the_original_module_location() {
    let root = project("fn main() -> Bit { 0 }");
    root.write(
        "other.qli",
        "// source\npub unitary fn a(q: Q<Bit>) -> Q<Bit> { h(q }",
    );
    for (command, options) in [
        ("profile", &["--entry=other::a"][..]),
        ("test", &[]),
        ("debug", &["--entry=other::a", "--claim=I"]),
    ] {
        for json in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            cmd.arg(command).arg(&root.0).args(options);
            if json {
                cmd.arg("--format=json");
            }
            let result = cmd.output().unwrap();
            assert_eq!(result.status.code(), Some(1), "{result:?}");
            let message = String::from_utf8([result.stdout, result.stderr].concat()).unwrap();
            assert!(
                message.contains("other.qli:2:45: parse:") && message.contains("source_error"),
                "{message}"
            );
            assert!(!message.contains(root.0.to_str().unwrap()));
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn qdb_checks_concrete_obligations_of_the_selected_entry() {
    let root = project(
        "use std::gate::cnot;
use std::state::init0;
pub unitary fn hh(q: Q<Bit>) -> Q<Bit> { h(h(q)) }
pub unitary fn cx_reg(q: Q<Bits<2>>) -> Q<Bits<2>> { cnot(ctrl q[0], excl q[1]); q }
pub observe fn main() -> Bit { measure_z(hh(init0())) }",
    );
    let report = run_cli_report(
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("debug")
            .arg(&root.0)
            .args(["--entry=main::hh", "--claim=I", "--format=json"]),
        0,
    );
    assert!(report.contains("qdb.hierarchy.v1"), "{report}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn qdb_classifies_cases_before_replaying_a_numerical_mismatch() {
    let root = project(
        "use std::gate::x;
use std::state::init0;
pub unitary fn flip(q: Q<Bit>) -> Q<Bit> { x(q) }
pub observe fn coin() -> Bit { measure_z(h(init0())) }
fn main() -> Bit { 0 }",
    );
    root.write(
        "tests/a.qlt",
        "use qli::main::coin;
use qli::main::flip;
use qlt::sim::distribution;
use qlt::math::permutation;
#[test]
fn a() {
    assert_close!(probabilities(coin), distribution([1, 0], 1));
    assert_eq!(denote(flip), permutation([0, 1]));
    assert_eq!(denote(flip), permutation([1, 0]));
}",
    );
    let original = suite(&root.0, 1);
    root.write("report.json", &original);
    let ids: Vec<_> = original
        .split(r#""case_id":""#)
        .skip(1)
        .map(|s| s.split('"').next().unwrap())
        .collect();
    assert_eq!(ids.len(), 3, "{original}");
    for (id, expected, code) in [
        (ids[0], "reproduced_numerical_mismatch", 0),
        (ids[1], "exact mismatch has no numerical replay", 1),
        (ids[2], "not a mismatch", 1),
        ("deadbeef", "not in this QLT report", 1),
    ] {
        let report = run_cli_report(
            Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("debug")
                .arg(&root.0)
                .args([
                    &format!("--case={id}"),
                    &format!("--qlt-report={}", root.0.join("report.json").display()),
                    "--format=json",
                ]),
            code,
        );
        assert!(
            report.contains(expected) && !report.contains("stale_subject"),
            "{report}"
        );
        if id == ids[1] {
            assert!(
                report.contains("--entry") && report.contains("--claim"),
                "{report}"
            );
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn qdb_reproduces_only_the_bound_numerical_mismatch() {
    for (from, to, wrong, occupied) in [
        ("measure_z(h(a))", "measure_z(h(z(a)))", "000", [1, 2, 4, 7]),
        (
            "    let bob = if phase_bit { z(bob) } else { bob };",
            "",
            "100",
            [0, 2, 5, 7],
        ),
    ] {
        let root = project(&PROTOCOLS.replace(from, to));
        root.write("tests/protocols.qlt", TESTS);
        let original = suite(&root.0, 1);
        let case = original
            .split(r#""case_id":""#)
            .skip(1)
            .find(|s| s.contains("qdb.qlt.distribution.v1"))
            .unwrap();
        let id = case.split('"').next().unwrap();
        for item in [
            "written_first_bit_is_low",
            "absolute_tolerance",
            r#""native_request":""#,
            r#""artifact":""#,
            "qleisli::sim::run_closed",
            "denominator",
            "weights",
            "reference_sha256",
        ] {
            assert!(case.contains(item), "{item}");
        }
        // Keep the original reference and check all eight observed entries.
        // Basis ordinal = phase + 2*parity + 4*receiver in the Bell case.
        let probabilities = case
            .split_once(r#""probabilities":["#)
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0
            .split(',')
            .map(|s| s.trim_matches('"').parse::<f64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(probabilities.len(), 8);
        for (i, actual) in probabilities.into_iter().enumerate() {
            let expected = if occupied.contains(&i) { 0.25 } else { 0.0 };
            assert!((expected - actual).abs() <= 1e-12, "ordinal {i}: {actual}");
        }
        let check = |code| {
            run_cli_report(
                Command::new(env!("CARGO_BIN_EXE_qleisli"))
                    .arg("debug")
                    .arg(&root.0)
                    .args([
                        &format!("--case={id}"),
                        &format!("--qlt-report={}", root.0.join("report.json").display()),
                        "--format=json",
                    ]),
                code,
            )
        };
        root.write("report.json", &original);
        let result = check(0);
        assert!(result.contains("reproduced_numerical_mismatch"));
        assert!(result.contains(&format!(r#""bits":"{wrong}""#)));
        root.write(
            "report.json",
            &original.replace("written_first_bit_is_low", "reversed"),
        );
        assert!(check(1).contains("stale_subject"));
        root.write("report.json", &original);
        root.write("main.qli", PROTOCOLS);
        assert!(check(1).contains("stale_subject"));
    }
}
