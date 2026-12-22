//! Documentation discovery must never become execution or native acceptance.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use std::process::{Command, Output};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(args)
        .env("QLEISLI_KERNEL", "/nonexistent/discovery-checker")
        .env("QLEISLI_HIERARCHY_KERNEL", "/nonexistent/discovery-checker")
        .output()
        .unwrap()
}

#[test]
fn standalone_help_discovers_native_tools_without_project_or_checker() {
    for args in [&["--help"][..], &["help"][..]] {
        let output = run(args);
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("qleisli help ecosystem"));
        assert!(text.contains("qleisli --version"));
        assert!(text.contains("qlirgo/qlilint/qlifmt/qlidoc"));
        for role in [
            "QLT: mathematical tests",
            "QDB: failure/obligation navigation",
            "QCP: circuit/resource profiling",
        ] {
            assert!(text.contains(role));
        }
        assert!(text.contains("Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB."));
    }
}

#[test]
fn standalone_version_uses_package_metadata_without_a_project_or_checker() {
    let output = run(&["--version"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    assert_eq!(
        output.stdout,
        concat!("qleisli ", env!("CARGO_PKG_VERSION"), "\n").as_bytes()
    );
    for args in [
        &["--version", "--version"][..],
        &["--version", "--format=json"],
        &["--version", "check", "."],
        &["check", ".", "--version"],
        &["--version", "--lean-kernel=missing"],
        &["--help", "--version"],
    ] {
        let output = run(args);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {output:?}");
        if args.contains(&"--format=json") {
            assert!(String::from_utf8_lossy(&output.stdout).contains(r#""code":"usage""#));
        } else {
            assert!(output.stdout.is_empty());
        }
    }
}

#[test]
fn ecosystem_help_explains_independent_tools_and_analysis_commands() {
    let output = run(&["help", "ecosystem"]);
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    for name in [
        "qlirgo",
        "qlilint",
        "qlifmt",
        "qlidoc",
        "qleisliup",
        "qleisliup-init",
        "QLT — Qleisli Testsuite",
        "QDB — Qleisli Debugger",
        "QCP — Qleisli Circuit Profiler",
    ] {
        assert!(text.contains(name), "{name}: {text}");
    }
    assert!(text.contains("Earlier companion releases use qlinties."));
    assert!(text.contains("independent projects"));
    assert!(text.contains("not affiliated with"));
    assert!(text.contains("Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB."));
    assert!(text.contains("documentation only"));
}

#[test]
fn unavailable_tools_and_invalid_help_keep_usage_failures_and_discovery() {
    for args in [
        vec!["qlt"],
        vec!["qdb"],
        vec!["qcp"],
        vec!["qlippy"],
        vec!["qlinties"],
        vec!["qlilint"],
        vec!["help", "unknown"],
        vec!["--help", "--format=json"],
        vec!["help", "ecosystem", "--format=json"],
        vec![
            "help",
            "ecosystem",
            "--entry=main::f",
            "--module=main=/nonexistent/source",
        ],
        vec!["sized", "qlt"],
        vec!["interop", "qlt"],
    ] {
        let output = run(&args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        let text = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
        assert!(!text.contains("could not start"));
        let json = args.contains(&"--format=json") || args[0] == "interop";
        if json {
            assert!(text.contains("\"code\":\"usage\""), "{text}");
            assert!(text.contains("\"outcome\":\"error\""), "{text}");
        }
        // Project-route JSON usage diagnostics carry only the rejected
        // argument (#891); text usage and interop keep the discovery help.
        if json && args[0] == "--help" {
            assert!(
                text.contains(r#"unsupported argument \"--help\""#),
                "{text}"
            );
        } else if json && args[0] == "help" {
            assert!(
                text.contains(r#"unknown source command \"help\""#),
                "{text}"
            );
        } else {
            assert!(text.contains("qleisli help ecosystem"), "{args:?}: {text}");
        }
    }
}

#[test]
fn selected_source_usage_reports_analysis_command_availability() {
    // The selected-source help follows the text diagnostic; the JSON
    // diagnostic names only the missing module map (#891).
    let output = run(&["check", "--entry=main::main"]);
    assert_eq!(output.status.code(), Some(2));
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.starts_with("error: selected-source commands require --module="));
    assert!(text.contains("Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB."));
    let output = run(&["check", "--entry=main::main", "--format=json"]);
    assert_eq!(output.status.code(), Some(2));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("\"code\":\"usage\""));
    assert!(text.contains("selected-source commands require --module="));
    assert!(!text.contains("These analysis commands"), "{text}");
}
