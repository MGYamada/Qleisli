//! Source selection and diagnostics at the host interop boundary.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
use common::SourceRoot;
use std::process::Command;

#[test]
fn published_interop_error_kinds_remain_exhaustive() {
    use qleisli::interop::InteropErrorKind::{self, *};

    // A downstream 0.3.5 client can match these categories without a wildcard.
    let code = |kind: InteropErrorKind| match kind {
        Parse => "parse",
        Unsupported => "unsupported",
        Limit => "limit",
        InvalidIr => "invalid_ir",
    };
    assert_eq!(
        [Parse, Unsupported, Limit, InvalidIr].map(code),
        ["parse", "unsupported", "limit", "invalid_ir"]
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn classified_resources_preserve_exports_and_checked_refusals() {
    use qleisli::interop::{self, OpenQasmExportError};

    let root = SourceRoot::new(
        "observe fn main() -> Bit { measure_z(clean(init0(), h) { |d,w| (h(d),w) }) }",
    );
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let (text, counts) = interop::export_openqasm3_with_resources(&program).unwrap();
    assert_eq!(
        interop::export_openqasm3_classified(&program, true).unwrap(),
        (text, Some(counts))
    );
    let plain = SourceRoot::new("observe fn main() -> Bit { measure_z(init0()) }");
    let program = qleisli::frontend::compile::compile_project(&plain.0).unwrap();
    let refusal = interop::export_openqasm3_with_resources(&program).unwrap_err();
    let error = interop::export_openqasm3_classified(&program, true).unwrap_err();
    assert!(matches!(error, OpenQasmExportError::Export(d) if d.error == refusal));
    let uncounted = interop::export_openqasm3_classified(&program, false).unwrap();
    assert_eq!(
        uncounted,
        (interop::export_openqasm3(&program).unwrap(), None)
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn all_source_actions_check_main_and_report_the_first_move() {
    let root = SourceRoot::new(
        "unitary fn unused(q: Q<Bit>) -> Q<Bit> { phase[1, 4](q) }
observe fn main() -> Bit { measure_z(h(init0())) }",
    );
    let moved = SourceRoot::new(
        "struct Pair { a: Bit, b: Bit }
classical fn first(p: Pair) -> Bit { p.a }
observe fn main() -> (Bit, Bit) {
    let p = Pair { a: 1, b: 0 };
    let x = first(p);
    let y = first(p);
    (x, y)
}",
    );
    for action in ["check", "run", "sample", "emit-ir", "emit-qasm", "emit-qir"] {
        let invoke = |project: &SourceRoot| {
            let mut args = vec![action, project.0.to_str().unwrap(), "--input=qli"];
            if action == "sample" {
                args.extend(["--shots=3", "--seed=1"]);
            }
            Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("interop")
                .args(args)
                .output()
                .unwrap()
        };
        let accepted = invoke(&root);
        assert!(accepted.status.success(), "{action}: {accepted:?}");
        let failed = invoke(&moved);
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        let report = String::from_utf8(failed.stdout).unwrap();
        let (primary, related) = report.split_once("\"related\":[").unwrap();
        assert!(
            primary.contains("\"line\":6") && primary.contains("\"column\":19"),
            "{report}"
        );
        assert!(
            related.contains("classical value moved here")
                && related.contains("\"line\":5")
                && related.contains("\"column\":19"),
            "{report}"
        );
    }
}

fn export(project: &SourceRoot, action: &str) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args([
            "interop",
            action,
            project.0.to_str().unwrap(),
            "--input=qli",
            "--format=json",
        ])
        .output()
        .unwrap();
    assert!(out.stderr.is_empty(), "{out:?}");
    (out.status.success(), String::from_utf8(out.stdout).unwrap())
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_points_to_the_project_call_after_measurement() {
    let root = SourceRoot::new(
        "use std::gate::x;
use std::state::init0;
observe fn main() -> (Bit, Bit) {
    let a = x(init0());
    let p = x(init0());
    let m = measure_z(a);
    let r = x(p);
    (m, measure_z(r))
}",
    );
    for action in ["emit-qasm", "emit-qir"] {
        let (ok, report) = export(&root, action);
        assert!(!ok && report.contains("\"unsupported\""), "{report}");
        assert!(
            report.contains("std::gate::x") && report.contains("before the first measurement"),
            "{report}"
        );
        assert!(
            report.contains("\"path\":\"main.qli\"") && report.contains("\"line\":7,\"column\":13"),
            "{report}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_tracks_the_empty_owner_on_either_side_of_measurement() {
    let source = "use std::structure::{empty, consume_empty};
observe fn main() -> Bit {
    let (b, e) = take_bit[1, 0](put_bit[1, 0](h(init0()), empty()));
    let m = measure_z(b);
    consume_empty(e);
    m
}";
    let after = SourceRoot::new(source);
    let before = SourceRoot::new(&source.replace(
        "let m = measure_z(b);\n    consume_empty(e);\n    m",
        "consume_empty(e);\n    measure_z(b)",
    ));
    for action in ["emit-qasm", "emit-qir"] {
        let (ok, expected) = export(&before, action);
        assert!(ok, "{expected}");
        let (ok, actual) = export(&after, action);
        assert!(ok, "{actual}");
        assert_eq!(actual, expected);
    }
    let allocates = SourceRoot::new(
        "observe fn main() -> (Bit, Bit) {
        let m = measure_z(init0());
        (m, measure_z(init0()))
    }",
    );
    for action in ["emit-qasm", "emit-qir"] {
        let (ok, report) = export(&allocates, action);
        assert!(!ok && report.contains("terminal observation"), "{report}");
    }
}
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn portable_source_refusals_locate_the_construct_and_check_the_qasm_alternative() {
    for (source, construct, line, column, suggest) in [
        ("struct Flag { set: Bit }
observe fn main() -> Bit { let f = Flag { set: measure_z(h(init0())) }; f.set }", "record `main::Flag`", 2, 36, true),
        ("use std::gate::{tdg, t, sdg, x, z, s};
observe fn main() -> Bit { measure_z(clean(init0(), h) { |d, w| (h(d), w) }) }", "clean workspace", 2, 38, true),
        ("use std::gate::{z,tdg};
use std::state::init0;
classical fn f(r: Bits<1>) -> Bit { r[0] }
unitary fn oracle(q: Q<Bits<1>>) -> Q<Bits<1>> { with_computed(q, f) { |a| z(a) } }
observe fn main() -> Bit {
    let q = put_bit[1, 0](h(init0()), std::structure::empty());
    let (b, e) = take_bit[1, 0](oracle(q));
    std::structure::consume_empty(e);
    measure_z(h(b))
}", "with_computed", 4, 50, true),
        ("enum E { A,B }
observe fn main()->Bit { let t = if measure_z(h(init0())) { E::B } else { E::A }; match t { E::A=>0,E::B=>1 } }", "enum `main::E`", 2, 61, false),
    ] {
        let project = SourceRoot::new(source);
        for args in [
            &["emit-ir", ".", "--output=out.qirf"][..],
            &["interop", "emit-ir", ".", "--input=qli"],
        ] {
            let result = Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .current_dir(&project.0).args(args).output().unwrap();
            assert_eq!(result.status.code(), Some(1), "{result:?}");
            let report = format!("{}{}",String::from_utf8(result.stdout).unwrap(),String::from_utf8(result.stderr).unwrap());
            assert!(report.contains("unsupported") && report.contains(construct), "{report}");
            if args[0] == "interop" {
                assert!(report.contains(&format!(r#""line":{line}"#)) &&
                        report.contains(&format!(r#""column":{column}"#)), "{report}");
            } else {
                assert!(report.contains(&format!("main.qli:{line}:{column}:")), "{report}");
            }
            assert_eq!(report.contains("interop emit-qasm"), suggest, "{report}");
            assert!(!project.0.join("out.qirf").exists());
        }
    }
}
