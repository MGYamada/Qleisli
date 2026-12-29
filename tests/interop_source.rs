//! Source selection and diagnostics at the host interop boundary.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
use common::SourceRoot;
use std::process::Command;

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
