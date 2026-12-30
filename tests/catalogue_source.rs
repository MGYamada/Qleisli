//! Source dependencies and original obligations in the v5 native catalogue.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
use common::SourceRoot;
use std::process::Command;

const ARMS: &str = "use std::state::init0;
pub unitary fn q1(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>) { qif(c, q) { 0 => { q }, 1 => { h(q) } } }
observe fn main() -> Bit { let (c, q) = q1(h(init0()), init0()); discard(c); measure_z(q) }";
const COMPUTE: &str = "use std::gate::z;
classical fn f(r: Bits<2>) -> Bit { r[0] and r[1] }
pub unitary fn oracle(q: Q<Bits<2>>) -> Q<Bits<2>> { with_computed(q, f) { |a| z(a) } }
unitary fn unused(q: Q<Bits<0>>) -> Unit { std::structure::consume_empty(q) }
fn main() -> Bit { 0 }";
const CALL: &str = "use std::gate::z;
use std::state::init0;
classical fn f(r: Bits<1>) -> Bit { r[0] }
unitary fn oracle(q: Q<Bits<1>>) -> Q<Bits<1>> { with_computed(q, f) { |a| z(a) } }
observe fn main() -> Bit {
    let q = put_bit[1, 0](h(init0()), std::structure::empty());
    let (b, e) = take_bit[1, 0](oracle(q));
    std::structure::consume_empty(e);
    measure_z(h(b))
}";
const RECURSION: &str = "unitary fn r[const n: Nat](q: Q<Bit>) -> Q<Bit> { if static n == 0 { q } else { r[n - 1](q) } }";

fn cli(root: &SourceRoot, action: &str, success: bool) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .current_dir(&root.0)
        .args([action, "."])
        .output()
        .unwrap();
    let result = format!(
        "{}{}",
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap()
    );
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 1 }),
        "{result}"
    );
    result
}

fn distribution(root: &SourceRoot) {
    let report = cli(root, "run", true);
    assert!(
        report.contains("0: 7.500000000000e-1") && report.contains("1: 2.500000000000e-1"),
        "{report}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn qualified_paths_are_collected_from_all_original_bodies_and_reexports() {
    let used = SourceRoot::new(CALL);
    let outcome = cli(&used, "run", true);
    assert!(outcome.contains("1: 1.000000000000e0"), "{outcome}");
    for header in ["", "#![no_implicit_prelude]\n"] {
        cli(
            &SourceRoot::new(&format!("{header}{COMPUTE}")),
            "check",
            true,
        );
    }
    // A sibling can use a path after the selected declaration has already
    // consulted the prelude. Reexport and leaf originals must both be retained.
    for (path, definition) in [
        ("std::measurement::measure_x", None),
        (
            "facade::read",
            Some("pub observe fn read(q:Q<Bit>)->Bit{measure_z(h(q))}"),
        ),
    ] {
        for used in [false, true] {
            let mut text = format!("{ARMS}\nobserve fn sibling(q:Q<Bit>)->Bit{{{path}(q)}}");
            if used {
                text = text.replace("measure_z(q)", "sibling(h(q))");
            }
            let root = SourceRoot::new(&text);
            if let Some(source) = definition {
                root.write("facade.qli", "pub use helper::read;");
                root.write("helper.qli", source);
            }
            distribution(&root);
            if definition.is_some() {
                root.write(
                    "helper.qli",
                    "observe fn read(q:Q<Bit>)->Bit{measure_z(h(q))}",
                );
                let error = cli(&root, "run", false);
                assert!(error.contains("not public"), "{error}");
            }
        }
    }
    for source in [COMPUTE, CALL] {
        let root =
            SourceRoot::new(&source.replace("std::structure::consume_empty", "helper::finish"));
        root.write(
            "helper.qli",
            "pub unitary fn finish(q:Q<Bits<0>>)->Unit{std::structure::consume_empty(q)}",
        );
        cli(&root, "check", true);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn checked_selections_keep_unused_imports_and_static_fold_calls_outside_the_selected_duties() {
    for text in [
        ARMS.to_owned(),
        format!("use std::transform::qft3;\n{ARMS}"),
        format!(
            "{ARMS}\n{}",
            "unitary fn g[const n: Nat](q: Q<Bit>) -> Q<Bit> { h(q) }
unitary fn folded(q: Q<Bit>) -> Q<Bit> { qfor static i in 0..2 carry r = q { yield g[1](r); } }"
        ),
        format!(
            "use std::gate::t;\n{ARMS}\n{}",
            "unitary fn g[const n: Nat](q: Q<Bit>) -> Q<Bit> { power(t, n)(q) }
unitary fn folded[const n: Nat](q: Q<Bit>) -> Q<Bit> {
    qfor static i in 0..n carry r = q { yield g[i](r); }
}
unitary fn outer(q: Q<Bit>) -> Q<Bit> { folded[2](q) }"
        ),
    ] {
        distribution(&SourceRoot::new(&text));
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn only_recursion_reachable_from_the_selected_invocation_blocks_v5() {
    for selection in ["qif", "qmatch"] {
        let source = format!("{ARMS}\n{RECURSION}").replace("qif(", &format!("{selection}("));
        let root = SourceRoot::new(&source);
        distribution(&root);
        root.write(
            "main.qli",
            &source.replace("1 => { h(q) }", "1 => { r[2](h(q)) }"),
        );
        let result = cli(&root, "run", false);
        assert!(
            result.contains("invalid_ir") || result.contains("unsupported"),
            "{result}"
        );
        // Common source checking is never restricted to the selected root.
        root.write("main.qli", &source.replace("r[n - 1](q)", "r[n](q)"));
        let result = cli(&root, "run", false);
        assert!(result.contains("decreas"), "{result}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn active_and_base_only_recursive_layers_locate_the_call_and_computed_scope() {
    let source = "use std::structure::{empty, consume_empty};
unitary fn layer[const n: Nat](q: Q<Bits<2>>) -> Q<Bits<2>> requires n <= 2 { if static n == 0 { q } else { h(excl q[n - 1]); layer[n - 1](q) } }
classical fn both(x: Bits<2>) -> Bit { x[0] and x[1] }
unitary fn mark(q: Q<Bits<2>>) -> Q<Bits<2>> { with_computed(q, both) { |f| phase[1, 1](f) } }
observe fn main() -> (Bit, Bit) {
    let r = put_bit[2, 1](init0(), put_bit[1, 0](init0(), empty()));
    let r = layer[2](mark(layer[2](r)));
    let (b0, r) = take_bit[2, 0](r);
    let (b1, rest) = take_bit[1, 0](r);
    consume_empty(rest);
    (measure_z(b0), measure_z(b1))
}";
    let root = SourceRoot::new(source);
    for count in [2, 0] {
        let name = format!("layer[{count}]");
        root.write("main.qli", &source.replace("layer[2]", &name));
        let error = cli(&root, "run", false);
        for text in [
            "main.qli:7:27: unsupported",
            "recursive call to main::",
            &name,
            "with_computed at main:4:48",
            "qfor static",
        ] {
            assert!(error.contains(text), "{error}");
        }
    }
    root.write(
        "main.qli",
        &source.replace("layer[2](mark(layer[2](r)))", "mark(r)"),
    );
    assert!(cli(&root, "run", true).contains("00: 1.000000000000e0"));
    let iterative = source.replace(
        "if static n == 0 { q } else { h(excl q[n - 1]); layer[n - 1](q) }",
        "qfor static i in 0..n carry q = q { h(excl q[i]); yield q; }",
    );
    root.write("main.qli", &iterative);
    let result = cli(&root, "run", true);
    for bits in ["00", "01", "10", "11"] {
        assert!(
            result.contains(&format!("{bits}: 2.500000000000e-1")),
            "{result}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn block_arms_replay_named_and_inline_transforms_with_their_relative_phase() {
    const SOURCE: &str = "use std::gate::{tdg,sdg,t,x,z};
unitary fn v(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) { qif(a, b) { 0 => tdg, 1 => { adjoint(t)(b) } } }
observe fn main() -> Bit { let (c,q) = v(h(init0()), x(init0())); discard(q); measure_z(h(c)) }";
    let arms = "0 => tdg, 1 => { adjoint(t)(b) }";
    for variant in [
        "0 => tdg, 1 => { h(b) }",
        "0 => sdg, 1 => { h(b) }",
        "0 => z, 1 => { adjoint(t)(b) }",
        "0 => z, 1 => { power(h, 0)(b) }",
        "0 => z, 1 => { power(h, 1)(b) }",
        "0 => z, 1 => { power(h, 2)(b) }",
        "0 => z, 1 => { tdg(b) }",
    ] {
        cli(
            &SourceRoot::new(&SOURCE.replace(arms, variant)),
            "check",
            true,
        );
    }
    let equal = cli(&SourceRoot::new(SOURCE), "run", true);
    assert!(equal.contains("0: 1.000000000000e0"), "{equal}");
    let different = cli(
        &SourceRoot::new(&SOURCE.replace("adjoint(t)(b)", "t(b)")),
        "run",
        true,
    );
    for bit in 0..=1 {
        assert!(
            different.contains(&format!("{bit}: 5.000000000000e-1")),
            "{different}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn transforms_replay_beside_workspace_scopes_and_nominal_basis_maps() {
    for source in [
        "use std::gate::tdg;
observe fn main() -> Bit { measure_z(clean(tdg(init0()), h) { |d, w| (h(d), w) }) }"
            .to_owned(),
        "use std::gate::t;
observe fn main() -> Bit {
    let (a, b) = dirty(adjoint(t)(init0()), init0(), h) { |d, w| (h(d), w) };
    discard(b);
    measure_z(a)
}"
        .to_owned(),
        "enum Toggle { Off, On }
observe fn main() -> Bit {
    let witness = basis unit(()) as _ { Toggle::On };
    discard(witness);
    measure_z(h(power(h, 2)(init0())))
}"
        .to_owned(),
        CALL.replace("::z;", "::{z, tdg};")
            .replace("measure_z(h(b))", "measure_z(tdg(b))"),
    ] {
        let report = cli(&SourceRoot::new(&source), "run", true);
        assert!(report.contains("0: 5.000000000000e-1"), "{report}");
        assert!(report.contains("1: 5.000000000000e-1"), "{report}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn local_record_reports_the_live_frame_at_the_ordinary_limit() {
    use std::fmt::Write as _;
    for width in 4..=8 {
        let mut prepare = String::new();
        let mut release = String::new();
        for i in 0..width {
            write!(&mut prepare, "let q{i} = h(init0()); ").unwrap();
            write!(&mut release, "discard(q{i}); ").unwrap();
        }
        for nominal in [false, true] {
            let body = if nominal {
                "read(Flag { set: measure_z(h(init0())) })"
            } else {
                "measure_z(h(init0()))"
            };
            let project = SourceRoot::new(&format!(
                "struct Flag {{ set: Bit }}
classical fn read(f: Flag) -> Bit {{ f.set }}
observe fn part() -> Bit {{ {body} }}
observe fn main() -> Bit {{ {prepare}let c = part(); {release}c }}"
            ));
            let checked = Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .current_dir(&project.0)
                .args(["check", ".", "--work"])
                .output()
                .unwrap();
            let report = format!(
                "{}{}",
                String::from_utf8(checked.stdout).unwrap(),
                String::from_utf8(checked.stderr).unwrap()
            );
            if nominal && width == 8 {
                assert_eq!(checked.status.code(), Some(1), "{report}");
                for detail in [
                    "limit",
                    "--ordinary-root-check",
                    "record `main::Flag`",
                    "8 live qubits",
                    "main::main",
                ] {
                    assert!(report.contains(detail), "{report}");
                }
            } else {
                assert!(checked.status.success(), "{report}");
                assert!(
                    report.contains("native_exact [per_request, measured]"),
                    "{report}"
                );
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn parked_call_reports_the_branch_and_its_source_gate_before_the_native_request() {
    const SOURCE: &str = "fn act(u: Bit, q: Q<Bit>) -> Q<Bit> { if u { x(q) } else { q } }
observe fn main() -> (Bit, Bit, Bit) {
    let c = init0();
    let b = act(measure_z(h(init0())), init0());
    let a = clean(init0(), h) { |d, w| (h(d), w) };
    (measure_z(a), measure_z(b), measure_z(c))
}";
    let refusal = cli(&SourceRoot::new(SOURCE), "run", false);
    for detail in [
        "main.qli:4:13: unsupported",
        "main::act",
        "unrelated live quantum owner",
        "main:1:39",
        "clean workspace at main:5:13",
    ] {
        assert!(refusal.contains(detail), "{refusal}");
    }
    assert!(!refusal.contains("native checker rejected"), "{refusal}");
    let reordered = SOURCE
        .replace("    let c = init0();\n", "")
        .replace("    let a =", "    let c = init0();\n    let a =");
    let inline = SOURCE.replace(
        "let b = act(measure_z(h(init0())), init0());",
        "let u = measure_z(h(init0())); let q = init0(); let b = if u { x(q) } else { q };",
    );
    let ordinary = SOURCE.replace("clean(init0(), h) { |d, w| (h(d), w) }", "h(init0())");
    for source in [reordered, inline, ordinary] {
        let result = cli(&SourceRoot::new(&source), "run", true);
        for bits in ["000", "010", "100", "110"] {
            assert!(
                result.contains(&format!("{bits}: 2.500000000000e-1")),
                "{result}"
            );
        }
    }
}
