//! Diagnostic coverage for issue #368, including ordinary static execution.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;

use common::SourceRoot;
use qleisli::frontend::ast::Span;
use qleisli::frontend::compile::{ParsedProgram, check_project_with_kernel, compile_project};
use qleisli::frontend::parser::parse_module;
use qleisli::frontend::project::SourcePolicy;
use qleisli::interchange::native::Kernel;
use std::collections::BTreeMap;
use std::process::Command;

static ADJOINT: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    common::current_source_text(
        "tests/fixtures/authoring_sessions/common-diagnostics-v030/attempt-01/adjoint-observe/main.qli",
    )
});
static MISSING_ELSE: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    common::current_source_text(
        "tests/fixtures/authoring_sessions/common-diagnostics-v030/attempt-01/missing-else/main.qli",
    )
});
const QUALIFIED: &str = include_str!(
    "fixtures/authoring_sessions/common-diagnostics-v030/attempt-01/qualified-call/main.qli"
);
static REBIND: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    common::current_source_text(
        "tests/fixtures/authoring_sessions/common-diagnostics-v030/attempt-01/live-rebinding/main.qli",
    )
});

fn refusal(source: &str, code: &str, span: Span, message: &str) {
    let selected = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap_err();
    assert_eq!(selected.span(), span, "{selected}");
    assert!(selected.message().contains(message), "{selected}");
    let root = SourceRoot::new(source);
    let failure = check_project_with_kernel(
        &root.0,
        SourcePolicy::default(),
        &Kernel::new(
            root.0.join("must-not-invoke-native"),
            qleisli::edition::Edition::E2026,
        ),
    )
    .unwrap_err();
    assert_eq!(failure.code, code, "{failure:?}");
    assert_eq!(failure.primary.unwrap().span, span);
    assert_eq!(failure.message, selected.message());
}

#[test]
fn prepend_bit_diagnostics_distinguish_label_bodies_and_ordinary_calls() {
    for source in [
        "classical fn f(b: Bit) -> Bits<1> { prepend_bit[0](not b, empty_bits()) }",
        "unitary fn g(q: Q<Bits<1>>) -> Q<Bits<1>> { basis q as r { prepend_bit[0](not r[0], empty_bits()) } }",
    ] {
        for (spelling, code) in [
            ("prepend_bit[0]", "parse"),
            ("prepend_bit", "type_mismatch"),
        ] {
            let input = source.replace("prepend_bit[0]", spelling);
            let start = input.find("prepend_bit").unwrap();
            refusal(
                &input,
                code,
                Span::new(start, start + "prepend_bit".len()),
                "tuple label",
            );
        }
    }
    for input in [
        "fn f(b: Bit) -> Bits<1> { prepend_bit[0](not b, empty_bits()) }",
        "classical fn f(prepend_bit: Bits<1>) -> Bit { prepend_bit[0] }",
        "classical fn f((a,b): (Bit,Bit)) -> (Bit,Bit) { (not a, b xor a) }",
    ] {
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), input.into())]),
        )
        .unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn corrected_owner_group_examples_run_with_their_actual_interfaces() {
    let pair = "use std::gate::cnot;
        use std::state::init0;
        unitary fn pair(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) { cnot(h(a), b) }
        observe fn main() -> (Bit, Bit) {
            let (a, b) = pair(init0(), init0());
            let (a, b) = adjoint(pair)((a, b));
            (measure_z(a), measure_z(b))
        }";
    let product = "unitary fn product(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { q }
        observe fn main() -> (Bit, Bit) {
            let a = init0();
            let b = init0();
            let (a, b) = split(adjoint(product)(join(a, b)));
            (measure_z(a), measure_z(b))
        }";
    for source in [pair, product] {
        for operation in ["adjoint", "power"] {
            let corrected = if operation == "power" {
                source
                    .replace("adjoint(pair)", "power(pair, 1)")
                    .replace("adjoint(product)", "power(product, 1)")
            } else {
                source.to_owned()
            };
            let root = SourceRoot::new(&corrected);
            let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .arg("run")
                .arg(&root.0)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
        }
    }
}

fn check_refusal(root: &SourceRoot, json: bool) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
    command.arg("check").arg(&root.0);
    if json {
        command.arg("--format=json");
    }
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    String::from_utf8(if json { output.stdout } else { output.stderr }).unwrap()
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn authoring_reports_point_to_the_rejected_construct_on_both_routes() {
    for (case, token, code, guidance) in [
        ("macro", "!", "parse", "qleisli run"),
        ("classical", "let", "parse", "not (a xor b)"),
        ("integer", "u8", "type_mismatch", "Bits<N>"),
        ("runtime", "if", "parse", "else { if"),
        ("static", "if", "parse", "else { if"),
        ("semicolon", ";", "type_mismatch", "Remove this semicolon"),
        (
            "join",
            "join(init0(), init0(), init0())",
            "arity",
            "join(join(a, b), c)",
        ),
        (
            "split",
            "(a, b, c)",
            "type_mismatch",
            "let (ab, c) = split(q)",
        ),
        (
            "controls",
            "controlled(controlled(z))(a, b, c)",
            "arity",
            "join(b, c)",
        ),
        ("tuple", "(b, c)", "type_mismatch", "join(b, c)"),
    ] {
        let path = format!(
            "tests/fixtures/authoring_sessions/frontend-reports-v033/attempt-01/{case}/main.qli"
        );
        let source = std::fs::read_to_string(path).unwrap();
        let start = match token {
            "if" | ";" => source.rfind(token),
            _ => source.find(token),
        }
        .unwrap();
        refusal(
            &source,
            code,
            Span::new(start, start + token.len()),
            guidance,
        );
        let root = SourceRoot::new(&source);
        for json in [false, true] {
            let text = check_refusal(&root, json);
            assert!(text.contains(guidance), "{case}: {text}");
        }
    }
}

#[test]
fn semicolon_help_needs_an_implicit_result_and_matching_type() {
    for source in [
        "fn f()->Bit { 1 /* gap */ ; // tail\r\n}",
        "fn f(b: Bit)->Bit { if b { 1; } else { 0 } }",
        "fn pair()->(Bit, Bit) { (1, 0); }",
        "unitary fn id(q:Q<Bit>)->Q<Bit> { q; }",
    ] {
        let semi = source.find(';').unwrap();
        let code = if source.starts_with("unitary") {
            "ownership"
        } else {
            "type_mismatch"
        };
        refusal(
            source,
            code,
            Span::new(semi, semi + 1),
            "Remove this semicolon",
        );
    }
    for source in [
        "fn f()->Bit { for static i in 0..2 carry b = 0 { not b; yield } }",
        "fn f()->Bit { 1; () }",
        "fn f()->Bit { let b=1; }",
        "fn f()->Bit { 1; (1, 0); }",
        "fn f()->Bit { () ; }",
        "fn f()->Bit { missing(); }",
        "fn f()->Unit { init0(); }",
    ] {
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.into())]),
        )
        .unwrap_err();
        let text = error.message();
        assert!(!text.contains("Remove this semicolon"), "{text}");
    }
}

#[test]
fn rust_hints_do_not_override_resolved_names_or_specific_diagnostics() {
    for (source, token, code, hint) in [
        (
            "classical fn f(a: Bit) -> Bit { !a }",
            "!",
            "parse",
            "not a",
        ),
        (
            "fn f()->Unit { let v = vec![init0()]; () }",
            "!",
            "parse",
            "no macros",
        ),
        (
            "fn f()->Unit { join(init0()) }",
            "join(init0())",
            "arity",
            "takes two owners",
        ),
    ] {
        let start = source.find(token).unwrap();
        refusal(source, code, Span::new(start, start + token.len()), hint);
    }
    for name in ["i32", "u128", "usize", "isize"] {
        let source = format!("fn f(b:{name})->Bit{{0}}");
        let start = source.find(name).unwrap();
        refusal(
            &source,
            "type_mismatch",
            Span::new(start, start + name.len()),
            if name.ends_with("size") {
                "pointer-sized integer"
            } else {
                "fixed-width integer"
            },
        );
    }
    for source in [
        "enum usize { A, B } fn id(a:usize)->usize{a}",
        "enum u8 { A, B } fn id(a:u8)->u8{a}",
        "unitary fn id[const i32:Basis](q:Q<i32>)->Q<i32>{q}",
        "fn f()->Bit { if 1 { 0 } else { if 0 { 1 } else { 0 } } }",
        "classical fn f((a,b):(Bit,Bit))->Bit{not (a xor b)}",
    ] {
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.into())]),
        )
        .unwrap();
    }
    for (source, unwanted) in [
        ("fn f()->Unit{panic!()}", "no macros"),
        ("classical fn f(a:Bit)->Bit{a!;a}", "Boolean negation"),
        (
            "classical fn f(a:Bit)->Bit{a} unitary fn g(q:Q<Bit>)->Q<Bit>{!q}",
            "Boolean negation",
        ),
        ("fn f(b:i7)->Bit{0}", "fixed-width"),
        ("fn f()->Unit{let (a,b,c)=(1,0);()}", "split(q)"),
        ("fn f()->Unit{let (a,b,c)=split(missing);()}", "split(q)"),
        ("fn f()->Unit{controlled(h)(init0(), (1, 0))}", "join(b, c)"),
    ] {
        let text = check_refusal(&SourceRoot::new(source), false);
        assert!(!text.contains(unwanted), "{text}");
    }
}

#[test]
fn non_endomorphic_adjoint_names_the_effect_obligation_without_guessing_body_effects() {
    for source in [
        ADJOINT.as_str().to_owned(),
        ADJOINT.as_str().replace("observe fn m", "fn m"),
    ] {
        let start = source.find("adjoint(m)").unwrap() + "adjoint(".len();
        refusal(
            &source,
            "type_mismatch",
            Span::new(start, start + 1),
            "`m` takes `Q<Bit>` and returns `Bit`. Its inferred body effect must also be Unitary.",
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn mismatched_provider_types_explain_the_required_shape_without_blame_for_measurement() {
    let prep = "isometry fn prep(q: Q<Bit>) -> (Q<Bit>, Q<Bit>) { (q, init0()) }";
    for (transform, client) in [
        (
            "controlled",
            "pub isometry fn main(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, (Q<Bit>, Q<Bit>)) { controlled(prep)(c, q) }",
        ),
        (
            "adjoint",
            "pub fn main(pair: (Q<Bit>, Q<Bit>)) -> Q<Bit> { adjoint(prep)(pair) }",
        ),
    ] {
        let source = format!("{prep}\n{client}\n");
        let start = source.rfind("prep").unwrap();
        let message = format!(
            "For this `{transform}` call, the operation's result type must equal its argument type. \
             `prep` takes `Q<Bit>` and returns `(Q<Bit>,Q<Bit>)`. Its inferred body effect must also be Unitary."
        );
        refusal(
            &source,
            "type_mismatch",
            Span::new(start, start + 4),
            &message,
        );
        let root = SourceRoot::new(&source);
        for json in [false, true] {
            let text = check_refusal(&root, json);
            assert!(text.contains(&message), "{text}");
            assert!(!text.contains("measurement"), "{text}");
        }
    }
}

#[test]
fn endomorphic_observing_provider_still_reports_its_inferred_effect() {
    let source = "use std::state::init0;\x20
        fn m(q:Q<Bit>)->Q<Bit>{let b=measure_z(q); init0()}
        fn client(q:Q<Bit>)->Q<Bit>{adjoint(m)(q)}";
    let start = source.find("adjoint(m)").unwrap() + "adjoint(".len();
    refusal(
        source,
        "effect",
        Span::new(start, start + 1),
        "checked effect in the caller's module must be Unitary",
    );
}

#[test]
fn missing_else_points_at_its_if_including_static_nested_and_eof_cases() {
    for (source, marker) in [
        (MISSING_ELSE.as_str(), "if m"),
        ("fn f()->Bit{if static 1 == 1 {1}}", "if static"),
        ("fn f()->Unit{if 1 {()} else {if 0 {()}}}", "if 0"),
        ("// 日本語\r\nfn f()->Unit{if 1 {()}", "if 1"),
    ] {
        let start = source.find(marker).unwrap();
        refusal(
            source,
            "parse",
            Span::new(start, start + 2),
            "`if` without `else` is unsupported",
        );
        assert!(
            parse_module(source)
                .unwrap_err()
                .message
                .contains("else { () }")
        );
    }
}

#[test]
fn missing_else_shows_how_to_return_a_register_after_a_place_update() {
    let example = "let reg = if s { x(excl reg[1]); reg } else { reg };";
    for body in [
        "x(excl reg[1]);",
        "gate(ctrl data[0..2]);",
        "cnot(ctrl flag, excl data[i]);",
        "cnot(ctrl data[0], excl target);",
        "let u = gate(excl reg[1]); ()",
        "if t { x(excl reg[1]); reg } else { reg }",
    ] {
        let source = format!("// 日本語\r\nfn f()->Unit {{ if s {{ {body} }} }}");
        let start = source.find("if s").unwrap();
        refusal(&source, "parse", Span::new(start, start + 2), example);
        let error = parse_module(&source).unwrap_err();
        assert!(!error.message.contains("else { () }"), "{error}");
    }
    let root = SourceRoot::new("fn f()->Unit { if s { x(excl reg[1]); } }");
    for json in [false, true] {
        let message = check_refusal(&root, json);
        assert!(message.contains(example), "{message}");
    }
}

#[test]
fn missing_else_only_uses_access_places_in_the_runtime_then_block() {
    for body in [
        "if s { /* x(excl reg[1]); */ () }",
        "if s { f(excl, ctrl, excl(0), ctrl(1)); }",
        "x(excl reg[1]); if s { () }",
        "if check(ctrl reg[0]) { () }",
        "if static 1 == 1 { x(excl reg[1]); }",
        "if s { x(excl reg[0]); if t { () } }",
    ] {
        let source = format!("fn f()->Unit {{ {body} }}");
        let error = parse_module(&source).unwrap_err();
        assert!(error.message.contains("else { () }"), "{error}");
        assert!(!error.message.contains("let reg = if"), "{error}");
    }
    for body in ["x(excl q);", "z(ctrl q);"] {
        let source = format!("fn f()->Unit {{ if s {{ {body} }} }}");
        let error = parse_module(&source).unwrap_err();
        assert!(error.message.contains("let q = if s"), "{error}");
        assert!(error.message.contains("else { () }"), "{error}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn suggested_register_update_preserves_the_measured_condition() {
    let source = "use std::gate::x;
        use std::structure::{consume_empty, empty};
        observe fn main() -> (Bit, Bit) {
            let reg = put_bit[2, 1](init0(), put_bit[1, 0](init0(), empty()));
            let s = measure_z(h(init0()));
            let reg = if s { x(excl reg[1]); reg } else { reg };
            let (b, reg) = take_bit[2, 1](reg);
            let (a, reg) = take_bit[1, 0](reg);
            consume_empty(reg);
            let _ = measure_z(a);
            (s, measure_z(b))
        }";
    let root = SourceRoot::new(source);
    let program = compile_project(&root.0).unwrap();
    let outcomes = qleisli::sim::run_closed(&program, Default::default()).unwrap();
    for a in [false, true] {
        for b in [false, true] {
            let p = outcomes.get(&vec![a, b]).copied().unwrap_or(0.0);
            let expected = if a == b { 0.5 } else { 0.0 };
            assert!((p - expected).abs() < 1e-12, "{outcomes:?}");
        }
    }
}

#[test]
fn qualified_refusals_keep_the_original_target_and_retired_path_guidance() {
    // Preserve the first source's actual earlier import refusal separately.
    let start = QUALIFIED.find("init0").unwrap();
    refusal(
        QUALIFIED,
        "project",
        Span::new(start, start + 5),
        "std::state::init0",
    );
    for (path, code, message) in [
        ("std::observe::measure_z", "unknown_name", "std::observe"),
        ("helper::nested::f", "project", "helper::nested"),
        (
            "std::classical::parity",
            "unknown_name",
            "module `std::classical` has no name `parity`",
        ),
    ] {
        let source = QUALIFIED
            .replace("use std::quantum::init0;", "use std::state::init0;")
            .replace("std::observe::measure_z", path);
        let start = source.find(path).unwrap();
        refusal(&source, code, Span::new(start, start + path.len()), message);
    }
}

#[test]
fn incomplete_qualified_paths_do_not_suggest_importing_a_module_as_a_function() {
    for path in ["std::", "std::observe::", "helper::nested::"] {
        let source = format!("fn f()->Bit{{{path}}}");
        let error = parse_module(&source).unwrap_err();
        assert!(error.message.contains("complete the `module::item` path"));
        assert_eq!(&source[error.span.start..error.span.end], path);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_nested_qualified_call_needs_no_import_repair() {
    let source = "pub observe fn main()->Bit{measure_z(helper::nested::f(init0()))}";
    let helper = "pub unitary fn f(q:Q<Bit>)->Q<Bit>{x(q)}";
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([
            ("main".into(), source.into()),
            ("helper::nested".into(), helper.into()),
        ]),
    )
    .unwrap();
    let root = SourceRoot::new(source);
    std::fs::create_dir(root.0.join("helper")).unwrap();
    root.write("helper/nested.qli", helper);
    let program = compile_project(&root.0).unwrap();
    let outcomes =
        qleisli::sim::run_closed(&program, qleisli::sim::SimulationLimits::default()).unwrap();
    assert!((outcomes[&vec![true]] - 1.0).abs() < 1e-12);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn explicit_static_else_executes_only_the_selected_ordinary_arm() {
    for (predicate, expected) in [("1 == 1", true), ("1 == 0", false)] {
        let source = format!("observe fn main()->Bit{{if static {predicate} {{1}} else {{0}}}}");
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.clone())]),
        )
        .unwrap();
        let program = compile_project(&SourceRoot::new(&source).0).unwrap();
        let outcomes =
            qleisli::sim::run_closed(&program, qleisli::sim::SimulationLimits::default()).unwrap();
        assert_eq!(
            outcomes,
            BTreeMap::from([(vec![expected], 1.0)]),
            "{source}"
        );
    }
}

#[test]
fn live_quantum_rebinding_quotes_the_owner_and_keeps_the_ownership_refusal() {
    let start = REBIND.as_str().rfind("let a").unwrap() + 4;
    refusal(
        REBIND.as_str(),
        "ownership",
        Span::new(start, start + 1),
        "binding `a` would drop a live quantum owner",
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn source_refusals_use_one_category_in_cli_text_and_json() {
    for (source, code) in [
        (MISSING_ELSE.as_str(), "parse"),
        (QUALIFIED, "project"),
        (REBIND.as_str(), "ownership"),
    ] {
        let root = SourceRoot::new(source);
        for json in [false, true] {
            let text = check_refusal(&root, json);
            let marker = if json {
                format!("\"code\":\"{code}\"")
            } else {
                format!(": {code}: ")
            };
            assert_eq!(text.matches(&marker).count(), 1, "{text}");
            assert!(!text.contains("parse error:"), "{text}");
        }
    }
}

#[cfg(unix)]
#[test]
fn selected_native_rejections_keep_one_category_and_fail_closed_in_text_and_json() {
    use std::os::unix::fs::PermissionsExt;
    let root = SourceRoot::new("observe fn main()->Bit{1}");
    let checker = root.0.join("rejecting-checker");
    for code in ["invalid_ir", "limit"] {
        std::fs::write(
            &checker,
            format!(
                r#"#!/usr/bin/env python3
import hashlib
import sys
if sys.argv[1:] == ["--verify-request-stream"]:
    assert not sys.stdin.buffer.read()
    print('{{"format":"qleisli.kernel-result","version":1,"profile":"phase256-word-v1",'
          '"accepted":false,"code":"usage","stage":"usage"}}')
    sys.exit(2)
assert sys.argv[1:] == ["--verify-request"]
data = sys.stdin.buffer.read()
print("qleisli.native-result 4")
print(hashlib.sha256(data).hexdigest())
print("error")
print("{code}")
sys.exit(1)
"#
            ),
        )
        .unwrap();
        std::fs::set_permissions(&checker, std::fs::Permissions::from_mode(0o700)).unwrap();
        for json in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .arg("check")
                .arg(&root.0)
                .arg(format!("--lean-kernel={}", checker.display()));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert_eq!(output.status.code(), Some(1));
            let text = String::from_utf8(if json { output.stdout } else { output.stderr }).unwrap();
            let marker = if json {
                format!("\"code\":\"{code}\"")
            } else {
                format!(": {code}: ")
            };
            assert_eq!(text.matches(&marker).count(), 1, "{text}");
            if code == "limit" {
                assert!(text.contains("native checker limit in --"), "{text}");
                assert!(text.contains("exact work allowance"), "{text}");
                assert!(text.contains("while checking main::main"), "{text}");
                assert!(!text.contains("budget exhausted"), "{text}");
            } else {
                assert!(text.contains("Lean native checker rejected the artifact/request; no fallback while checking main::main"), "{text}");
            }
            if json {
                assert!(!text.contains(&format!("{code}: Lean")), "{text}");
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn explicit_else_imports_and_inferred_unitary_adjoint_still_execute() {
    let imports = "use std::state::init0; use std::gate::x; ";
    for source in [
        MISSING_ELSE
            .as_str()
            .replace("if m { x(excl r); }", "if m { x(excl r); () } else { () };"),
        QUALIFIED
            .replace("std::observe::measure_z(init0())", "measure_z(init0())")
            .replace("use std::quantum::init0;", "use std::state::init0;"),
        format!(
            "{imports} observe fn m(q:Q<Bit>)->Q<Bit>{{x(q)}} observe fn main()->Bit{{measure_z(adjoint(m)(init0()))}}"
        ),
    ] {
        let root = SourceRoot::new(&source);
        let program = compile_project(&root.0).unwrap();
        let outcomes =
            qleisli::sim::run_closed(&program, qleisli::sim::SimulationLimits::default()).unwrap();
        let expected = if source.contains("adjoint(m)") {
            vec![true]
        } else if source.contains("if m") {
            vec![false, false]
        } else {
            vec![false]
        };
        // Ordinary H Z H is numerical here; retain every ordered outcome and
        // check any mathematical-zero tail with the existing engineering bound.
        assert_eq!(expected.len(), program.raw().classical_outputs.len());
        let probability = outcomes.get(&expected).expect("expected ordered output");
        assert!((probability - 1.0).abs() < 1e-12, "{source}");
        for (bits, probability) in &outcomes {
            let requested = if bits == &expected { 1.0 } else { 0.0 };
            assert_eq!(bits.len(), expected.len());
            assert!(probability.is_finite() && *probability >= 0.0);
            assert!((probability - requested).abs() < 1e-12, "{source}");
        }
        assert!((outcomes.values().sum::<f64>() - 1.0).abs() < 1e-12);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_exact_work_separates_computed_lowering_from_the_refused_root_charge() {
    let path = std::path::Path::new("tests/fixtures/authoring_sessions/computed-exact-v034");
    // The original now fits because original-source checks use their own
    // finite native ledger. Two uncalled roots each fit independently, but
    // their native receipts exceed the shared project allowance together.
    qleisli::frontend::compile::check_project_diagnostic(path).unwrap();
    let project = SourceRoot::new(&std::fs::read_to_string(path.join("main.qli")).unwrap());
    project.write(
        "zz.qli",
        "unitary fn alpha(q:Q<Bit>)->Q<Bit>{
        qfor static i in 0..1000 carry q = q {yield h(h(h(q)));}
    }
    unitary fn beta(q:Q<Bit>)->Q<Bit>{
        qfor static i in 0..1000 carry q = q {yield h(h(h(h(q))));}
    }",
    );
    let err = qleisli::frontend::compile::check_project_diagnostic(&project.0).unwrap_err();
    assert_eq!(err.code, "limit", "{err:?}");
    let message = &err.message;
    assert!(message.contains("The project was charged"), "{message}");
    let request = message
        .split_once("native root check requested ")
        .unwrap()
        .1;
    let (cost, rest) = request.split_once(" units with ").unwrap();
    let remaining = rest
        .split_once(" remaining")
        .unwrap()
        .0
        .parse::<usize>()
        .unwrap();
    assert!(cost.parse::<usize>().unwrap() > remaining, "{message}");
    assert!(
        message.contains(&format!("charged {} of 20000000", 20_000_000 - remaining)),
        "{message}"
    );
    assert!(message.contains("with_computed lowering"), "{message}");
    for root in ["main::oracle", "main::main"] {
        assert!(
            message
                .split("Lowering at main:4:5 used ")
                .skip(1)
                .any(|row| {
                    let Some((units, name)) = row.split_once(" units in root ") else {
                        return false;
                    };
                    units.parse::<usize>().is_ok_and(|n| n > 0) && name.starts_with(root)
                }),
            "{message}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_work_names_the_expensive_helper_even_when_main_is_checked_last() {
    // #661. The two helpers perform very different amounts of exact work.
    let source = r#"use std::gate::x;
use std::structure::{empty, consume_empty};
unitary fn keep(q:Q<Bit>)->Q<Bit> { q }

observe fn by_qmatch() -> (Bit, Bit, Bit) {
    let sel = put_bit[2, 1](init0(), put_bit[1, 0](h(init0()), empty()));
    let (sel, t) = qmatch(sel, init0()) { 0 => keep, 1 => keep, 2 => keep, 3 => x };
    let (b, sel) = take_bit[2, 1](sel);
    let (a, sel) = take_bit[1, 0](sel);
    consume_empty(sel);
    (measure_z(a), measure_z(b), measure_z(t))
}

observe fn by_block_arm() -> (Bit, Bit) {
    let target = init0();
    let (c, t) = qif(h(init0()), target) { 0 => { let q = h(target); h(q) }, 1 => x };
    (measure_z(c), measure_z(t))
}
observe fn main() -> ((Bit, Bit, Bit), (Bit, Bit)) { (by_qmatch(), by_block_arm()) }
"#;
    let root = SourceRoot::new(source);
    let err = qleisli::frontend::compile::check_project_diagnostic(&root.0).unwrap_err();
    assert_eq!(err.code, "limit", "{err:?}");
    assert!(
        err.message
            .contains("native project source work budget exhausted"),
        "{err:?}"
    );
    assert!(
        err.message
            .contains("of 20000000 source work units, next requested"),
        "{err:?}"
    );
    assert!(!err.message.contains("exact matrix work budget exhausted"));
    assert!(
        err.message.contains("main::by_block_arm at main:14:1"),
        "{err:?}"
    );
    assert!(
        err.message.contains("main::by_qmatch at main:5:1"),
        "{err:?}"
    );
    assert!(
        err.message.contains("of 20000000 exact work units"),
        "{err:?}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn native_readout_refusal_points_to_the_written_operation_across_a_helper() {
    // #1087. Preserve the precise diagnostic for the original three-qubit
    // example even when the preparation moves into another declaration.
    let source = r#"use std::structure::empty;

isometry fn zeros3() -> Q<Bits<3>> {
    put_bit[3, 0](init0(), put_bit[2, 0](init0(), put_bit[1, 0](init0(), empty())))
}

classical fn marked(w: Bits<3>) -> Bit { w[0] and not w[1] and w[2] }

unitary fn oracle(q: Q<Bits<3>>) -> Q<Bits<3>> {
    with_computed(q, marked) { |flag| z(flag) }
}

observe fn readout3(q: Q<Bits<3>>) -> Bits<3> {
    let (b0, q) = take_bit[3, 0](q);
    let (b1, q) = take_bit[2, 0](q);
    let (b2, q) = take_bit[1, 0](q);
    std::structure::consume_empty(q);
    prepend_bit[2](measure_z(b0), prepend_bit[1](measure_z(b1), prepend_bit[0](measure_z(b2), empty_bits())))
}

observe fn main() -> Bits<3> {
    readout3(oracle(zeros3()))
}
"#;
    let wrapped = source
        .replace("readout3(oracle(zeros3()))", "readout3(prep())")
        .replace(
            "observe fn main()",
            "isometry fn prep() -> Q<Bits<3>> { oracle(zeros3()) }\nobserve fn main()",
        );
    for text in [source, &wrapped] {
        let root = SourceRoot::new(text);
        let err = qleisli::frontend::compile::check_project_diagnostic(&root.0).unwrap_err();
        assert_eq!(err.code, "invalid_ir", "{err:?}");
        assert!(
            err.message.contains("prepend_bit readout assembly"),
            "{err:?}"
        );
        let span = err.primary.unwrap().span;
        assert_eq!(&text[span.start..span.end], "prepend_bit");
        assert_eq!(span.start, text.rfind("prepend_bit").unwrap());
    }
    let control =
        SourceRoot::new(&source.replace("readout3(oracle(zeros3()))", "readout3(zeros3())"));
    qleisli::frontend::compile::check_project_diagnostic(&control.0).unwrap();
}
