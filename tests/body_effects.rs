//! Internal effect facts, checked public bounds and false-annotation diagnostics.
mod common;

use std::collections::BTreeMap;
use std::process::Command;

use common::SourceRoot;
use qleisli::frontend::compile::{ErrorCode, check_project, project_effects_with_kernel};
use qleisli::frontend::compile::{OperationBinding, ParsedProgram};
use qleisli::frontend::project::SourcePolicy;
use qleisli::interchange::native::Kernel;
use qleisli::ir::Effect;

const IMPORTS: &str = "use std::state::init0; ";
const UNSUPPORTED: &str = "Semantic error: \"externally unitary\" is not supported";

fn explanation(message: &str, inferred: &str, asserted: &str) {
    assert!(
        message.contains(&format!("body effect `{inferred}`")),
        "{message}"
    );
    assert!(
        message.contains(&format!("asserted `{asserted}`")),
        "{message}"
    );
    if asserted == "Unitary" {
        assert!(message.contains(UNSUPPORTED), "{message}");
        assert!(
            message.contains("cannot override the effect inferred from the body"),
            "{message}"
        );
    } else {
        assert!(!message.contains("externally unitary"), "{message}");
        assert!(message.ends_with("effect of `f`."), "{message}");
    }
    assert!(!message.contains("github.com"), "{message}");
    assert!(!message.contains("#283"), "{message}");
    assert!(!message.contains("#315"), "{message}");
}

#[test]
fn false_annotations_reject_direct_and_transitive_effects_in_both_profiles() {
    for (body, inferred, asserted) in [
        (
            "unitary fn f(q:Q<Bit>)->Bit{measure_z(q)}",
            "Observe",
            "Unitary",
        ),
        (
            "isometry fn f(q:Q<Bit>)->Bit{measure_z(q)}",
            "Observe",
            "Isometry",
        ),
        (
            "unitary fn f()->Q<Bit>{basis unit(()) as _ { 0 }}",
            "Isometry",
            "Unitary",
        ),
        (
            "fn g(q:Q<Bit>)->Bit{measure_z(q)} unitary fn f(q:Q<Bit>)->Bit{g(q)}",
            "Observe",
            "Unitary",
        ),
        (
            "unitary fn f(q:Q<Bit>)->Q<Bit>{let a=init0();let b=measure_z(a);q}",
            "Observe",
            "Unitary",
        ),
    ] {
        let source = format!("{IMPORTS}{body}");
        let finite = check_project(&SourceRoot::new(&source).0).unwrap_err();
        assert_eq!(finite.code, ErrorCode::Effect, "{finite}");
        explanation(&finite.message, inferred, asserted);
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap_err();
        assert_eq!(sized.code(), "effect", "{sized}");
        explanation(sized.message(), inferred, asserted);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn imported_public_effect_points_to_the_call_and_provider_declaration() {
    let cases = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/effect-diagnostics-v030/attempt-01");
    check_project(&cases.join("same-module")).unwrap();
    check_project(&cases.join("external-unitary")).unwrap();
    let root = cases.join("external-observe");
    let source = std::fs::read_to_string(root.join("main.qli")).unwrap();
    let provider = std::fs::read_to_string(root.join("provider.qli")).unwrap();

    let expected = "`provider::kick` is publicly `Observe`. This call requires `Unitary`.";
    let error = check_project(&root).unwrap_err();
    let call = source.find("kick(q)").unwrap();
    assert_eq!(error.code, ErrorCode::Effect);
    assert_eq!(
        (error.span.start, error.span.end),
        (call, call + "kick(q)".len())
    );
    assert_eq!(error.message, expected);

    let sized = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), source), ("provider".into(), provider)]),
    )
    .unwrap_err();
    assert_eq!(sized.code(), "effect");
    assert_eq!(sized.message(), expected);

    let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
    cli.arg("check").arg(&root);
    let text = cli.output().unwrap();
    assert!(!text.status.success());
    let stderr = String::from_utf8(text.stderr).unwrap();
    assert!(stderr.contains(expected), "{stderr}");
    assert!(
        stderr.contains("provider.qli:1:16: note: checked public effect declared here"),
        "{stderr}"
    );

    let json = cli.arg("--format=json").output().unwrap();
    assert!(!json.status.success());
    assert!(json.stderr.is_empty());
    let stdout = String::from_utf8(json.stdout).unwrap();
    assert!(stdout.contains(expected), "{stdout}");
    assert!(
        stdout.contains("\"primary\":{\"path\":\"main.qli\""),
        "{stdout}"
    );
    assert!(stdout.contains("\"related\":[{\"message\":\"checked public effect declared here\",\"location\":{\"path\":\"provider.qli\",\"start\":15,\"end\":19,\"line\":1,\"column\":16}}]"), "{stdout}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn private_broad_assertions_preserve_same_module_precision() {
    for prefix in ["", "unitary ", "isometry ", "observe "] {
        let source = format!(
            "{prefix}fn g(q:Q<Bit>)->Q<Bit>{{q}} pub unitary fn f(q:Q<Bit>)->Q<Bit>{{g(q)}}"
        );
        check_project(&SourceRoot::new(&source).0).unwrap();
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap();
        let fact = sized.function_effect("main::g").unwrap();
        assert_eq!(fact.inferred(), Effect::Unitary);
        assert_eq!(fact.public_effect(), None);
        assert!(fact.uses_quantum());
        assert_eq!(
            fact.asserted(),
            match prefix {
                "unitary " => Some(Effect::Unitary),
                "isometry " => Some(Effect::Isometry),
                "observe " => Some(Effect::Observe),
                _ => None,
            }
        );
        assert_eq!(
            sized.function_effect("main::f").unwrap().inferred(),
            Effect::Unitary
        );
        assert_eq!(
            sized.function_effect("main::f").unwrap().public_effect(),
            Some(Effect::Unitary)
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn cli_text_and_json_explain_the_semantic_limit_without_tracker_links() {
    let root = SourceRoot::new(&format!(
        "{IMPORTS}unitary fn f(q:Q<Bit>)->Bit{{measure_z(q)}}"
    ));
    for json in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command.arg("check").arg(&root.0);
        if json {
            command.arg("--format=json");
        }
        let output = command.output().unwrap();
        assert!(!output.status.success());
        if json {
            assert!(output.stderr.is_empty(), "{output:?}");
            let result = String::from_utf8(output.stdout).unwrap();
            assert!(result.contains("\"code\":\"effect\""), "{result}");
            assert!(result.contains("\\\"externally unitary\\\""), "{result}");
            explanation(&result.replace("\\\"", "\""), "Observe", "Unitary");
        } else {
            explanation(
                &String::from_utf8(output.stderr).unwrap(),
                "Observe",
                "Unitary",
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn immutable_metadata_and_documentation_use_the_checked_source_bytes() {
    let original = "/// A broader assertion is separate from the inferred fact.\nobserve fn f(q:Q<Bit>)->Q<Bit>{q}";
    let root = SourceRoot::new(original);
    let finite = project_effects_with_kernel(
        &root.0,
        SourcePolicy::Legacy,
        &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
    )
    .unwrap();
    let sized = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), original.into())]),
    )
    .unwrap();
    // Mutating the input file cannot rebind either immutable checked report.
    root.write("main.qli", "unitary fn f(q:Q<Bit>)->Bit{missing(q)}");
    for text in [
        finite.documentation("main").unwrap().unwrap(),
        sized.documentation("main").unwrap().unwrap(),
    ] {
        assert!(text.contains("Inferred quantum effect: `Unitary`"));
        assert!(text.contains("Checked upper-bound assertion: `Observe`"));
        assert!(text.contains("A broader assertion"));
        assert!(!text.contains("missing(q)"));
        assert!(text.contains("does not establish exact Meaning"));
    }
    assert_eq!(
        finite.function_effect("main::f"),
        sized.function_effect("main::f")
    );
    assert!(finite.documentation("absent").is_none());
    assert!(sized.documentation("absent").is_none());
    let source_only = qleisli::frontend::documentation::render_markdown(original).unwrap();
    assert!(source_only.contains("Source documentation only"));
    assert!(!source_only.contains("Inferred quantum effect"));
    assert!(
        project_effects_with_kernel(
            &root.0,
            SourcePolicy::Legacy,
            &Kernel::selected(qleisli::edition::Edition::E2026).unwrap()
        )
        .is_err()
    );
}

#[test]
fn all_checked_arms_zero_folds_and_decreasing_recursion_contribute_effects() {
    for case in [
        "zero-fold-observation",
        "dead-static-observation",
        "recursive-observation",
    ] {
        let original = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/{case}/main.qli"
        ));
        let source = std::fs::read_to_string(common::current_namespace_fixture(&original)).unwrap();
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.clone())]),
        )
        .unwrap();
        assert_eq!(
            sized.function_effect("main::f").unwrap().inferred(),
            Effect::Observe
        );
        let asserted = source.replace("pub observe fn f", "pub unitary fn f");
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), asserted)]),
        )
        .unwrap_err();
        assert_eq!(error.code(), "effect");
        explanation(error.message(), "Observe", "Unitary");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn typed_finite_lifts_preserve_width_and_scalar_phase_classification() {
    for (source, effect) in [
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/finite-lift-permutation/main.qli",
            ),
            Effect::Unitary,
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/finite-lift-expansion/main.qli",
            ),
            Effect::Isometry,
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/scalar-unit/main.qli",
            ),
            Effect::Unitary,
        ),
    ] {
        let root = SourceRoot::new(&source);
        let finite = project_effects_with_kernel(
            &root.0,
            SourcePolicy::Legacy,
            &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
        )
        .unwrap();
        assert_eq!(
            finite.function_effect("main::f").unwrap().inferred(),
            effect
        );
        assert_eq!(
            finite.function_effect("main::f").unwrap().asserted(),
            Some(effect)
        );
        assert_eq!(
            finite.function_effect("main::f").unwrap().public_effect(),
            Some(effect)
        );
    }
}

#[test]
fn names_and_module_paths_do_not_grant_body_effects_or_access() {
    let source = common::current_source_text(
        "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/primitive-like-local-name/main.qli",
    );
    for module in ["main", "library::ordinary", "user::nested"] {
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([(module.into(), source.clone())]),
        )
        .unwrap();
        assert_eq!(
            sized
                .function_effect(&format!("{module}::f"))
                .unwrap()
                .inferred(),
            Effect::Unitary
        );
    }
    // The reserved std namespace cannot be injected as a sized source module.
    let error = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("std::ordinary".into(), source)]),
    )
    .unwrap_err();
    assert_eq!(error.code(), "module");
    for (source, code) in [
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/generic-missing-access/main.qli",
            ),
            "access",
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/duplicate-owner/main.qli",
            ),
            "ownership",
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-v030/attempt-01/mutual-cycle/main.qli",
            ),
            "cycle",
        ),
    ] {
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap_err();
        assert_eq!(error.code(), code, "{error}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn derived_stdlib_exports_explicit_checked_public_effects() {
    let root = SourceRoot::new("fn main()->Unit{()}");
    let report = project_effects_with_kernel(
        &root.0,
        SourcePolicy::Legacy,
        &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
    )
    .unwrap();
    for (module, functions, effect) in [
        (
            "transform",
            &["hadamard2", "qft", "qft2", "qft3"][..],
            Effect::Unitary,
        ),
        ("reflection", &["reflect_uniform2"][..], Effect::Unitary),
        (
            "measurement",
            &["measure_x", "measure_z2", "parity_zz"][..],
            Effect::Observe,
        ),
    ] {
        for function in functions {
            let fact = report
                .function_effect(&format!("std::{module}::{function}"))
                .unwrap();
            assert_eq!(fact.inferred(), effect, "{module}::{function}");
            assert_eq!(fact.asserted(), Some(effect), "{module}::{function}");
            assert_eq!(fact.public_effect(), Some(effect), "{module}::{function}");
            assert!(fact.uses_quantum(), "{module}::{function}");
        }
        let documentation = report
            .documentation(&format!("std::{module}"))
            .unwrap()
            .unwrap();
        assert!(documentation.contains("Public quantum effect:"));
    }
    // Total classical functions now have ordinary runtime calls. Their pure
    // body participates in effect inference without an annotation/access grant.
    let classical = report.function_effect("std::reflection::nonzero2").unwrap();
    assert_eq!(classical.inferred(), Effect::Unitary);
    assert_eq!(classical.asserted(), None);
    assert_eq!(classical.public_effect(), None);
    assert!(!classical.uses_quantum());

    root.write(
        "arithmetic.qli",
        include_str!("../examples/order_finding/arithmetic.qli"),
    );
    let report = project_effects_with_kernel(
        &root.0,
        SourcePolicy::Legacy,
        &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
    )
    .unwrap();
    for name in ["increment2", "add2", "mul2_mod15"] {
        let fact = report
            .function_effect(&format!("arithmetic::{name}"))
            .unwrap();
        assert_eq!(fact.inferred(), Effect::Unitary, "arithmetic::{name}");
        assert_eq!(fact.asserted(), Some(Effect::Unitary), "arithmetic::{name}");
        assert_eq!(
            fact.public_effect(),
            Some(Effect::Unitary),
            "arithmetic::{name}"
        );
        assert!(
            report
                .function_effect(&format!("std::arithmetic::{name}"))
                .is_none()
        );
    }
    let documentation = report.documentation("arithmetic").unwrap().unwrap();
    assert!(documentation.contains("Public quantum effect:"));
    assert!(!documentation.contains("Checked upper-bound assertion:"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn same_module_operation_providers_preserve_precision_and_cannot_hide_measurement() {
    let apply = "fn apply[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)} pub unitary fn f(q:Q<Bit>)->Q<Bit>{apply[g](q)}";
    for (provider, accepted) in [
        (
            "use std::gate::x; observe fn g(q:Q<Bit>)->Q<Bit>{x(q)}",
            true,
        ),
        (
            "use std::state::init0;  fn g(q:Q<Bit>)->Q<Bit>{let a=init0();let b=measure_z(a);q}",
            false,
        ),
    ] {
        let source = format!("{provider}{apply}");
        let finite = check_project(&SourceRoot::new(&source).0);
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        );
        if accepted {
            finite.unwrap();
            assert_eq!(
                sized
                    .unwrap()
                    .function_effect("main::f")
                    .unwrap()
                    .inferred(),
                Effect::Unitary
            );
        } else {
            assert!(finite.is_err());
            assert_eq!(sized.unwrap_err().code(), "effect");
        }
    }
}

#[test]
fn host_selected_providers_distinguish_unsupported_effects_from_shape_errors() {
    for (source, expected) in [
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-host-review-v030/attempt-02/host-hidden-observer/main.qli",
            ),
            "effect",
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-host-review-v030/attempt-02/host-wide-pure/main.qli",
            ),
            "effect",
        ),
        (
            common::current_source_text(
                "tests/fixtures/authoring_sessions/body-effects-host-review-v030/attempt-02/host-wrong-shape/main.qli",
            ),
            "type",
        ),
    ] {
        let program = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap();
        let error = program
            .instantiate(
                "main::entry",
                BTreeMap::new(),
                BTreeMap::from([(
                    "U".into(),
                    OperationBinding::new("main::provider", BTreeMap::new()),
                )]),
            )
            .unwrap_err();
        assert_eq!(error.code(), expected, "{error}");
        if expected == "effect" {
            assert!(error.message().contains("Observe"));
            assert!(error.message().contains(UNSUPPORTED));
            assert!(!error.message().contains("github.com"));
        } else {
            assert!(!error.message().contains(UNSUPPORTED));
        }
    }
}

#[test]
fn host_selected_cli_uses_the_same_semantic_explanation_in_text_and_json() {
    let source = common::current_source_text(
        "tests/fixtures/authoring_sessions/body-effects-host-review-v030/attempt-02/host-hidden-observer/main.qli",
    );
    let root = SourceRoot::new(&source);
    for json in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command
            .args([
                "check",
                "--entry=main::entry",
                "--operation=U=main::provider",
            ])
            .arg(format!(
                "--module=main={}",
                root.0.join("main.qli").display()
            ));
        if json {
            command.arg("--format=json");
        }
        let output = command.output().unwrap();
        assert!(!output.status.success());
        let message = if json {
            assert!(output.stderr.is_empty());
            let text = String::from_utf8(output.stdout).unwrap();
            assert!(text.contains("\"code\":\"effect\""), "{text}");
            text.replace("\\\"", "\"")
        } else {
            String::from_utf8(output.stderr).unwrap()
        };
        assert!(message.contains("Observe"), "{message}");
        assert!(message.contains(UNSUPPORTED), "{message}");
        assert!(!message.contains("github.com"), "{message}");
        assert!(!message.contains("#283"), "{message}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn principal_classes_do_not_depend_on_declaration_order_or_call_expansion() {
    let declarations = [
        "fn a(q:Q<Bit>)->Q<Bit>{q}",
        "fn b()->Q<Bit>{init0()}",
        "fn c()->Bit{measure_z(a(b()))}",
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let source = format!(
            "{IMPORTS}{}",
            order.map(|index| declarations[index]).join(" ")
        );
        let root = SourceRoot::new(&source);
        let finite = project_effects_with_kernel(
            &root.0,
            SourcePolicy::Legacy,
            &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
        )
        .unwrap();
        let sized = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap();
        for (name, effect) in [
            ("a", Effect::Unitary),
            ("b", Effect::Isometry),
            ("c", Effect::Observe),
        ] {
            let path = format!("main::{name}");
            assert_eq!(finite.function_effect(&path).unwrap().inferred(), effect);
            assert_eq!(finite.function_effect(&path), sized.function_effect(&path));
        }
    }
}

#[test]
fn private_wrapper_suggestions_do_not_require_an_effect_annotation() {
    let parse = qleisli::frontend::parser::parse_module("pub nonsense").unwrap_err();
    assert!(parse.message.contains("expected `fn`"), "{parse}");
    let source = common::current_source_text(
        "tests/fixtures/authoring_sessions/body-effects-host-review-v030/attempt-02/finite-sealed-provider/main.qli",
    );
    // X is ordinary checked source now; it is no longer a sealed-provider refusal.
    let ordinary = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), source.clone())]),
    )
    .unwrap();
    assert_eq!(
        ordinary.function_effect("main::f").unwrap().inferred(),
        Effect::Unitary
    );

    // Bare H still has the actual finite static-provider boundary and wrapper hint.
    let primitive = source
        .replace("use std::gate::x;\n", "")
        .replace("apply[x]", "apply[h]");
    let error = check_project(&SourceRoot::new(&primitive).0).unwrap_err();
    assert_eq!(error.code, ErrorCode::TypeMismatch);
    assert!(error.message.contains("inferred Unitary body effect"));
    assert!(error.message.contains("`fn wrapped_gate"));
    assert!(!error.message.contains("declared unitary"));

    // The suggested private wrapper needs no effect annotation; common inference
    // checks its real H body and keeps the explicit public caller effect separate.
    let wrapped = format!(
        "fn wrapped_gate(q:Q<Bit>)->Q<Bit>{{h(q)}}\n{}",
        primitive.replace("apply[h]", "apply[wrapped_gate]")
    );
    let wrapped = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), wrapped)]),
    )
    .unwrap();
    let effect = wrapped.function_effect("main::wrapped_gate").unwrap();
    assert_eq!(effect.inferred(), Effect::Unitary);
    assert_eq!(effect.asserted(), None);
    assert_eq!(effect.public_effect(), None);
    assert_eq!(
        wrapped.function_effect("main::f").unwrap().public_effect(),
        Some(Effect::Unitary)
    );
}
