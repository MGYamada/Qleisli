//! Whole-owner exclusive calls through both public source paths.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;

use common::SourceRoot;
use qleisli::frontend::compile::{ErrorCode, ParsedProgram, check_project, compile_project};
use qleisli::interchange::native::Kernel;
use qleisli::sim::{SimulationLimits, run_closed};
use std::collections::BTreeMap;

const IMPORTS: &str = "use std::state::init0;\x20
    use std::gate::x; use std::gate::cnot; ";

// Numerical runtime oracles only. Ordinary H Z H introduces f64 rounding;
// native finite Meaning checks and exact source obligations remain unchanged.
fn assert_runtime_distribution(
    actual: &BTreeMap<Vec<bool>, f64>,
    expected: &BTreeMap<Vec<bool>, f64>,
) {
    let width = expected
        .first_key_value()
        .expect("nonempty expected distribution")
        .0
        .len();
    for (bits, &probability) in actual {
        assert_eq!(bits.len(), width, "{actual:?}");
        assert!(probability.is_finite() && probability >= 0.0, "{actual:?}");
        let required = expected.get(bits).copied().unwrap_or(0.0);
        assert!(
            (probability - required).abs() < 1e-12,
            "{bits:?}: {actual:?}"
        );
    }
    for (bits, &required) in expected {
        let probability = actual.get(bits).expect("expected outcome missing");
        assert!(
            (probability - required).abs() < 1e-12,
            "{bits:?}: {actual:?}"
        );
    }
    assert!(
        (actual.values().sum::<f64>() - 1.0).abs() < 1e-12,
        "{actual:?}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn repeated_register_calls_and_six_syndrome_helpers_fit_the_project_budget() {
    let studies =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/authoring_sessions");
    let run = |project: &std::path::Path, expected| {
        let program = compile_project(project).unwrap_or_else(|error| panic!("{error}"));
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_runtime_distribution(&actual, &expected);
    };
    let registers = studies.join("register-loans-v033/attempt-01");
    for case in ["owned-75", "one-75", "two-60-0", "two-60-60"] {
        run(
            &registers.join(case),
            BTreeMap::from([(vec![false], 0.5), (vec![true], 0.5)]),
        );
    }
    let original = studies.join("syndrome-draft-v033/attempt-01");
    let revised = studies.join("syndrome-round-v033/attempt-01");
    let coins = studies.join("syndrome-coins-v033/attempt-01");
    let error = compile_project(&original.join("correct")).unwrap_err();
    assert_eq!(error.code, ErrorCode::Ownership, "{error}");
    for project in [
        original.join("six"),
        revised.join("whole"),
        revised.join("bystander"),
        coins.join("one"),
        coins.join("plus"),
    ] {
        run(&project, BTreeMap::from([(vec![true], 1.0)]));
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn source_limit_distinguishes_entry_work_from_an_unreferenced_module() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/expansion-roots-v033/attempt-01");
    check_project(&root.join("one-7")).unwrap();
    let unused = check_project(&root.join("two-7")).unwrap_err();
    assert_eq!(unused.code, ErrorCode::Limit, "{unused}");
    assert!(unused.path.ends_with("spare.qli"), "{unused}");
    for detail in [
        "project-wide work limit of 1000000",
        "requested during checks outside the entry's source dependencies",
        "while checking main::main",
        "while checking live::run",
        "while checking spare::run (module outside main::main's function dependencies)",
        "bundled declaration bodies used",
        "separate qrate",
    ] {
        assert!(unused.message.contains(detail), "{unused}");
    }
    let entry = check_project(&root.join("one-8")).unwrap_err();
    assert_eq!(entry.code, ErrorCode::Limit, "{entry}");
    assert!(entry.path.ends_with("main.qli"), "{entry}");
    assert!(
        entry
            .message
            .contains("while checking main::main; expanding live::"),
        "{entry}"
    );
    assert!(!entry.message.contains("module outside"), "{entry}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
#[doc = include_str!("fixtures/authoring_sessions/unreferenced-body-charges-v034/README.md")]
fn source_limit_counts_small_unreferenced_bodies_when_a_bundled_check_refuses() {
    // Each unused body is smaller than the three
    // largest local checks, but the sum of their costs remains visible.
    let five_calls = "    let (a, b) = cnot(a, b);\n".repeat(4) + "    cnot(a, b)\n";
    let main_calls = "    let (a, b) = cnot(a, b);\n".repeat(680);
    let root = SourceRoot::new(&format!(
        "use std::gate::cnot;\n\
         \nunitary fn helper_a(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {{\n{five_calls}}}\n\
         \nunitary fn helper_b(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {{\n{five_calls}}}\n\
         \nfn main() -> (Bit, Bit) {{\n    let (a, b) = cnot(h(init0()), init0());\n\
         {main_calls}    let (a, b) = helper_a(a, b);\n    let (a, b) = helper_b(a, b);\n\
         \x20   (measure_z(a), measure_z(b))\n}}\n"
    ));
    let mut extra = "use std::gate::cnot;\n".to_owned();
    for i in 0..23 {
        use std::fmt::Write;
        writeln!(
            extra,
            "\npub unitary fn unused_{i}(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {{\n    cnot(a, b)\n}}"
        )
        .unwrap();
    }
    root.write("extra.qli", &extra);

    let failure = check_project(&root.0).unwrap_err();
    assert_eq!(failure.code, ErrorCode::Limit, "{failure}");
    assert!(failure.path.ends_with("main.qli"), "{failure}");
    let message = &failure.message;
    let before =
        include_str!("fixtures/authoring_sessions/unreferenced-body-charges-v034/before.json");
    assert!(before.contains("requested at std::transform:"));
    assert!(
        message.contains("requested during checks outside the entry's source dependencies"),
        "{failure}"
    );
    for hidden in [
        "while checking std::transform",
        "requested at std::transform",
        "extra::unused_",
    ] {
        assert!(!message.contains(hidden), "{failure}");
    }

    let units_before = |prefix: &str, suffix: &str| {
        message
            .split_once(prefix)
            .unwrap_or_else(|| panic!("{failure}"))
            .1
            .split_once(suffix)
            .unwrap_or_else(|| panic!("{failure}"))
            .0
            .parse::<usize>()
            .unwrap_or_else(|_| panic!("{failure}"))
    };
    let used = units_before("project-wide work limit of 1000000; ", " units used");
    let local = units_before("local declaration bodies used ", " units");
    let bundled = units_before("bundled declaration bodies used ", " units");
    let other = units_before("work outside declaration bodies used ", " units");
    let unused_local = units_before("source dependencies used ", " local and");
    let unused_bundled = units_before(" local and ", " bundled units");
    assert_eq!(used, local + bundled + other, "{failure}");
    assert!(0 < unused_local && unused_local < local, "{failure}");
    assert!(0 < unused_bundled && unused_bundled < bundled, "{failure}");
    assert!(
        message.contains(&format!(
            "largest local module charges: extra ({unused_local})"
        )),
        "{failure}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn shadow_after_consuming_an_updated_parameter_preserves_the_returned_owner() {
    let run = |source: &str| {
        let root = SourceRoot::new(source);
        let program = compile_project(&root.0).unwrap_or_else(|e| panic!("{source}: {e}"));
        run_closed(&program, SimulationLimits::default()).unwrap()
    };
    let simple = include_str!(
        "fixtures/authoring_sessions/frontend-reports-v033/attempt-01/shadow/main.qli"
    );
    let register = include_str!(
        "fixtures/authoring_sessions/frontend-reports-v033/attempt-01/register/main.qli"
    );
    assert_runtime_distribution(&run(simple), &BTreeMap::from([(vec![false], 1.0)]));
    let fold = simple.replace(
        "let a = x(a);",
        "let a = qfor static i in 0..2 carry r = a { x(excl r); yield r; };",
    );
    assert_runtime_distribution(&run(&fold), &BTreeMap::from([(vec![true], 1.0)]));
    let generic = simple
        .replace("fn g(", "fn g[const n: Nat](")
        .replace("g(init0())", "g[1](init0())");
    assert_runtime_distribution(&run(&generic), &BTreeMap::from([(vec![false], 1.0)]));
    assert_runtime_distribution(
        &run(register),
        &BTreeMap::from([
            (vec![false, false], 0.25),
            (vec![false, true], 0.25),
            (vec![true, false], 0.25),
            (vec![true, true], 0.25),
        ]),
    );
    // Check correlation as well as the uniform marginal.
    let correlated = register
        .replace("main() -> (Bit, Bit)", "main() -> (Bit, Bit, Bit, Bit)")
        .replace(
            "(measure_z(a), measure_z(b))",
            "let (s0, s1) = s; (s0, s1, measure_z(a), measure_z(b))",
        );
    assert_runtime_distribution(
        &run(&correlated),
        &BTreeMap::from([
            (vec![false, false, false, false], 0.25),
            (vec![false, true, false, true], 0.25),
            (vec![true, false, true, false], 0.25),
            (vec![true, true, true, true], 0.25),
        ]),
    );
}

#[test]
fn access_updates_do_not_authorize_shadowing_live_owners_or_reusing_moved_ones() {
    for body in [
        "x(excl a); let a = init0(); a",
        "x(excl a); let b = x(a); x(excl a); b",
        "x(excl a); let a = x(a); let a = init0(); a",
        "x(excl a); let a = x(a); init0()",
    ] {
        let source = format!("fn bad(a: Q<Bit>) -> Q<Bit> {{ {body} }}");
        let result = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        );
        let error = result.unwrap_err();
        assert_eq!(error.code(), "ownership", "{body}: {error}");
    }
}

fn assert_runtime_amplitudes(actual: &[[f64; 2]], expected: &[[f64; 2]]) {
    assert_eq!(actual.len(), expected.len());
    for (observed, required) in actual.iter().zip(expected) {
        for (observed, required) in observed.iter().zip(required) {
            assert!(
                observed.is_finite() && (observed - required).abs() < 1e-12,
                "{actual:?} != {expected:?}"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn dormant_closed_calls_do_not_hide_a_nonsector_action_on_ctrl() {
    for call in ["flip(ctrl q)", "hold[flip](ctrl q)"] {
        let source = format!(
            "use std::gate::x;
            unitary fn flip(q:Q<Bit>)->Q<Bit>{{x(q)}}
            unitary fn hold[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>
            requires Applicable(U){{U(q)}}
            unitary fn unused[const V:Op<Bit>](q:Q<Bit>)->Q<Bit>
            requires Applicable(V){{{call};V(q)}}"
        );
        let failure = check_project(&SourceRoot::new(&source).0).unwrap_err();
        assert_eq!(failure.code, ErrorCode::Contract, "{call}: {failure}");
        assert!(failure.message.contains("sector preservation"), "{failure}");
        assert!(
            source[failure.span.start..failure.span.end].starts_with(call),
            "{failure}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn dormant_zero_width_ctrl_keeps_exact_owner_forests_and_fresh_requests() {
    let base = "
        unitary fn scalar(q:Q<Unit>)->Q<Unit>{global_phase_eighth(q)}
        unitary fn hold[const U:Op<Unit>](q:Q<Unit>)->Q<Unit>
        requires Applicable(U){U(q)}
        unitary fn pair(a:Q<Unit>,b:Q<(Unit,Unit)>)->(Q<Unit>,Q<(Unit,Unit)>){
            let a=scalar(a);(a,b)
        }";
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let check = |source: &str| {
        qleisli::frontend::compile::check_project_report_with_kernel(
            &SourceRoot::new(source).0,
            qleisli::frontend::project::SourcePolicy::default(),
            &kernel,
        )
        .unwrap()
    };
    let before = check(base).native_decisions().requests_checked();
    for body in [
        "unitary fn unused[const U:Op<Unit>](q:Q<Unit>)->Q<Unit>
         requires Applicable(U){scalar(ctrl q);U(q)}",
        "unitary fn unused[const U:Op<Unit>](q:Q<Unit>)->Q<Unit>
         requires Applicable(U){hold[scalar](ctrl q);U(q)}",
        "unitary fn unused[const U:Op<Unit>](a:Q<Unit>,b:Q<(Unit,Unit)>)->(Q<Unit>,Q<(Unit,Unit)>)
         requires Applicable(U){pair(ctrl a,excl b);(U(a),b)}",
    ] {
        let report = check(&format!("{base}{body}"));
        assert!(report.native_decisions().requests_checked() > before);
        assert_eq!(report.entry_request_checked(), None);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn dormant_ctrl_uses_physical_axis_order_after_a_zero_width_owner() {
    let base = "use std::gate::x;
        unitary fn pair(a:Q<Unit>,b:Q<Bit>)->(Q<Unit>,Q<Bit>){(a,x(b))}";
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let check = |source: &str| {
        qleisli::frontend::compile::check_project_report_with_kernel(
            &SourceRoot::new(source).0,
            qleisli::frontend::project::SourcePolicy::default(),
            &kernel,
        )
    };
    let before = check(base).unwrap().native_decisions().requests_checked();
    let source = |call: &str| {
        format!(
            "{base}unitary fn unused[const U:Op<Unit>](a:Q<Unit>,b:Q<Bit>)->(Q<Unit>,Q<Bit>)
             requires Applicable(U){{{call};(U(a),b)}}"
        )
    };
    let allowed = check(&source("pair(ctrl a,excl b)")).unwrap();
    assert!(allowed.native_decisions().requests_checked() > before);
    assert_eq!(allowed.entry_request_checked(), None);

    // The second logical owner occupies physical axis zero. X on that Ctrl
    // bit must fail even though the preceding owner contributes no axes.
    let call = "pair(excl a,ctrl b)";
    let bad = source(call);
    let failure = check(&bad).unwrap_err();
    assert_eq!(failure.code, "contract", "{failure:?}");
    assert!(
        failure.message.contains("sector preservation"),
        "{failure:?}"
    );
    let span = failure.primary.unwrap().span;
    assert_eq!(&bad[span.start..span.end], call);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn dormant_sector_checks_the_actual_zero_power_and_diagonal_body() {
    for operation in ["diagonal", "power(flip,0)"] {
        let source = format!(
            "use std::gate::x; use std::gate::z;
            unitary fn flip(q:Q<Bit>)->Q<Bit>{{x(q)}}
            unitary fn diagonal(q:Q<Bit>)->Q<Bit>{{z(q)}}
            unitary fn hold[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>
            requires Applicable(U){{U(q)}}
            unitary fn unused[const V:Op<Bit>](q:Q<Bit>)->Q<Bit>
            requires Applicable(V){{hold[{operation}](ctrl q);V(q)}}"
        );
        check_project(&SourceRoot::new(&source).0).unwrap();
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn dormant_unbound_ctrl_actual_stays_conditional_until_its_real_binding() {
    let base = "use std::gate::x;
        unitary fn flip(q:Q<Bit>)->Q<Bit>{x(q)}
        unitary fn hold[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>
        requires Applicable(U){U(q)}
        unitary fn conditional[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>
        requires Applicable(U){hold[U](ctrl q);q}";
    check_project(&SourceRoot::new(base).0).unwrap();
    let concrete = format!("{base}unitary fn actual(q:Q<Bit>)->Q<Bit>{{conditional[flip](q)}}");
    let failure = check_project(&SourceRoot::new(&concrete).0).unwrap_err();
    assert_eq!(failure.code, ErrorCode::Contract);
    assert!(failure.message.contains("sector preservation"));
}

fn selected(source: &str) -> ParsedProgram {
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap()
}

#[test]
fn selected_nonexecuted_control_obligations_refuse_before_transport() {
    for program in [
        "unitary fn unused(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}",
        "pub unitary fn main(q:Q<Bit>)->Q<Bit>{if static 0==0 {q}else{h(ctrl q);q}}",
        "pub unitary fn main(q:Q<Bit>)->Q<Bit>{qfor static i in 0..0 carry r=q {h(ctrl r);yield r;}}",
        "unitary fn oracle(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{power(oracle,0)(q)}",
        "unitary fn unused(q:Q<Bit>)->Q<Bit>{if 1 {h(ctrl q);q}else{q}}pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}",
    ] {
        let source = program.to_owned();
        let concrete = selected(&source)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        for error in [
            concrete
                .lower_raw()
                .map(|_| ())
                .expect_err("original ctrl obligation"),
            concrete
                .lower()
                .map(|_| ())
                .expect_err("original ctrl obligation"),
        ] {
            assert_eq!(error.code(), "unsupported", "{source}");
            assert_eq!(error.module(), Some("main"));
            let span = error.span();
            assert!(source[span.start..span.end].starts_with("h(ctrl "));
        }
    }
}

fn checked_raw(source: &str, entry: &str) -> qleisli::interchange::native::AcceptedProgram {
    let source = selected(source)
        .instantiate(entry, BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let proposal = source
        .lower_raw_with_kernel(
            &kernel,
            &mut qleisli::contract::exact::Budget::new(qleisli::contract::DEFAULT_EXACT_WORK),
        )
        .unwrap();
    let accepted = kernel.accept(proposal.proposal()).unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
    accepted
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn access_unit_arguments_and_tuple_fields_finish_left_to_right() {
    use qleisli::ir::{RawOp, SingleGate};
    let mut baselines: [Option<qleisli::ir::RawProgram>; 2] = [None, None];
    // H; Z; H is X, whereas moving Z before the first H gives Z. The
    // deterministic outcome distinguishes operation order without sampling.
    for expression in [
        "done(h(excl q), z(excl q));",
        "(h(excl q), z(excl q));",
        "h(excl q); z(excl q);",
        "pair(excl q);",
        "let q=pair(q);",
    ] {
        let text = format!(
            "{IMPORTS} use std::gate::z;
             fn done(a:Unit,b:Unit)->Unit{{()}}
             unitary fn pair(q:Q<Bit>)->Q<Bit>{{h(excl q);z(excl q);q}}
             pub observe fn main()->Bit{{let q=init0();{expression}h(excl q);measure_z(q)}}"
        );
        let finite = compile_project(&SourceRoot::new(&text).0).unwrap();
        let concrete = checked_raw(&text, "main::main");
        for (index, accepted) in [&finite, &concrete].into_iter().enumerate() {
            if let Some(baseline) = &baselines[index] {
                assert_eq!(accepted.raw(), baseline, "equivalent surface form: {text}");
            } else {
                baselines[index] = Some(accepted.raw().clone());
            }
            // Ordinary Z is an exact monomial in the finite compiler and
            // four T actions in direct source lowering. Keep the whole phase
            // action in its original position rather than filtering it out.
            let mut gates = Vec::new();
            for op in &accepted.raw().operations {
                match op {
                    RawOp::Gate { gate, .. } => gates.push(*gate),
                    RawOp::ApplyUnitary { steps, .. } => {
                        assert_eq!(steps.len(), 1, "{text}");
                        assert!(steps[0].controls.is_empty(), "{text}");
                        assert!(
                            matches!(
                                &steps[0].action,
                                qleisli::ir::CircuitAction::Monomial { indices, permutation, phases }
                                    if indices == &[0] && permutation == &[0, 1] && phases == &[0, 4]
                            ),
                            "original exact Z action: {text}"
                        );
                        gates.push(SingleGate::Z);
                    }
                    _ => {}
                }
            }
            assert!(
                gates == [SingleGate::H, SingleGate::Z, SingleGate::H]
                    || gates
                        == [
                            SingleGate::H,
                            SingleGate::T,
                            SingleGate::T,
                            SingleGate::T,
                            SingleGate::T,
                            SingleGate::H
                        ],
                "complete ordered H Z H action: {text}: {gates:?}"
            );
            let distribution = run_closed(accepted, SimulationLimits::default()).unwrap();
            assert_runtime_distribution(&distribution, &BTreeMap::from([(vec![true], 1.0)]));
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn quantum_temporaries_and_block_locals_cannot_end_by_implicit_destruction() {
    for (body, rejected, occurrence) in [
        ("init0(); 0", "init0()", 0),
        ("h(init0()); 0", "h(init0())", 0),
        ("let _=init0(); 0", "_", 0),
        ("let q=init0(); 0", "q", 0),
        ("let q=init0(); let q=init0(); measure_z(q)", "q", 1),
    ] {
        let text = format!("// 量子の一時値\r\n{IMPORTS}pub observe fn main()->Bit{{{body}}}");
        let body_start = text.len() - body.len() - 1;
        let start = body_start + body.match_indices(rejected).nth(occurrence).unwrap().0;
        let expected_span = (start, start + rejected.len());
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.clone())]),
        )
        .unwrap_err();
        assert_eq!(error.code(), "ownership", "{text}: {error}");
        assert!(
            error
                .to_string()
                .contains("implicit quantum destruction is forbidden")
        );
        assert_eq!(error.module(), Some("main"));
        assert_eq!(
            (error.span().start, error.span().end),
            expected_span,
            "{text}: {error}"
        );
        let finite = check_project(&SourceRoot::new(&text).0).unwrap_err();
        assert_eq!(finite.code, ErrorCode::Ownership, "{text}: {finite}");
        assert_eq!(
            (finite.span.start, finite.span.end),
            expected_span,
            "{text}: {finite}"
        );
    }
    // An unnamed live owner may flow directly to an explicit consumer;
    // ordinary Bit and Unit temporaries require no quantum destruction.
    let text = format!("{IMPORTS}pub observe fn main()->Bit{{0;();measure_z(h(init0()))}}");
    for accepted in [
        compile_project(&SourceRoot::new(&text).0).unwrap(),
        checked_raw(&text, "main::main"),
    ] {
        let distribution = run_closed(&accepted, SimulationLimits::default()).unwrap();
        assert!((distribution[&vec![false]] - 0.5).abs() < 1e-12);
        assert!((distribution[&vec![true]] - 0.5).abs() < 1e-12);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_control_checks_unused_closed_bodies_without_changing_the_entry() {
    use qleisli::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let ordinary = "pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}";
    let baseline = selected(ordinary)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw()
        .unwrap();
    for unused in [
        "unitary fn unused(q:Q<Bit>)->Q<Bit>{z(ctrl q);q}",
        "unitary fn oracle[const N:Nat](q:Q<Bit>)->Q<Bit>{z(ctrl q);q}
         unitary fn unused(q:Q<Bit>)->Q<Bit>{oracle[1](q)}",
        "unitary fn oracle[const N:Nat](q:Q<Bit>)->Q<Bit>{z(ctrl q);q}
         unitary fn unused(q:Q<Bit>)->Q<Bit>{oracle[1](q)}
         unitary fn other(q:Q<Bit>)->Q<Bit>{oracle[2](q)}",
        "unitary fn oracle[const N:Nat](q:Q<Bit>)->Q<Bit>{
             qfor static i in 0..N carry r=q{z(ctrl r);yield r;}
         }
         unitary fn unused(q:Q<Bit>)->Q<Bit>{oracle[0](q)}
         unitary fn other(q:Q<Bit>)->Q<Bit>{oracle[1](q)}",
    ] {
        let text = format!("use std::gate::z;{unused}{ordinary}");
        let parsed = selected(&text);
        assert!(
            parsed
                .instantiate("main::unused", BTreeMap::new(), BTreeMap::new())
                .is_err()
        );
        let source = parsed
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let before = source.definitions().len();
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let proposal = source.lower_raw_with_kernel(&kernel, &mut budget).unwrap();
        assert_eq!(
            source.definitions().len(),
            before,
            "immutable original graph"
        );
        assert!(proposal.source().definitions().len() > before);
        assert_eq!(
            proposal.source().definitions()[proposal.source().root()].path(),
            "main::main"
        );
        assert_eq!(
            proposal.proposal().artifact(),
            baseline.proposal().artifact(),
            "unchanged execution root: {text}"
        );
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
        let spent = DEFAULT_EXACT_WORK - budget.remaining();
        assert_eq!(
            source
                .lower_raw_with_kernel(&kernel, &mut Budget::new(spent - 1))
                .unwrap_err()
                .code(),
            "limit"
        );
        assert_eq!(
            source
                .lower_raw_with_kernel(
                    &Kernel::new(env!("CARGO_MANIFEST_DIR"), qleisli::edition::Edition::E2026),
                    &mut Budget::new(DEFAULT_EXACT_WORK)
                )
                .unwrap_err()
                .code(),
            "io"
        );
        assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_control_audit_keeps_original_generic_branch_and_meaning_obligations() {
    use qleisli::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    for (body, code) in [
        (
            "unitary fn unused[const N:Nat](q:Q<Bit>)->Q<Bit>{z(ctrl q);q}",
            "unsupported",
        ),
        (
            "unitary fn unused(q:Q<Bit>)->Q<Bit>{z(ctrl q);q}
          unitary fn bad(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}",
            "contract",
        ),
        (
            "unitary fn oracle[const N:Nat](q:Q<Bit>)->Q<Bit>{h(ctrl q);q}
          unitary fn unused(q:Q<Bit>)->Q<Bit>{oracle[1](q)}",
            "contract",
        ),
        (
            "unitary fn unused(q:Q<Bit>)->Q<Bit>{if static 0==0 {q}else{z(ctrl q);q}}",
            "unsupported",
        ),
        (
            "classical fn flip(b:Bit)->Bit{not b}
          meaning Flip:Bit=permutation_by(flip);
          unitary fn identity(q:Q<Bit>)->Q<Bit>{q}
          unitary fn unused(q:Q<Bit>)->Q<Bit>{z(ctrl q);adjoint(checked_op(identity,Flip))(q)}",
            "contract",
        ),
    ] {
        let text = format!("use std::gate::z;{body}pub unitary fn main(q:Q<Bit>)->Q<Bit>{{q}}");
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let error = source
            .lower_raw_with_kernel(
                &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
                &mut Budget::new(DEFAULT_EXACT_WORK),
            )
            .unwrap_err();
        assert_eq!(error.code(), code, "{text}: {error}");
        if body.contains("checked_op(identity,Flip)") {
            assert!(error.message().contains("original Meaning"), "{error}");
        } else {
            assert_eq!(error.module(), Some("main"));
            assert!(
                ["h(ctrl ", "z(ctrl "]
                    .iter()
                    .any(|prefix| text[error.span().start..error.span().end].starts_with(prefix)),
                "{error}"
            );
        }
    }
    let parsed = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([
            (
                "main".into(),
                "pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}".into(),
            ),
            (
                "helper".into(),
                "unitary fn unused(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}".into(),
            ),
        ]),
    )
    .unwrap();
    let error = parsed
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw_with_kernel(
            &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
            &mut Budget::new(DEFAULT_EXACT_WORK),
        )
        .unwrap_err();
    assert_eq!(error.code(), "contract");
    assert_eq!(error.module(), Some("helper"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_control_requires_checker_and_one_bounded_budget() {
    use qleisli::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    let source = selected("use std::gate::z;pub unitary fn main(q:Q<Bit>)->Q<Bit>{z(ctrl q);q}")
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for limit in [0, 1, DEFAULT_EXACT_WORK + 1] {
        assert_eq!(
            source
                .lower_raw_with_kernel(&kernel, &mut Budget::new(limit))
                .unwrap_err()
                .code(),
            "limit"
        );
    }
    let unavailable = Kernel::new(env!("CARGO_MANIFEST_DIR"), qleisli::edition::Edition::E2026);
    assert_eq!(
        source
            .lower_raw_with_kernel(&unavailable, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap_err()
            .code(),
        "io"
    );
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    source.lower_raw_with_kernel(&kernel, &mut budget).unwrap();
    let spent = DEFAULT_EXACT_WORK - budget.remaining();
    assert!(spent > 1);
    assert_eq!(
        source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(spent - 1))
            .unwrap_err()
            .code(),
        "limit"
    );
    // Reusing storage/budget does not reuse native acceptance or mutate roles.
    assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_control_cannot_erase_inactive_original_calls_or_bad_zero_power_providers() {
    use qleisli::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    let empty = checked_raw(
        "pub unitary fn main(q:Q<Bit>)->Q<Bit>{
             qfor static i in 0..0 carry r=q {h(ctrl r);yield r;}
         }",
        "main::main",
    );
    let identity = checked_raw("pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}", "main::main");
    assert_eq!(empty.raw(), identity.raw());

    for (body, code) in [
        (
            "unitary fn unused(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{q}",
            "contract",
        ),
        (
            "pub unitary fn main(q:Q<Bit>)->Q<Bit>{if static 0==0 {q}else{h(ctrl q);q}}",
            "unsupported",
        ),
        (
            "unitary fn oracle(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{power(oracle,0)(q)}",
            "contract",
        ),
        (
            "unitary fn oracle(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{adjoint(oracle)(q)}",
            "contract",
        ),
        (
            "unitary fn oracle(q:Q<Bit>)->Q<Bit>{z(ctrl q);q}pub unitary fn main(q:Q<Bit>)->Q<Bit>{adjoint(oracle)(q)}",
            "unsupported",
        ),
        (
            "unitary fn oracle[const N:Nat](q:Q<Bit>)->Q<Bit>{qfor static i in 0..N carry r=q {h(ctrl r);yield r;}}pub unitary fn main(q:Q<Bit>)->Q<Bit>{let q=oracle[0](q);oracle[1](q)}",
            "contract",
        ),
    ] {
        let text = format!("use std::gate::z;{body}");
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let error = source
            .lower_raw_with_kernel(
                &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
                &mut Budget::new(DEFAULT_EXACT_WORK),
            )
            .unwrap_err();
        assert_eq!(error.code(), code, "{text}: {error}");
        assert_eq!(error.module(), Some("main"));
        assert!(
            ["h(ctrl ", "z(ctrl "]
                .iter()
                .any(|prefix| text[error.span().start..error.span().end].starts_with(prefix)),
            "{text}: {error}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn updated_owners_survive_nested_blocks_calls_and_measurement() {
    for (body, expected) in [
        ("let q=init0(); x(excl q); measure_z(q)", vec![true]),
        (
            "let q=init0(); h(excl q); h(excl q); x(excl q); measure_z(q)",
            vec![true],
        ),
        (
            "let c=init0(); let t=init0(); x(excl c); cnot(excl c,excl t); (measure_z(c),measure_z(t))",
            vec![true, true],
        ),
    ] {
        let output = if expected.len() == 1 {
            "Bit"
        } else {
            "(Bit,Bit)"
        };
        let source = format!("{IMPORTS} pub observe fn main()->{output}{{{body}}}");
        let finite = compile_project(&SourceRoot::new(&source).0).unwrap();
        let proposal = selected(&source)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower_raw()
            .unwrap();
        let concrete = Kernel::selected(qleisli::edition::Edition::E2026)
            .unwrap()
            .accept(proposal.proposal())
            .unwrap();
        // These expected computational outcomes come from X/CNOT algebra,
        // independently of either frontend's ownership or lowering bookkeeping.
        for accepted in [&finite, &concrete] {
            let actual = run_closed(accepted, SimulationLimits::default()).unwrap();
            assert_runtime_distribution(&actual, &BTreeMap::from([(expected.clone(), 1.0)]));
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn global_calls_preserve_exact_coefficient_and_external_reference() {
    let source = format!(
        "{IMPORTS}
        unitary fn flip(q:Q<Bit>)->Q<Bit>{{x(q)}}
        pub unitary fn apply(q:Q<Bit>)->Q<Bit>{{flip(excl q);q}}"
    );
    let proposal = selected(&source)
        .instantiate("main::apply", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap();
    let kernel = qleisli::interchange::hierarchical::Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native checker"),
        qleisli::edition::Edition::E2026,
    );
    let accepted = kernel
        .check_against_native(proposal.payload(), proposal.comparison_request())
        .unwrap();
    let input = vec![[0.25, -0.5], [0.75, 0.125], [-0.25, 0.375], [0.5, -0.625]];
    let actual = accepted
        .execute_pure(
            &input,
            2,
            qleisli::interchange::hierarchical::execution::ExecutionLimits {
                max_amplitudes: 16,
                max_steps: 1000,
            },
        )
        .unwrap();
    // The system axis occupies the low bit. X toggles it while the
    // reference index (high bit) and each complex coefficient stay unchanged.
    assert_runtime_amplitudes(
        &actual.amplitudes,
        &(0..4).map(|i| input[i ^ 1]).collect::<Vec<_>>(),
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn finite_nested_runtime_branch_retains_updated_owner() {
    let source = format!(
        "{IMPORTS} pub observe fn main()->Bit{{
        let q=init0();let u=if 1{{x(excl q);()}}else{{()}};measure_z(q)}}"
    );
    let finite = compile_project(&SourceRoot::new(&source).0).unwrap();
    assert_runtime_distribution(
        &run_closed(&finite, SimulationLimits::default()).unwrap(),
        &BTreeMap::from([(vec![true], 1.0)]),
    );
    // Runtime conditional preparation remains outside the existing selected
    // projection profile. Do not silently expand that unrelated contract.
    let error = selected(&source)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .expect_err("runtime conditional remains outside selected projection");
    assert_eq!(error.code(), "unsupported");
}

#[test]
fn overlap_spent_owner_wrong_interface_and_nonunitary_calls_refuse() {
    for body in [
        "let q=init0(); cnot(excl q,excl q);measure_z(q)",
        "let q=init0(); cnot(ctrl q,excl q);measure_z(q)",
        "let q=init0(); let b=measure_z(q);x(excl q);b",
        "let q=init0();measure_z(excl q);0",
        "let q=init0();bad(excl q);measure_z(q)",
        "let q=0;x(excl q);q",
    ] {
        let source = format!(
            "{IMPORTS}
            observe fn bad(q:Q<Bit>)->Q<Bit>{{let b=measure_z(q);init0()}}
            pub observe fn main()->Bit{{{body}}}"
        );
        assert!(
            check_project(&SourceRoot::new(&source).0).is_err(),
            "{source}"
        );
        assert!(
            ParsedProgram::parse(
                qleisli::edition::Edition::E2026,
                BTreeMap::from([("main".into(), source.clone())])
            )
            .is_err(),
            "{source}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn both_source_paths_preserve_ctrl_phase_kickback_and_an_entangled_reference() {
    for (body, expected) in [
        (
            "let c=init0();let t=init0();h(excl c);x(excl t);h(excl t);cnot(ctrl c,excl t);h(excl c);h(excl t);(measure_z(c),measure_z(t))",
            vec![true, true],
        ),
        (
            "let c=init0();let r=init0();let t=init0();h(excl c);cnot(excl c,excl r);x(excl t);h(excl t);cnot(ctrl c,excl t);cnot(excl c,excl r);h(excl c);h(excl t);(measure_z(c),measure_z(r),measure_z(t))",
            vec![true, false, true],
        ),
        (
            "let c=init0();let t=init0();x(excl t);cnot(ctrl t,excl c);(measure_z(c),measure_z(t))",
            vec![true, true],
        ),
    ] {
        let result = if expected.len() == 2 {
            "(Bit,Bit)"
        } else {
            "(Bit,Bit,Bit)"
        };
        let source = format!("{IMPORTS} pub observe fn main()->{result}{{{body}}}");
        let accepted = compile_project(&SourceRoot::new(&source).0).unwrap();
        let raw = checked_raw(&source, "main::main");
        for accepted in [&accepted, &raw] {
            let actual = run_closed(accepted, SimulationLimits::default()).unwrap();
            // X prepares |1>, H X prepares |->, and CNOT on |-> produces
            // phase kickback. Uncomputing the CNOT to r exposes that phase while
            // retaining its correlation: the expected output is exactly 101.
            assert!(
                (actual[&expected] - 1.0).abs() < 1e-12,
                "{source}: {actual:?}"
            );
            assert!(
                actual
                    .iter()
                    .filter(|(bits, _)| *bits != &expected)
                    .all(|(_, p)| *p < 1e-12)
            );
        }
        // Kernel-free preparation must still refuse control obligations;
        // checked lowering does not confer reusable native authority.
        assert_eq!(
            selected(&source)
                .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate()
                .unwrap()
                .lower_raw()
                .unwrap_err()
                .code(),
            "unsupported"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn finite_ctrl_rejects_actual_sector_changes_and_unused_lying_calls() {
    for call in ["h(ctrl c)", "x(ctrl c)", "cnot(excl c,ctrl t)"] {
        let source = format!(
            "{IMPORTS} pub observe fn main()->(Bit,Bit){{let c=init0();let t=init0();{call};(measure_z(c),measure_z(t))}}"
        );
        let error = compile_project(&SourceRoot::new(&source).0).unwrap_err();
        assert_eq!(error.code, ErrorCode::Contract, "{error}");
        assert!(error.message.contains("sector preservation"));
        assert!(error.message.contains("not read-only"));
        assert!(error.message.contains("phase kickback"));
        let source = selected(&source)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let error = source
            .lower_raw_with_kernel(
                &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
                &mut qleisli::contract::exact::Budget::new(qleisli::contract::DEFAULT_EXACT_WORK),
            )
            .unwrap_err();
        assert_eq!(error.code(), "contract");
        assert!(error.message().contains("sector preservation"));
        assert!(error.message().contains("not read-only access"));
        assert!(error.message().contains("phase kickback is permitted"));
        assert!(
            error
                .message()
                .contains("use excl for arbitrary coherent access")
        );
    }
    let source = format!(
        "{IMPORTS} unitary fn bad(q:Q<Bit>)->Q<Bit>{{h(ctrl q);q}} pub observe fn main()->Bit{{0}}"
    );
    assert_eq!(
        check_project(&SourceRoot::new(&source).0).unwrap_err().code,
        ErrorCode::Contract
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn finite_ctrl_checks_nested_calls_and_keeps_zero_width_phase() {
    let source=format!("{IMPORTS}
        unitary fn apply(c:Q<Bit>,t:Q<Bit>)->(Q<Bit>,Q<Bit>){{cnot(ctrl c,excl t);(c,t)}}
        pub observe fn main()->(Bit,Bit){{let c=init0();let t=init0();x(excl c);apply(ctrl c,excl t);(measure_z(c),measure_z(t))}}");
    let accepted = compile_project(&SourceRoot::new(&source).0).unwrap();
    assert!(
        (run_closed(&accepted, SimulationLimits::default()).unwrap()[&vec![true, true]] - 1.0)
            .abs()
            < 1e-12
    );
    let raw = checked_raw(&source, "main::main");
    assert!(
        (run_closed(&raw, SimulationLimits::default()).unwrap()[&vec![true, true]] - 1.0).abs()
            < 1e-12
    );
    let source = "pub unitary fn f(q:Q<Unit>)->Q<Unit>{global_phase_eighth(ctrl q);q}";
    check_project(&SourceRoot::new(source).0).unwrap();
    let raw = checked_raw(source, "main::f");
    assert_eq!(raw.raw().quantum_inputs.len(), 1);
    assert!(raw.raw().quantum_inputs[0].wires.is_empty());
    let root = SourceRoot::new(source);
    let unavailable = Kernel::new(env!("CARGO_MANIFEST_DIR"), qleisli::edition::Edition::E2026);
    let error = qleisli::frontend::compile::check_project_with_kernel(
        &root.0,
        qleisli::frontend::project::SourcePolicy::default(),
        &unavailable,
    )
    .unwrap_err();
    assert_eq!(error.code, "project");
    let source = "use std::gate::z;
        unitary fn diagonal(q:Q<(Bit,Unit)>)->Q<(Bit,Unit)>{
            let (b,u)=split(q);z(excl b);global_phase_eighth(excl u);join(b,u)
        }
        pub unitary fn f(q:Q<(Bit,Unit)>)->Q<(Bit,Unit)>{diagonal(ctrl q);q}";
    check_project(&SourceRoot::new(source).0).unwrap();
}

#[test]
fn access_markers_remain_ordinary_contextual_names() {
    let source = "unitary fn excl(q:Q<Bit>)->Q<Bit>{q}
        unitary fn ctrl(q:Q<Bit>)->Q<Bit>{excl(q)}
        pub unitary fn f(q:Q<Bit>)->Q<Bit>{ctrl(q)}";
    selected(source)
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn zero_width_owner_keeps_phase_and_cannot_be_duplicated() {
    let source = "
        pub unitary fn f(q:Q<Unit>)->Q<Unit>{global_phase_eighth(excl q);q}";
    let proposal = selected(source)
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap();
    let kernel = qleisli::interchange::hierarchical::Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native checker"),
        qleisli::edition::Edition::E2026,
    );
    let accepted = kernel
        .check_against_native(proposal.payload(), proposal.comparison_request())
        .unwrap();
    let input = vec![[0.25, -0.5], [0.75, 0.125]];
    let actual = accepted
        .execute_pure(
            &input,
            2,
            qleisli::interchange::hierarchical::execution::ExecutionLimits {
                max_amplitudes: 16,
                max_steps: 1000,
            },
        )
        .unwrap();
    let s = std::f64::consts::FRAC_1_SQRT_2;
    for (actual, [re, im]) in actual.amplitudes.iter().zip(input) {
        assert!((actual[0] - (re - im) * s).abs() < 1e-12);
        assert!((actual[1] - (re + im) * s).abs() < 1e-12);
    }
    let source = "unitary fn pair(q:Q<Unit>,r:Q<Unit>)->(Q<Unit>,Q<Unit>){(q,r)}
        pub unitary fn f(q:Q<Unit>)->Q<Unit>{pair(excl q,excl q);q}";
    assert!(check_project(&SourceRoot::new(source).0).is_err());
    assert!(
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.into())])
        )
        .is_err()
    );
}

#[test]
fn exact_owner_shape_and_actual_body_effect_are_required() {
    for (definition, finite_code, selected_code) in [
        (
            "unitary fn change(q:Q<(Bit,Unit)>)->(Q<Bit>,Q<Unit>){split(q)}",
            ErrorCode::TypeMismatch,
            "type",
        ),
        (
            "fn change(q:Q<(Bit,Unit)>)->Q<(Bit,Unit)>{let (b,u)=split(q);let m=measure_z(b);discard(u);join(init0(),unit(()))}",
            ErrorCode::Effect,
            "effect",
        ),
        (
            "unitary fn change(q:Q<(Bit,Unit)>)->Q<(Unit,Bit)>{basis q as (b,()){((),b)}}",
            ErrorCode::TypeMismatch,
            "type",
        ),
    ] {
        let source = format!(
            "{IMPORTS}\x20
\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20
            {definition} pub unitary fn f(q:Q<(Bit,Unit)>)->Q<(Bit,Unit)>{{change(excl q);q}}"
        );
        let finite = check_project(&SourceRoot::new(&source).0).unwrap_err();
        assert_eq!(finite.code, finite_code, "{source}\n{finite}");
        let selected = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.clone())]),
        )
        .unwrap_err();
        assert_eq!(selected.code(), selected_code, "{source}\n{selected}");
        if selected_code == "type" {
            assert!(selected.message().contains("exclusive call must return"));
            assert!(finite.message.contains("exclusive call must return"));
        } else {
            assert!(
                selected
                    .message()
                    .contains("\"externally unitary\" is not supported")
            );
            assert!(
                finite
                    .message
                    .contains("\"externally unitary\" is not supported")
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn reassembled_owner_and_callee_binders_do_not_restore_old_snapshot() {
    let source = format!(
        "{IMPORTS}\x20
        unitary fn transform(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{{
            let (a,b)=split(q);x(excl a);join(a,b)
        }}
        pub observe fn main()->(Bit,Bit){{
            let q=join(init0(),init0());transform(excl q);
            let (a,b)=split(q);(measure_z(a),measure_z(b))
        }}"
    );
    let finite = compile_project(&SourceRoot::new(&source).0).unwrap();
    let proposal = selected(&source)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw()
        .unwrap();
    let concrete = Kernel::selected(qleisli::edition::Edition::E2026)
        .unwrap()
        .accept(proposal.proposal())
        .unwrap();
    for accepted in [&finite, &concrete] {
        assert_runtime_distribution(
            &run_closed(accepted, SimulationLimits::default()).unwrap(),
            &BTreeMap::from([(vec![true, false], 1.0)]),
        );
    }
}

#[test]
fn contextual_markers_keep_original_locations_and_bounded_arity() {
    use qleisli::frontend::ast::{ExprKind, FnBody, QuantumAccess, StmtKind};
    use qleisli::frontend::parser::parse_module;
    let source = "// π source\r\npub unitary fn f(q:Q<Bit>)->Q<Bit>{h(excl q);q}";
    let module = parse_module(source).unwrap();
    let FnBody::Quantum(body) = &module.decls[0].body else {
        panic!("quantum body")
    };
    let StmtKind::Expr(call) = &body.statements[0].kind else {
        panic!("expression statement")
    };
    let ExprKind::AccessCall { args, .. } = &call.kind else {
        panic!("access call")
    };
    assert_eq!(args[0].access(), Some(QuantumAccess::Excl));
    assert_eq!(
        &source[args[0].value.span.start..args[0].value.span.end],
        "excl q"
    );
    let ExprKind::Name(owner) = &args[0].value.kind else {
        panic!("lexical owner")
    };
    assert_eq!(&source[owner.span.start..owner.span.end], "q");
    for arguments in ["excl q[]", "excl q()"] {
        assert!(
            parse_module(&format!("fn f(q:Q<Bit>)->Q<Bit>{{h({arguments});q}}")).is_err(),
            "{arguments}"
        );
    }
    for arguments in ["excl q,q", "q,excl q"] {
        parse_module(&format!("fn f(q:Q<Bit>)->Q<Bit>{{h({arguments});q}}")).unwrap();
    }
    // Whitespace before a normal call's parenthesis does not turn the
    // ordinary identifier `excl` into an argument marker.
    parse_module("fn f(q:Q<Bit>)->Q<Bit>{h(excl (q));q}").unwrap();
    let source = format!(
        "fn f(q:Q<Bit>)->Q<Bit>{{h({});q}}",
        vec!["excl q"; 65].join(",")
    );
    let error = parse_module(&source).unwrap_err();
    assert!(error.message.contains("64"), "{error}");

    let ordinary = vec!["()"; 64].join(",");
    let source = format!("fn f(q:Q<Bit>)->Q<Bit>{{h({ordinary},excl q);q}}");
    let error = parse_module(&source).unwrap_err();
    assert!(error.message.contains("64"), "{error}");
}

#[test]
fn indexed_places_retain_original_axis_and_owner_occurrences() {
    use qleisli::frontend::ast::{AxisSelection, ExprKind, FnBody, QuantumAccess, StmtKind};
    use qleisli::frontend::parser::parse_module;
    let source = "// π\r\npub unitary fn f[const k:Nat](q:Q<Bits<3>>)->Q<Bits<3>>{gate(excl q[k+1],ctrl q[0..k]);q}";
    let module = parse_module(source).unwrap();
    let FnBody::Quantum(body) = &module.decls[0].body else {
        panic!("quantum body")
    };
    let StmtKind::Expr(call) = &body.statements[0].kind else {
        panic!("call")
    };
    let ExprKind::AccessCall { args, .. } = &call.kind else {
        panic!("access call")
    };
    assert_eq!(args.len(), 2);
    for (arg, access, text) in [
        (&args[0], QuantumAccess::Excl, "excl q[k+1]"),
        (&args[1], QuantumAccess::Ctrl, "ctrl q[0..k]"),
    ] {
        assert_eq!(arg.access(), Some(access));
        assert_eq!(&source[arg.value.span.start..arg.value.span.end], text);
        let ExprKind::Name(owner) = &arg.value.kind else {
            panic!("parent owner")
        };
        assert_eq!(&source[owner.span.start..owner.span.end], "q");
    }
    assert!(matches!(args[0].selection(), Some(AxisSelection::Index(_))));
    assert!(matches!(
        args[1].selection(),
        Some(AxisSelection::Range { .. })
    ));
    for expression in [
        "q[0]",
        "q[0..1]",
        "h(q[0])",
        "h(excl q[..1])",
        "h(ctrl q[0..])",
    ] {
        assert!(
            parse_module(&format!("fn f(q:Q<Bits<2>>)->Q<Bits<2>>{{{expression};q}}")).is_err(),
            "{expression}"
        );
    }
}

#[test]
fn indexed_places_check_symbolic_bounds_and_ordered_selected_types() {
    for text in [
        "pub unitary fn f[const N:Nat,const K:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires K<N {h(excl q[K]);q}",
        "unitary fn id[const W:Nat](r:Q<Bits<W>>)->Q<Bits<W>>{r} pub unitary fn f[const N:Nat,const A:Nat,const B:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires A<=B,B<=N {id[B-A](excl q[A..B]);q}",
        "unitary fn pair[const A:Nat,const B:Nat](a:Q<Bits<A>>,b:Q<Bits<B>>)->(Q<Bits<A>>,Q<Bits<B>>){(a,b)}pub unitary fn f[const N:Nat,const K:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires K<=N {pair[N-K,K](excl q[K..N],ctrl q[0..K]);q}",
        "use std::gate::cnot;pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{cnot(ctrl q[0],excl q[1]);q}",
        "use std::gate::cnot;pub unitary fn f[const N:Nat,const I:Nat,const J:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires I<J,J<N {cnot(ctrl q[I],excl q[J]);q}",
        "use std::gate::cnot;pub unitary fn f(a:Q<Bits<1>>,b:Q<Bits<1>>)->(Q<Bits<1>>,Q<Bits<1>>){cnot(ctrl a[0],excl b[0]);(a,b)}",
        "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{static let k=1;h(excl q[k]);h(excl q[0]);q}",
        "unitary fn id(r:Q<Bits<0>>)->Q<Bits<0>>{r}pub unitary fn f(q:Q<Bits<0>>)->Q<Bits<0>>{id(excl q[0..0]);q}",
    ] {
        let parsed = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.into())]),
        );
        assert!(parsed.is_ok(), "{text}: {parsed:?}");
        assert_eq!(parsed.unwrap().source("main"), Some(text));
    }
}

#[test]
fn indexed_places_refuse_unproved_bounds_overlap_and_changed_interfaces() {
    for (body, code) in [
        ("h(excl q[2]);q", "size"),
        ("h(excl q[0-1]);q", "size"),
        (
            "h(excl q[170141183460469231731687303715884105727]);q",
            "limit",
        ),
        ("cnot(ctrl q[0],excl q[0]);q", "ownership"),
        ("range_pair(excl q[0..2],ctrl q[1..2]);q", "ownership"),
        ("range_pair(excl q,ctrl q[0..0]);q", "ownership"),
        ("h(excl q[0..1]);q", "type"),
        ("range(excl q[0]);q", "type"),
        ("change(excl q[0]);q", "type"),
        ("measure_z(excl q[0]);q", "effect"),
        ("let moved=q;h(excl q[0]);moved", "ownership"),
        ("let k=0;h(excl q[k]);q", "static"),
    ] {
        let text = format!(
            "use std::gate::cnot;unitary fn range(r:Q<Bits<1>>)->Q<Bits<1>>{{r}}unitary fn range_pair(a:Q<Bits<2>>,b:Q<Bits<1>>)->(Q<Bits<2>>,Q<Bits<1>>){{(a,b)}}unitary fn change(r:Q<Bit>)->(Q<Bit>,Unit){{(r,())}}pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{{{body}}}"
        );
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.clone())]),
        )
        .unwrap_err();
        assert_eq!(error.code(), code, "{text}: {error}");
        if body.contains("170141183460469231731687303715884105727") {
            assert_eq!(
                &text[error.span().start..error.span().end],
                "excl q[170141183460469231731687303715884105727]"
            );
        }
    }
}

#[test]
fn indexed_place_obligations_cover_unused_branches_and_empty_loops() {
    for (program, code) in [
        (
            "unitary fn unused(q:Q<Bits<2>>)->Q<Bits<2>>{h(excl q[2]);q}pub unitary fn f(q:Q<Bit>)->Q<Bit>{q}",
            "size",
        ),
        (
            "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{if static 0==0 {q}else{h(excl q[0..1]);q}}",
            "type",
        ),
        (
            "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{if 1 {q}else{h(excl q[2]);q}}",
            "size",
        ),
        (
            "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{qfor static i in 0..0 carry r=q{h(excl r[0..1]);yield r;}}",
            "type",
        ),
        (
            "pub unitary fn f[const N:Nat,const K:Nat](q:Q<Bits<N>>)->Q<Bits<N>>{h(excl q[K]);q}",
            "size",
        ),
    ] {
        let text = program.to_owned();
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.clone())]),
        )
        .unwrap_err();
        assert_eq!(error.code(), code, "{text}: {error}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn indexed_place_profiles_preserve_the_common_judgment_before_transport() {
    let text = "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{h(excl q[0]);q}";
    let parsed = selected(text);
    let source = parsed
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let proposal = source.lower_raw().unwrap();
    let accepted = Kernel::selected(qleisli::edition::Edition::E2026)
        .unwrap()
        .accept(proposal.proposal())
        .unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
    check_project(&SourceRoot::new(text).0).unwrap();
    // An invalid source must fail the common judgment before either lowerer.
    let invalid = text.replace("q[0]", "q[2]");
    assert_eq!(
        check_project(&SourceRoot::new(&invalid).0)
            .unwrap_err()
            .code,
        ErrorCode::TypeMismatch
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_selected_places_preserve_phase_and_order_against_explicit_owner_flow() {
    let source = "
        use std::gate::cnot;
        use std::state::init0;
        unitary fn explicit(q:Q<(Bits<3>,Bit)>)->Q<(Bits<3>,Bit)>{
            let(q,reference)=split(q);
            let(c,r)=take_bit[3,2](q);
            let(t,r)=take_bit[2,0](r);
            let(c,t)=cnot(c,t);
            let r=put_bit[2,0](t,r);
            let q=put_bit[3,2](c,r);
            join(global_phase_eighth(q),reference)
        }
        meaning Expected:(Bits<3>,Bit)=reference(explicit);
        unitary fn selected(q:Q<(Bits<3>,Bit)>)->Q<(Bits<3>,Bit)>{
            let(q,reference)=split(q);
            static let control=2;
            cnot(ctrl q[control],excl q[0]);
            global_phase_eighth(ctrl q[1..1]);
            join(q,reference)
        }
        pub observe fn main()->Bit{
            let z=basis unit(()) as _ { empty_bits() };
            let q=put_bit[3,2](init0(),put_bit[2,1](init0(),put_bit[1,0](init0(),z)));
            let(q,r)=split(apply_contract(selected,Expected,join(q,init0())));
            discard(q);
            measure_z(r)
        }";
    for selection in ["q[1..1]", "q[0..3]"] {
        let variant = source.replace("q[1..1]", selection);
        compile_project(&SourceRoot::new(&variant).0).unwrap();
    }
    for changed in [
        source.replace("ctrl q[control],excl q[0]", "ctrl q[0],excl q[control]"),
        source.replace("global_phase_eighth(ctrl q[1..1]);", ""),
    ] {
        let failure = compile_project(&SourceRoot::new(&changed).0).unwrap_err();
        assert_eq!(failure.code, ErrorCode::Contract, "{failure}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_selected_controls_check_closed_dormant_sites() {
    for call in ["h(ctrl q[0])", "flip(ctrl q[0])", "hold[flip](ctrl q[0])"] {
        let source = format!(
            "use std::gate::x;
             unitary fn flip(q:Q<Bit>)->Q<Bit>{{x(q)}}
             unitary fn hold[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>
             requires Applicable(U){{U(q)}}
             pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{{
                 if static 0==0 {{q}} else {{{call};q}}
             }}"
        );
        let failure = check_project(&SourceRoot::new(&source).0).unwrap_err();
        assert_eq!(failure.code, ErrorCode::Contract, "{call}: {failure}");
        assert!(failure.message.contains("sector preservation"), "{failure}");
        assert_eq!(&source[failure.span.start..failure.span.end], call);
    }
    // The closed action can be checked under the original empty branch
    // without constructing an out-of-range view in the caller's register.
    check_project(
        &SourceRoot::new(
            "pub unitary fn f(q:Q<Bits<2>>)->Q<Bits<2>>{
            if static 0==0 {q} else {phase[1,3](ctrl q[2]);q}
        }",
        )
        .0,
    )
    .unwrap();
    // A symbolic index does not hide a closed nonsector action.
    let generic = "unitary fn f[const N:Nat,const K:Nat](q:Q<Bits<N>>)->Q<Bits<N>>
        requires K<N {h(ctrl q[K]);q}";
    let failure = check_project(&SourceRoot::new(generic).0).unwrap_err();
    assert_eq!(failure.code, ErrorCode::Contract, "{failure}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_static_fold_restores_the_parent_at_each_original_index() {
    let source = "
        use std::gate::x;
        use std::state::init0;
        unitary fn flip_all[const N:Nat](q:Q<Bits<N>>)->Q<Bits<N>>{
            qfor static i in 0..N carry r=q {
                x(excl r[i]);
                global_phase_eighth(ctrl r[0..i]);
                yield r;
            }
        }
        pub observe fn main()->(Bit,Bit){
            let empty=basis unit(()) as _ { empty_bits() };
            let q=put_bit[2,0](init0(),put_bit[1,0](x(init0()),empty));
            let(a,r)=take_bit[2,0](flip_all[2](q));
            let(b,r)=take_bit[1,0](r);
            discard(r);
            (measure_z(a),measure_z(b))
        }";
    let accepted = compile_project(&SourceRoot::new(source).0).unwrap();
    let distribution = run_closed(&accepted, SimulationLimits::default()).unwrap();
    assert_runtime_distribution(&distribution, &BTreeMap::from([(vec![true, false], 1.0)]));
}

#[test]
fn symbolic_place_overlap_requires_original_binder_guards() {
    let text = "use std::gate::cnot;pub unitary fn f[const N:Nat,const I:Nat,const J:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires I<N,J<N {cnot(ctrl q[I],excl q[J]);q}";
    let error = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), text.into())]),
    )
    .expect_err("disjointness is not implied by independent bounds");
    assert_eq!(error.code(), "ownership");
    assert_eq!(&text[error.span().start..error.span().end], "excl q[J]");
    let text = "pub unitary fn f[const N:Nat](q:Q<Bits<N>>)->Q<Bits<N>>{let N=0;h(excl q[N]);q}";
    let error = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), text.into())]),
    )
    .expect_err("runtime shadow is not a static index");
    assert_eq!(error.code(), "name", "{error}");
}

#[test]
fn indexed_places_reject_nonlinear_indices_and_exhausted_affine_checks() {
    let nonlinear = "pub unitary fn transform[const I: Nat,const J: Nat](q:Q<Bits<4>>)->Q<Bits<4>> requires I<2,J<2 { h(excl q[I*J]); q }\n";
    // The declaration and fold are valid with 32 Nat parameters. The index
    // obligation adds the loop binder as the 33rd solver variable.
    let parameters = (0..32)
        .map(|index| format!("const I{index}: Nat"))
        .collect::<Vec<_>>()
        .join(",");
    let bounded = format!(
        "pub unitary fn transform[{parameters}](q:Q<Bits<4>>)->Q<Bits<4>> {{ qfor static k in 0..4 carry r=q {{ h(excl r[k]); yield r; }} }}\n"
    );
    let parse = |text: &str| {
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.into())]),
        )
    };
    parse(&bounded.replace("h(excl r[k]); ", "")).unwrap();
    for (text, code, at, reason) in [
        (
            nonlinear,
            "unsupported",
            "I*J",
            "symbolic sizes is nonlinear",
        ),
        (
            &bounded,
            "limit",
            "excl r[k]",
            "while checking static quantum place bounds or disjointness",
        ),
    ] {
        let error = parse(text).unwrap_err();
        assert_eq!(error.code(), code, "{error}");
        assert_eq!(&text[error.span().start..error.span().end], at);
        assert!(error.to_string().contains(reason), "{error}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_indexed_places_preserve_exact_axis_phase_and_reference() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for n in 1..=3 {
        for k in 0..n {
            for (gate, flip) in [("x(excl q[K]);", true), ("z(ctrl q[K]);", false)] {
                let text = format!(
                    "use std::gate::x; use std::gate::z;pub unitary fn main[const K:Nat](input:Q<(Bits<{n}>,Bit)>)->Q<(Bits<{n}>,Bit)> requires K<{n}{{let(q,r)=split(input);{gate}join(q,r)}}"
                );
                let source = selected(&text)
                    .instantiate(
                        "main::main",
                        BTreeMap::from([("K".into(), k)]),
                        BTreeMap::new(),
                    )
                    .unwrap()
                    .elaborate()
                    .unwrap();
                let proposal = source
                    .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let basis = BasisType::Pair(Box::new(BasisType::Bits(n)), Box::new(BasisType::Bit));
                let meaning = if flip {
                    FiniteMeaning::permutation(
                        basis,
                        (0..1u16 << (n + 1)).map(|label| label ^ (1 << k)).collect(),
                    )
                    .unwrap()
                } else {
                    FiniteMeaning::phase(
                        basis,
                        (0..1u16 << (n + 1))
                            .map(|label| if label & (1 << k) != 0 { 4 } else { 0 })
                            .collect(),
                    )
                    .unwrap()
                };
                proposal
                    .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let accepted = kernel.accept(proposal.proposal()).unwrap();
                proposal.validate_source_steps(&accepted).unwrap();
                // One indexed take/put contributes six structural rows,
                // plus the two reference split/join boundaries. Ordinary X
                // and Z may contain several actual gate rows; the independent
                // complete Meaning above fixes their phase, axes and reference.
                let operations = &accepted.raw().operations;
                assert_eq!(
                    operations
                        .iter()
                        .filter(|op| matches!(
                            op,
                            qleisli::ir::RawOp::Split { .. } | qleisli::ir::RawOp::Join { .. }
                        ))
                        .count(),
                    8
                );
                assert!(operations.iter().any(|op| matches!(
                    op,
                    qleisli::ir::RawOp::Gate { .. } | qleisli::ir::RawOp::ApplyUnitary { .. }
                )));
                assert!(operations.iter().all(|op| matches!(
                    op,
                    qleisli::ir::RawOp::Split { .. }
                        | qleisli::ir::RawOp::Join { .. }
                        | qleisli::ir::RawOp::Gate { .. }
                        | qleisli::ir::RawOp::ApplyUnitary { .. }
                )));
                if !flip {
                    assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
                }
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn joint_places_reassemble_updated_values_in_original_axis_order() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for (call, control, target) in [
        ("cnot(ctrl q[0],excl q[2]);", 0, 2),
        ("cnot(ctrl q[2],excl q[0]);", 2, 0),
    ] {
        let text = format!(
            "use std::gate::cnot;pub unitary fn main(input:Q<(Bits<3>,Bit)>)->Q<(Bits<3>,Bit)>{{let(q,r)=split(input);{call}join(q,r)}}"
        );
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let proposal = source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let meaning = FiniteMeaning::permutation(
            BasisType::Pair(Box::new(BasisType::Bits(3)), Box::new(BasisType::Bit)),
            (0..16u16)
                .map(|label| {
                    if label & (1 << control) != 0 {
                        label ^ (1 << target)
                    } else {
                        label
                    }
                })
                .collect(),
        )
        .unwrap();
        proposal
            .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
        // Two selected bit take/put pairs contribute twelve structural
        // rows, and the untouched reference adds two. The ordinary controlled
        // X body joins its operands, applies its retained circuit, then splits
        // them again. No physical routing gate or hidden effect is permitted.
        let operations = &accepted.raw().operations;
        assert_eq!(
            operations
                .iter()
                .filter(|op| matches!(
                    op,
                    qleisli::ir::RawOp::Split { .. } | qleisli::ir::RawOp::Join { .. }
                ))
                .count(),
            12 + 2 + 2
        );
        assert_eq!(
            operations
                .iter()
                .filter(|op| matches!(op, qleisli::ir::RawOp::ApplyUnitary { .. }))
                .count(),
            1
        );
        assert!(operations.iter().all(|op| matches!(
            op,
            qleisli::ir::RawOp::Split { .. }
                | qleisli::ir::RawOp::Join { .. }
                | qleisli::ir::RawOp::ApplyUnitary { .. }
        )));
    }
    let bad = "use std::gate::cnot;pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{cnot(excl q[2],ctrl q[0]);q}";
    let source = selected(bad)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let error = source
        .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap_err();
    assert_eq!(error.code(), "contract");
    assert_eq!(
        &bad[error.span().start..error.span().end],
        "cnot(excl q[2],ctrl q[0])"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_slices_apply_nontrivial_actions_in_half_open_axis_order() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for start in 0..3 {
        for end in start + 1..=3 {
            for phase in [false, true] {
                let (gate, access, index) = if phase {
                    ("z", "ctrl", "N-1")
                } else {
                    ("x", "excl", "0")
                };
                let text = format!(
                    "use std::gate::x; use std::gate::z;fn update[const N:Nat](r:Q<Bits<N>>)->Q<Bits<N>> requires 0<N {{{gate}({access} r[{index}]);r}}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{{update[{}](excl q[{start}..{end}]);q}}",
                    end - start
                );
                let source = selected(&text)
                    .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
                    .unwrap()
                    .elaborate()
                    .unwrap();
                let proposal = source
                    .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let meaning = if phase {
                    FiniteMeaning::phase(
                        BasisType::Bits(3),
                        (0..8)
                            .map(|i| if i & (1 << (end - 1)) != 0 { 4 } else { 0 })
                            .collect(),
                    )
                } else {
                    FiniteMeaning::permutation(
                        BasisType::Bits(3),
                        (0..8).map(|i| i ^ (1 << start)).collect(),
                    )
                }
                .unwrap();
                proposal
                    .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let accepted = kernel.accept(proposal.proposal()).unwrap();
                proposal.validate_source_steps(&accepted).unwrap();
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn hierarchy_selected_places_preserve_slice_order_phase_and_reference() {
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native checker"),
        qleisli::edition::Edition::E2026,
    );
    let text = "
        use std::gate::x;
        use std::gate::z;
        unitary fn update(q:Q<Bits<2>>)->Q<Bits<2>>{x(excl q[0]);z(excl q[1]);q}
        pub unitary fn main(input:Q<(Bits<3>,Bit)>)->Q<(Bits<3>,Bit)>{
            let(q,r)=split(input);
            update(excl q[1..3]);
            global_phase_eighth(excl q[2..2]);
            join(q,r)
        }";
    let proposal = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap();
    let checked = kernel
        .check_against_native(proposal.payload(), proposal.comparison_request())
        .unwrap();
    proposal.validate_pure_source_steps(&checked).unwrap();
    let input: Vec<_> = (0..32)
        .map(|i| [i as f64 + 0.5, 0.125 - i as f64 / 16.0])
        .collect();
    let expected: Vec<_> = (0..32)
        .map(|i| {
            let [re, im] = input[i ^ 2];
            let sign = if i & 4 == 0 { 1.0 } else { -1.0 };
            [
                sign * (re - im) * std::f64::consts::FRAC_1_SQRT_2,
                sign * (re + im) * std::f64::consts::FRAC_1_SQRT_2,
            ]
        })
        .collect();
    let output = checked
        .execute_pure(
            &input,
            2,
            ExecutionLimits {
                max_amplitudes: 64,
                max_steps: 10_000,
            },
        )
        .unwrap();
    assert_runtime_amplitudes(&output.amplitudes, &expected);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_place_control_rechecks_bound_provider_and_shared_work() {
    use qleisli::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    let text = "use std::gate::z;fn provider(q:Q<Bit>)->Q<Bit>{z(q)}unitary fn apply[const U:Op<Bit>](q:Q<Bits<3>>)->Q<Bits<3>> requires Applicable(U){U(ctrl q[1]);q}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{apply[provider](q)}";
    let source = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    source.lower_raw_with_kernel(&kernel, &mut budget).unwrap();
    let spent = DEFAULT_EXACT_WORK - budget.remaining();
    assert!(spent > 1);
    assert_eq!(
        source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(spent - 1))
            .unwrap_err()
            .code(),
        "limit"
    );
    let unavailable = Kernel::new(env!("CARGO_MANIFEST_DIR"), qleisli::edition::Edition::E2026);
    assert_eq!(
        source
            .lower_raw_with_kernel(&unavailable, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap_err()
            .code(),
        "io"
    );
    assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
    let bad = text.replace("{z(q)}", "{h(q)}");
    let source = selected(&bad)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let error = source
        .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap_err();
    assert_eq!(error.code(), "contract");
    assert_eq!(&bad[error.span().start..error.span().end], "U(ctrl q[1])");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn shared_control_order_preserves_exact_action_only_for_compatible_calls() {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
    use qleisli::interchange::finite_leaf::{UnitaryBoundary, check_unitary};

    let edition = qleisli::edition::Edition::E2026;
    let kernel = Kernel::selected(edition).unwrap();
    for (text, shared) in [
        (
            include_str!(
                "fixtures/authoring_sessions/shared-control-order-v030/attempt-01/shared.qli"
            ),
            true,
        ),
        (
            include_str!(
                "fixtures/authoring_sessions/shared-control-order-v030/attempt-01/noncommuting.qli"
            ),
            false,
        ),
    ] {
        let parsed = selected(text);
        let equation = |reverse: bool| {
            Matrix::new(
                8,
                8,
                (0..64)
                    .map(|entry| {
                        let input = entry % 8;
                        let flip = if input & 2 == 0 {
                            0
                        } else if shared {
                            5
                        } else {
                            1
                        };
                        let output = input ^ flip;
                        let z_input = if reverse { input } else { output };
                        if entry / 8 != output {
                            Exact::zero()
                        } else if !shared && z_input & 1 != 0 {
                            Exact::phase(4)
                        } else {
                            Exact::one()
                        }
                    })
                    .collect(),
            )
            .unwrap()
        };
        for (entry, reverse) in [("main::forward", false), ("main::reverse", true)] {
            let source = parsed
                .instantiate(entry, BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate()
                .unwrap();
            let mut budget = Budget::new(DEFAULT_EXACT_WORK);
            let proposal = source.lower_raw_with_kernel(&kernel, &mut budget).unwrap();
            let accepted = kernel.accept(proposal.proposal()).unwrap();
            proposal.validate_source_steps(&accepted).unwrap();
            let boundary = UnitaryBoundary::new(
                BasisType::Bits(3),
                accepted.raw().quantum_inputs[0].clone(),
                accepted.output_ports()[0].clone(),
            )
            .unwrap();
            check_unitary(
                edition,
                proposal.payload(),
                &boundary,
                &equation(reverse),
                &mut budget,
            )
            .unwrap();
            if !shared {
                let error = check_unitary(
                    edition,
                    proposal.payload(),
                    &boundary,
                    &equation(!reverse),
                    &mut budget,
                )
                .unwrap_err();
                assert_eq!(error.code, "contract", "{error}");
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_places_thread_updated_parents_through_static_branches_and_folds() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let text = "use std::gate::x;pub unitary fn main[const R:Nat](q:Q<Bits<3>>)->Q<Bits<3>> requires R<=3 {x(excl q[2]);qfor static k in 0..R carry r=q {x(excl r[k]);let u=if static k==0 {x(excl r[2]);()}else{()};yield r;}}";
    let parsed = selected(text);
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for rounds in 0..=3 {
        let source = parsed
            .instantiate(
                "main::main",
                BTreeMap::from([("R".into(), rounds)]),
                BTreeMap::new(),
            )
            .unwrap()
            .elaborate()
            .unwrap();
        let proposal = source.lower_raw().unwrap();
        let mask = if rounds == 0 { 4 } else { (1 << rounds) - 1 };
        let meaning =
            FiniteMeaning::permutation(BasisType::Bits(3), (0..8).map(|i| i ^ mask).collect())
                .unwrap();
        proposal
            .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn nested_fourier_steps_keep_the_original_axes_and_exact_reference_action() {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
    use qleisli::interchange::finite_leaf::{UnitaryBoundary, check_unitary};
    use qleisli::ir::RawOp;

    let indexed = "use std::gate::controlled_phase;

pub unitary fn transform(q: Q<Bits<2>>) -> Q<Bits<2>> {
    qfor static j in 0..2 carry row=q {
        h(excl row[j]);
        let row = qfor static k in j+1..2 carry live=row {
            controlled_phase[1,k-j+1](ctrl live[k], ctrl live[j]);
            yield live;
        };
        yield row;
    }
}
";
    let explicit = "use std::gate::controlled_phase;

pub unitary fn transform(q: Q<Bits<2>>) -> Q<Bits<2>> {
    let (low,remaining) = take_bit[2,0](q);
    let low = h(low);
    let q = put_bit[2,0](low,remaining);
    let (high,remaining) = take_bit[2,1](q);
    let (low,empty) = take_bit[1,0](remaining);
    let (high,low) = controlled_phase[1,2](high,low);
    let remaining = put_bit[1,0](low,empty);
    let q = put_bit[2,1](high,remaining);
    let (high,remaining) = take_bit[2,1](q);
    let high = h(high);
    put_bit[2,1](high,remaining)
}
";
    let wrong_axis = indexed.replace("h(excl row[j])", "h(excl row[1-j])");
    let wrapper = "pub unitary fn with_reference(input:Q<(Bits<2>,Bit)>)->Q<(Bits<2>,Bit)>{
        let (system,reference)=split(input);
        transform(excl system);
        join(system,reference)
    }";
    let moved_wrapper =
        wrapper.replace("transform(excl system);", "let system = transform(system);");
    let moved = checked_raw(
        &format!("{indexed}\n{moved_wrapper}"),
        "main::with_reference",
    );

    // Low axis first, followed by controlled S and high-axis H, with no
    // physical reversal. This is F4 on the bit-reversed input label, tensored
    // with identity on the high reference bit. Check every exact coefficient,
    // so linearity also fixes the action on reference-entangled states.
    let half = Exact::new([1, 0, 0, 0], 1).unwrap();
    let expected = Matrix::new(
        8,
        8,
        (0..64)
            .map(|entry| {
                let output = entry / 8;
                let input = entry % 8;
                if output & 4 != input & 4 {
                    return Exact::zero();
                }
                let reversed = ((input & 1) << 1) | ((input & 2) >> 1);
                half.mul(Exact::phase(2 * (output & 3) * reversed)).unwrap()
            })
            .collect(),
    )
    .unwrap();

    let edition = qleisli::edition::Edition::E2026;
    let kernel = Kernel::selected(edition).unwrap();
    for (body, wrapper, matches) in [
        (indexed, wrapper, true),
        (explicit, moved_wrapper.as_str(), true),
        (&wrong_axis, wrapper, false),
    ] {
        let source = selected(&format!("{body}\n{wrapper}"))
            .instantiate("main::with_reference", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let proposal = source.lower_raw_with_kernel(&kernel, &mut budget).unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
        assert!(accepted.raw().operations.iter().all(|operation| matches!(
            operation,
            RawOp::Split { .. }
                | RawOp::Join { .. }
                | RawOp::Gate { .. }
                | RawOp::ApplyUnitary { .. }
        )));
        if body == indexed {
            // Ending access gives back the transformed owner without adding
            // an inverse or cleanup beyond the explicit owner-threaded call.
            assert_eq!(accepted.raw(), moved.raw());
        }
        let boundary = UnitaryBoundary::new(
            BasisType::pair(BasisType::Bits(2), BasisType::Bit),
            accepted.raw().quantum_inputs[0].clone(),
            accepted.output_ports()[0].clone(),
        )
        .unwrap();
        let checked = check_unitary(
            edition,
            proposal.payload(),
            &boundary,
            &expected,
            &mut budget,
        );
        if matches {
            checked.unwrap();
        } else {
            assert_eq!(checked.unwrap_err().code, "contract");
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_places_mix_distinct_whole_parents_and_selected_owners() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let text = "use std::gate::cnot;pub unitary fn main(input:Q<(Bits<3>,Bit)>)->Q<(Bits<3>,Bit)>{let(q,r)=split(input);cnot(ctrl q[1],excl r);cnot(ctrl r,excl q[2]);join(q,r)}";
    let source = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let proposal = source
        .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap();
    let meaning = FiniteMeaning::permutation(
        BasisType::Pair(Box::new(BasisType::Bits(3)), Box::new(BasisType::Bit)),
        (0..16)
            .map(|i| {
                let j = if i & 2 != 0 { i ^ 8 } else { i };
                if j & 8 != 0 { j ^ 4 } else { j }
            })
            .collect(),
    )
    .unwrap();
    proposal
        .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap();
    let accepted = kernel.accept(proposal.proposal()).unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_places_apply_original_bound_operations_and_check_actual_ctrl_body() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    for (gate, access, phases) in [("x", "excl", false), ("z", "ctrl", true)] {
        // Static providers require an ordinary function, not a primitive name.
        let text = format!(
            "use std::gate::x; use std::gate::z;fn provider(q:Q<Bit>)->Q<Bit>{{{gate}(q)}}unitary fn apply[const U:Op<Bit>](q:Q<Bits<3>>)->Q<Bits<3>> requires Applicable(U){{U({access} q[1]);q}}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{{apply[provider](q)}}"
        );
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
        let proposal = source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let meaning = if phases {
            FiniteMeaning::phase(
                BasisType::Bits(3),
                (0..8).map(|i| if i & 2 != 0 { 4 } else { 0 }).collect(),
            )
        } else {
            FiniteMeaning::permutation(BasisType::Bits(3), (0..8).map(|i| i ^ 2).collect())
        }
        .unwrap();
        proposal
            .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_place_replay_rejects_native_valid_paired_partition_faults() {
    use qleisli::ir::RawOp;
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for (ty, place) in [("Bit", "q[1]"), ("Bits<1>", "q[1..2]")] {
        let text = format!(
            "unitary fn same(x:Q<{ty}>)->Q<{ty}>{{x}}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{{same(excl {place});q}}"
        );
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let proposal = source.lower_raw().unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
        assert_eq!(accepted.raw().operations.len(), 6);
        for fault in 0..3 {
            let mut raw = accepted.raw().clone();
            if fault < 2 {
                let RawOp::Split { left_bits, .. } = &mut raw.operations[0] else {
                    panic!("selected prefix")
                };
                *left_bits = 0;
                if fault == 1 {
                    // The paired fault still implements identity, but extracts
                    // a different original place. Matrix equality is insufficient.
                    let RawOp::Split { left_bits, .. } = &mut raw.operations[3] else {
                        panic!("updated parent prefix")
                    };
                    *left_bits = 0;
                }
            } else {
                let RawOp::Join { left, right, .. } = &mut raw.operations[5] else {
                    panic!("updated parent join")
                };
                std::mem::swap(left, right);
            }
            let wrong = kernel.accept_raw(raw).unwrap();
            assert_eq!(
                proposal.validate_source_steps(&wrong).unwrap_err().code(),
                "preservation"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_place_inverse_keeps_original_phase_axis() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let text = "unitary fn turn(q:Q<Bits<3>>)->Q<Bits<3>>{phase[1,3](excl q[1]);q}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{adjoint(turn)(q)}";
    let source = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let proposal = source
        .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap();
    let meaning = FiniteMeaning::phase(
        BasisType::Bits(3),
        (0..8)
            .map(|label| if label & 2 != 0 { 7 } else { 0 })
            .collect(),
    )
    .unwrap();
    proposal
        .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap();
    let accepted = kernel.accept(proposal.proposal()).unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn slices_keep_empty_views_and_scalar_phase_during_joint_access() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for calls in [
        "global_phase_eighth(ctrl q[0..3]);",
        "pair(ctrl q[0..3],ctrl q[1..1]);",
        "pair(ctrl q[1..1],ctrl q[0..3]);",
        "pair(ctrl q[0..1],ctrl q[2..3]);",
    ] {
        let helper = if calls.starts_with("pair") {
            "unitary fn pair[const A:Nat,const B:Nat](a:Q<Bits<A>>,b:Q<Bits<B>>)->(Q<Bits<A>>,Q<Bits<B>>){global_phase_eighth(ctrl a);global_phase_eighth(ctrl b);(a,b)}"
        } else {
            ""
        };
        let text = format!("{helper}pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{{{calls}q}}");
        // Explicit static arguments preserve the two exact selected widths.
        let text = if calls.starts_with("pair") {
            text.replace(
                "pair(ctrl",
                if calls.contains("q[0..1]") {
                    "pair[1,1](ctrl"
                } else if calls.starts_with("pair(ctrl q[1..1]") {
                    "pair[0,3](ctrl"
                } else {
                    "pair[3,0](ctrl"
                },
            )
        } else {
            text
        };
        let source = selected(&text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let proposal = source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let phase = if calls.starts_with("pair") { 2 } else { 1 };
        let meaning = FiniteMeaning::phase(BasisType::Bits(3), vec![phase; 8]).unwrap();
        proposal
            .check_finite_meaning(&kernel, &meaning, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
    }
    let text = "pub unitary fn main(q:Q<Bits<0>>)->Q<Bits<0>>{global_phase_eighth(ctrl q[0..0]);q}";
    let proposal = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
        .unwrap();
    proposal
        .check_finite_meaning(
            &kernel,
            &FiniteMeaning::phase(BasisType::Bits(0), vec![1]).unwrap(),
            &mut Budget::new(DEFAULT_EXACT_WORK),
        )
        .unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn closed_static_branches_and_empty_fold_thread_updated_carry() {
    let source = "use std::gate::x;
        pub unitary fn f[const rounds:Nat](q:Q<Bit>)->Q<Bit>{
            qfor static k in 0..rounds carry r=q {
                let u=if static k==0 {x(excl r);()} else {x(excl r);()};
                yield r;
            }
        }";
    let parsed = selected(source);
    let kernel = qleisli::interchange::hierarchical::Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native checker"),
        qleisli::edition::Edition::E2026,
    );
    let input = vec![[0.25, -0.5], [0.75, 0.125], [-0.25, 0.375], [0.5, -0.625]];
    for rounds in 0..=3 {
        let proposal = parsed
            .instantiate(
                "main::f",
                BTreeMap::from([("rounds".into(), rounds)]),
                BTreeMap::new(),
            )
            .unwrap()
            .elaborate()
            .unwrap()
            .lower()
            .unwrap();
        let accepted = kernel
            .check_against_native(proposal.payload(), proposal.comparison_request())
            .unwrap();
        let actual = accepted
            .execute_pure(
                &input,
                2,
                qleisli::interchange::hierarchical::execution::ExecutionLimits {
                    max_amplitudes: 16,
                    max_steps: 1000,
                },
            )
            .unwrap();
        assert_runtime_amplitudes(
            &actual.amplitudes,
            &(0..4)
                .map(|i| input[i ^ (rounds as usize % 2)])
                .collect::<Vec<_>>(),
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_control_retains_exact_scalar_phase_and_diagonal_meaning() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    for (text, basis, phases) in [
        (
            "pub unitary fn main(q:Q<Unit>)->Q<Unit>{global_phase_eighth(ctrl q);q}",
            BasisType::Unit,
            vec![1],
        ),
        (
            "use std::gate::z;pub unitary fn main(q:Q<Bit>)->Q<Bit>{z(ctrl q);q}",
            BasisType::Bit,
            vec![0, 4],
        ),
    ] {
        let source = selected(text)
            .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
        let proposal = source
            .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        let target = FiniteMeaning::phase(basis.clone(), phases.clone()).unwrap();
        proposal
            .check_finite_meaning(&kernel, &target, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap();
        // Unitarity or preservation of sectors does not erase exact phase.
        let wrong = FiniteMeaning::phase(basis, vec![0; phases.len()]).unwrap();
        assert_eq!(
            proposal
                .check_finite_meaning(&kernel, &wrong, &mut Budget::new(DEFAULT_EXACT_WORK))
                .unwrap_err()
                .code(),
            "contract"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_register_access_preserves_exact_axes_and_untouched_reference() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    // Every position at these small widths, including both empty end pieces
    // and the zero-width remainder at width one. These expected equations are
    // built from label bits, independently of either source or IR routing.
    for n in 1..=3 {
        for k in 0..n {
            for gate in ["", "x(excl b);", "z(ctrl b);"] {
                let text = format!(
                    "use std::gate::x; use std::gate::z;
                    pub unitary fn main(input:Q<(Bits<{n}>,Bit)>)->Q<(Bits<{n}>,Bit)>{{
                        let(q,r)=split(input);
                        let(b,rest)=take_bit[{n},{k}](q);{gate}
                        join(put_bit[{n},{k}](b,rest),r)
                    }}"
                );
                let source = selected(&text)
                    .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
                    .unwrap()
                    .elaborate()
                    .unwrap();
                let proposal = source
                    .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let basis = BasisType::Pair(Box::new(BasisType::Bits(n)), Box::new(BasisType::Bit));
                let required = if gate.starts_with('x') {
                    FiniteMeaning::permutation(
                        basis,
                        (0..1u16 << (n + 1)).map(|label| label ^ (1 << k)).collect(),
                    )
                    .unwrap()
                } else {
                    FiniteMeaning::phase(
                        basis,
                        (0..1u16 << (n + 1))
                            .map(|label| {
                                if gate.starts_with('z') && label & (1 << k) != 0 {
                                    4
                                } else {
                                    0
                                }
                            })
                            .collect(),
                    )
                    .unwrap()
                };
                proposal
                    .check_finite_meaning(&kernel, &required, &mut Budget::new(DEFAULT_EXACT_WORK))
                    .unwrap();
                let accepted = kernel.accept(proposal.proposal()).unwrap();
                proposal.validate_source_steps(&accepted).unwrap();
                // Six register repartitions plus two reference pack/unpack
                // operations; no physical SWAP or preparation/measurement.
                let raw = accepted.raw();
                assert_eq!(
                    raw.operations
                        .iter()
                        .filter(|op| matches!(
                            op,
                            qleisli::ir::RawOp::Split { .. } | qleisli::ir::RawOp::Join { .. }
                        ))
                        .count(),
                    8
                );
                // Derived X is H Z H; Z retains its exact phase action.
                // Count structural ownership boundaries separately from their
                // actual gate work. The complete native Meaning above remains
                // the independent all-input/phase/reference oracle.
                let pure = raw
                    .operations
                    .iter()
                    .filter(|op| {
                        matches!(
                            op,
                            qleisli::ir::RawOp::Gate { .. }
                                | qleisli::ir::RawOp::ApplyUnitary { .. }
                        )
                    })
                    .count();
                assert_eq!(pure == 0, gate.is_empty());
                assert!(raw.operations.iter().all(|op| matches!(
                    op,
                    qleisli::ir::RawOp::Split { .. }
                        | qleisli::ir::RawOp::Join { .. }
                        | qleisli::ir::RawOp::Gate { .. }
                        | qleisli::ir::RawOp::ApplyUnitary { .. }
                )));
                if gate.starts_with('z') {
                    let wrong =
                        FiniteMeaning::phase(required.signature().clone(), vec![0; 1 << (n + 1)])
                            .unwrap();
                    assert_eq!(
                        proposal
                            .check_finite_meaning(
                                &kernel,
                                &wrong,
                                &mut Budget::new(DEFAULT_EXACT_WORK)
                            )
                            .unwrap_err()
                            .code(),
                        "contract"
                    );
                }
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_register_replay_rejects_native_valid_wrong_partitions_and_axis_order() {
    use qleisli::ir::RawOp;
    let text = "
        pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{let(b,r)=take_bit[3,1](q);put_bit[3,1](b,r)}";
    let source = selected(text)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let proposal = source.lower_raw().unwrap();
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let accepted = kernel.accept(proposal.proposal()).unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
    for fault in 0..3 {
        let mut raw = accepted.raw().clone();
        if fault < 2 {
            let RawOp::Split { left_bits, .. } = &mut raw.operations[0] else {
                panic!("take prefix")
            };
            *left_bits = 0;
            if fault == 1 {
                // This paired mutation still denotes identity. Matching the
                // round-trip matrix alone cannot establish original places.
                let RawOp::Split { left_bits, .. } = &mut raw.operations[3] else {
                    panic!("put prefix")
                };
                *left_bits = 0;
            }
        } else {
            let RawOp::Join { left, right, .. } = &mut raw.operations[5] else {
                panic!("put final join")
            };
            std::mem::swap(left, right);
        }
        let wrong = kernel.accept_raw(raw).unwrap();
        assert_eq!(
            proposal.validate_source_steps(&wrong).unwrap_err().code(),
            "preservation"
        );
    }
    let bad = text.replace("put_bit[3,1](b,r)", "h(ctrl b);put_bit[3,1](b,r)");
    let source = selected(&bad)
        .instantiate("main::main", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let error = source
        .lower_raw_with_kernel(
            &kernel,
            &mut qleisli::contract::exact::Budget::new(qleisli::contract::DEFAULT_EXACT_WORK),
        )
        .unwrap_err();
    assert_eq!(error.code(), "contract");
    assert_eq!(&bad[error.span().start..error.span().end], "h(ctrl b)");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_generic_register_access_retains_original_static_bounds() {
    let text = "use std::gate::x;
        pub unitary fn main[const N:Nat,const K:Nat](q:Q<Bits<N>>)->Q<Bits<N>> requires K<N {
            let(b,r)=take_bit[N,K](q);x(excl b);put_bit[N,K](b,r)
        }";
    let original = selected(text);
    for (n, k) in [(1, 0), (3, 2)] {
        let source = original
            .instantiate(
                "main::main",
                BTreeMap::from([("N".into(), n), ("K".into(), k)]),
                BTreeMap::new(),
            )
            .unwrap()
            .elaborate()
            .unwrap();
        let proposal = source.lower_raw().unwrap();
        let accepted = Kernel::selected(qleisli::edition::Edition::E2026)
            .unwrap()
            .accept(proposal.proposal())
            .unwrap();
        proposal.validate_source_steps(&accepted).unwrap();
    }
    assert!(
        original
            .instantiate(
                "main::main",
                BTreeMap::from([("N".into(), 3), ("K".into(), 3)]),
                BTreeMap::new()
            )
            .is_err()
    );
    assert!(
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), text.replace(" requires K<N", ""))])
        )
        .is_err()
    );
    assert_eq!(original.source("main"), Some(text));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_register_access_keeps_zero_width_phase_and_inverse_axis() {
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, exact::Budget, meaning::FiniteMeaning};
    for (text, n, phases) in [
        ("
          pub unitary fn main(q:Q<Bits<1>>)->Q<Bits<1>>{let(b,r)=take_bit[1,0](q);global_phase_eighth(ctrl r);put_bit[1,0](b,r)}",
          1, vec![1;2]),
        ("
          unitary fn turn(q:Q<Bits<3>>)->Q<Bits<3>>{let(b,r)=take_bit[3,1](q);let b=phase[1,3](b);put_bit[3,1](b,r)}
          pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{adjoint(turn)(q)}",
          3, (0..8).map(|label| if label & 2 != 0 {7} else {0}).collect()),
    ] {
        let source = selected(text).instantiate("main::main", BTreeMap::new(), BTreeMap::new())
            .unwrap().elaborate().unwrap();
        let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
        let proposal = source.lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK)).unwrap();
        let target = FiniteMeaning::phase(BasisType::Bits(n), phases).unwrap();
        proposal.check_finite_meaning(&kernel, &target, &mut Budget::new(DEFAULT_EXACT_WORK)).unwrap();
    }
}
