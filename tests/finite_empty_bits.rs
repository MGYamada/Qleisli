//! Exact zero-register types through the ordinary finite compiler.
//! Native acceptance and requested finite equations do not prove source preservation.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;

use common::SourceRoot;
use qleisli::frontend::compile::{
    ErrorCode, check_project, check_project_report_with_kernel, compile_project,
    compile_project_with_kernel,
};
use qleisli::frontend::project::SourcePolicy;
use qleisli::interchange::native::Kernel;
use qleisli::ir::{Effect, RawOp};
use qleisli::sim::{SimulationLimits, run_closed};

fn report(source: &str) -> qleisli::frontend::compile::ProjectCheckReport {
    let root = SourceRoot::new(source);
    check_project_report_with_kernel(
        &root.0,
        SourcePolicy::Legacy,
        &Kernel::selected(qleisli::edition::Edition::E2026).unwrap(),
    )
    .unwrap_or_else(|error| panic!("{error:?}\n{source}"))
}

fn nested_equation_decisions(source: &str) {
    // A source with no local Meaning request still checks bundled contracts.
    let baseline = report("fn main()->Unit{()}");
    let checked = report(source);
    assert!(baseline.native_decisions().complete());
    assert!(checked.native_decisions().complete());
    assert_eq!(baseline.entry_request_checked(), Some(false));
    assert_eq!(checked.entry_request_checked(), Some(false));
    assert!(baseline.native_decisions().requests_checked() > 0);
    assert!(
        baseline.native_decisions().requests_checked() <= baseline.native_decisions().decisions()
    );
    assert_eq!(
        checked.concrete_bundled_roots(),
        baseline.concrete_bundled_roots()
    );
    // FunctionEvidence is a reachable dependency of an ordinarily checked
    // QIRF root. Its fresh native equation check adds no separate root request
    // beyond the common bundled baseline. Counts alone do not prove that
    // equation; the phase/type faults below check its independent boundary.
    assert_eq!(
        checked.native_decisions().requests_checked(),
        baseline.native_decisions().requests_checked()
    );
    assert!(
        checked.native_decisions().decisions()
            > checked.concrete_local_roots() + checked.concrete_bundled_roots()
    );
    // Bundled checks can themselves have nested decisions. The local equation
    // must add a surplus beyond both ordinary root counts and that baseline.
    let nested = |report: &qleisli::frontend::compile::ProjectCheckReport| {
        report
            .native_decisions()
            .decisions()
            .checked_sub(report.concrete_local_roots())
            .and_then(|count| count.checked_sub(report.concrete_bundled_roots()))
            .expect("every concrete root has its native decision")
    };
    assert!(nested(&checked) > nested(&baseline));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn unused_closed_empty_register_root_is_checked_without_polluting_a_bit_client() {
    let baseline = report("fn main()->Bit{1}");
    let extra = report(
        "pub unitary fn identity(q:Q<Bits<0>>)->Q<Bits<0>>{q}
         fn main()->Bit{1}",
    );
    assert_eq!(
        extra.concrete_local_roots(),
        baseline.concrete_local_roots() + 1
    );
    assert_eq!(
        extra.concrete_bundled_roots(),
        baseline.concrete_bundled_roots()
    );
    assert!(extra.concrete_bundled_roots() > 0);
    assert!(extra.native_decisions().complete());
    assert!(extra.native_decisions().decisions() > baseline.native_decisions().decisions());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn recursive_register_check_has_bounded_native_decision_growth_through_twelve_bits() {
    let original = include_str!(
        "fixtures/authoring_sessions/recursive-register-check-v030/attempt-01/main.qli"
    );
    let root = SourceRoot::new(original);
    root.write(
        "regs.qli",
        include_str!(
            "fixtures/authoring_sessions/recursive-register-check-v030/attempt-01/regs.qli"
        ),
    );
    root.write(
        "Qargo.toml",
        include_str!(
            "fixtures/authoring_sessions/recursive-register-check-v030/attempt-01/Qargo.toml"
        ),
    );
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let mut previous = None;
    for width in [0usize, 6, 11, 12] {
        root.write("main.qli", &original.replace("11", &width.to_string()));
        let report = check_project_report_with_kernel(&root.0, SourcePolicy::Legacy, &kernel)
            .unwrap_or_else(|error| panic!("{width} bits: {error:?}"));
        let native = report.native_decisions();
        assert!(native.complete());
        assert_eq!(report.concrete_local_roots(), 1);
        if let Some((previous_width, decisions)) = previous {
            // The reported recursion adds four new packets per bit. Allow
            // extra independent checks without permitting cubic revisits.
            assert!(
                native.decisions() <= decisions + 8 * (width - previous_width),
                "{width} bits: {} native decisions after {decisions} at {previous_width} bits",
                native.decisions(),
            );
        }
        previous = Some((width, native.decisions()));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn ordinary_empty_register_constructor_classical_calls_and_branch_results_keep_their_type() {
    let source = "
        classical fn empty_label()->Bits<0>{empty_bits()}
        unitary fn choose(c:Bit,x:Bits<0>)->Bits<0>{if c{x}else{empty_label()}}
        fn main()->(Bits<0>,Unit,Bit){(choose(1,empty_label()),(),1)}";
    let root = SourceRoot::new(source);
    let accepted = compile_project(&root.0).unwrap_or_else(|error| panic!("{error}"));
    assert!(accepted.raw().quantum_inputs.is_empty());
    assert!(accepted.raw().quantum_outputs.is_empty());
    assert_eq!(accepted.raw().classical_outputs.len(), 1);
    let distribution = run_closed(&accepted, SimulationLimits::default()).unwrap();
    assert_eq!(distribution.len(), 1);
    assert_eq!(distribution[&vec![true]], 1.0);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn normalized_zero_sizes_and_closed_static_helpers_remain_exact_empty_registers() {
    let checked = report(
        "static fn zero()->Nat{2-2}
         pub unitary fn arithmetic(q:Q<Bits<2-2>>)->Q<Bits<0>>{q}
         pub unitary fn helper(q:Q<Bits<zero()>>)->Q<Bits<0>>{q}
         fn main()->Unit{()}",
    );
    assert_eq!(checked.concrete_local_roots(), 3);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_empty_basis_meaning_and_phase_fault_use_the_actual_native_contract() {
    let prefix = "
        classical fn phase_labels(x:Bits<0>)->(Bit,(Bit,Bit)){(1,(0,0))}
        meaning Scalar:Bits<0> = phase_by(phase_labels);";
    let suffix = "unitary fn audited(q:Q<Bits<0>>)->Q<Bits<0>>{
            apply_contract(implementation,Scalar,q)
        }
        fn main()->Unit{()}";
    let correct = format!(
        "{prefix}
        unitary fn implementation(q:Q<Bits<0>>)->Q<Bits<0>>{{global_phase_eighth(q)}}
        {suffix}"
    );
    nested_equation_decisions(&correct);
    let erased = format!(
        "{prefix}
        unitary fn implementation(q:Q<Bits<0>>)->Q<Bits<0>>{{q}}
        {suffix}"
    );
    let root = SourceRoot::new(&erased);
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Contract, "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn empty_register_operation_formal_checks_its_actual_provider_and_exact_ports() {
    let source = "unitary fn identity(q:Q<Bits<0>>)->Q<Bits<0>>{q}
        unitary fn apply[const U:Op<Bits<0>>](q:Q<Bits<0>>)->Q<Bits<0>>
          requires Applicable(U){U(q)}
        unitary fn audited(q:Q<Bits<0>>)->Q<Bits<0>>{apply[identity](q)}
        fn main()->Unit{()}";
    nested_equation_decisions(source);
    let wrong = source.replace(
        "unitary fn identity(q:Q<Bits<0>>)->Q<Bits<0>>{q}",
        "unitary fn identity(q:Q<Unit>)->Q<Unit>{q}",
    );
    let root = SourceRoot::new(&wrong);
    assert_eq!(
        check_project(&root.0).unwrap_err().code,
        ErrorCode::TypeMismatch
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_zero_register_product_meaning_keeps_unit_nodes_and_axis_order() {
    nested_equation_decisions(
        "classical fn labels(x:(Bits<0>,(Bit,Unit)))->(Bits<0>,(Bit,Unit)){x}
         meaning Identity:(Bits<0>,(Bit,Unit))=permutation_by(labels);
         unitary fn identity(q:Q<(Bits<0>,(Bit,Unit))>)->Q<(Bits<0>,(Bit,Unit))>{q}
         unitary fn audited(q:Q<(Bits<0>,(Bit,Unit))>)->Q<(Bits<0>,(Bit,Unit))>{
             apply_contract(identity,Identity,q)
         }
         fn main()->Unit{()}",
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn zero_width_quantum_branch_phi_retains_an_owner_through_explicit_basis_maps() {
    let source = "
\x20\x20\x20\x20\x20\x20\x20\x20
        unitary fn choose(c:Bit,q:Q<Bits<0>>)->Q<Bits<0>>{
            if c{global_phase_eighth(q)}else{q}
        }
        fn main()->Unit{
            let q=basis unit(()) as () {empty_bits()};
            let q=choose(1,q);
            finish(basis q as _ {()})
        }";
    let root = SourceRoot::new(source);
    let accepted = compile_project(&root.0).unwrap_or_else(|error| panic!("{error}"));
    let phis = accepted
        .raw()
        .operations
        .iter()
        .find_map(|op| match op {
            RawOp::ClassicalBranch { quantum_phis, .. } => Some(quantum_phis),
            _ => None,
        })
        .expect("the original runtime branch remains present");
    assert_eq!(phis.len(), 1);
    assert!(phis[0].output_wires.is_empty());
    assert_ne!(phis[0].output, phis[0].then_token);
    assert_ne!(phis[0].output, phis[0].else_token);
    assert_eq!(accepted.raw().declared_effect, Effect::Unitary);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn controlled_empty_register_scalar_preserves_the_exact_relative_phase() {
    let source = "
\x20\x20\x20\x20\x20\x20\x20\x20
        classical fn labels(q:Bit)->(Bit,(Bit,Bit)){(q,(0,0))}
        meaning T:Bit=phase_by(labels);
        unitary fn scalar(q:Q<Bits<0>>)->Q<Bits<0>>{global_phase_eighth(q)}
        unitary fn gate(q:Q<Bit>)->Q<Bit>{
            let e=basis unit(()) as () {empty_bits()};
            let (q,e)=controlled(scalar)(q,e);
            finish(basis e as _ {()});
            q
        }
        unitary fn audited(q:Q<Bit>)->Q<Bit>{apply_contract(gate,T,q)}
        fn main()->Unit{()}";
    nested_equation_decisions(source);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn observing_empty_register_result_reaches_the_complete_instrument_schema() {
    let source = "
\x20\x20\x20\x20\x20\x20\x20\x20
\x20\x20\x20\x20\x20\x20\x20\x20
        observe fn actual(q:Q<Bits<0>>)->Bits<0>{discard(q);empty_bits()}
        observe fn reference(q:Q<Bits<0>>)->Bits<0>{discard(q);empty_bits()}
        observe fn main()->Bits<0>{
            let q=basis unit(()) as () {empty_bits()};
            apply_contract(actual,reference,q)
        }";
    let checked = report(source);
    assert!(checked.native_decisions().requests_checked() >= 2);
}

#[test]
fn zero_width_does_not_allow_type_coercions_owner_loss_or_duplicate_owners() {
    for (source, expected) in [
        (
            "
          unitary fn bad(q:Q<Bits<0>>)->Unit{finish(q)}",
            ErrorCode::TypeMismatch,
        ),
        (
            "unitary fn bad(q:Q<(Bits<0>,Bit)>)->Q<(Unit,Bit)>{q}",
            ErrorCode::TypeMismatch,
        ),
        (
            "unitary fn bad(q:Q<Bits<0>>)->Unit{()}",
            ErrorCode::Ownership,
        ),
        (
            "unitary fn bad(q:Q<Bits<0>>)->(Q<Bits<0>>,Q<Bits<0>>){(q,q)}",
            ErrorCode::Ownership,
        ),
        (
            "
          fn bad()->Bits<0>{empty_bits(())}",
            ErrorCode::Arity,
        ),
        (
            "
          classical fn bad()->Bits<0>{empty_bits(())}",
            ErrorCode::Arity,
        ),
    ] {
        let root = SourceRoot::new(source);
        let error = check_project(&root.0).unwrap_err();
        assert_eq!(error.code, expected, "{error}\n{source}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn nonzero_and_generic_register_declarations_reach_finite_checking() {
    // Uninstantiated generic bodies remain conditional common-checked families;
    // these declaration-only sources execute no selected concrete instance.
    for source in [
        "pub unitary fn f(q:Q<Bits<1>>)->Q<Bits<1>>{q}",
        "pub unitary fn f(q:Q<Bits<0+1>>)->Q<Bits<1>>{q}",
        "pub unitary fn f[const n:Nat](q:Q<Bits<n-n>>)->Q<Bits<0>>{q}",
        "pub unitary fn f[const A:Basis](q:Q<A>)->Q<A>{q}",
    ] {
        let root = SourceRoot::new(source);
        check_project(&root.0).unwrap_or_else(|error| panic!("{error}\n{source}"));
    }
}

#[test]
fn missing_native_checker_cannot_accept_a_newly_eligible_empty_register_root() {
    let root =
        SourceRoot::new("pub unitary fn identity(q:Q<Bits<0>>)->Q<Bits<0>>{q} fn main()->Unit{()}");
    let kernel = Kernel::new(
        root.0.join("absent-native-checker"),
        qleisli::edition::Edition::E2026,
    );
    let error = compile_project_with_kernel(&root.0, SourcePolicy::Legacy, &kernel).unwrap_err();
    assert_eq!(error.code, "project", "{error:?}");
}

fn decreasing_project(allocator: bool, count: usize) -> String {
    let source = if allocator {
        r#"use std::structure::empty;
isometry fn zeros[const n: Nat]() -> Q<Bits<n>> {
    if static n == 0 { empty() } else {
        put_bit[n, n - 1](init0(), zeros[n - 1]())
    }
}
observe fn main() -> Bit {
    let (b, rest) = take_bit[WIDTH, 0](zeros[WIDTH]());
    discard(rest);
    measure_z(b)
}"#
    } else {
        r#"unitary fn hs[const n: Nat](q: Q<Bit>) -> Q<Bit> {
    if static n == 0 { q } else { h(hs[n - 1](q)) }
}
observe fn main() -> Bit {
    measure_z(hs[WIDTH](init0()))
}"#
    };
    source.replace("WIDTH", &count.to_string())
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_do_not_accumulate_expression_depth() {
    for allocator in [true, false] {
        let counts: &[usize] = if allocator {
            &[14, 15, 56]
        } else {
            &[14, 15, 56, 256, 257]
        };
        for &count in counts {
            let checked = report(&decreasing_project(allocator, count));
            assert!(checked.native_decisions().complete());
            assert!(checked.native_decisions().decisions() > count);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn direct_self_calls_forward_a_checked_operation_with_independent_body_decisions() {
    let first = include_str!(
        "fixtures/authoring_sessions/forwarded-recursion-v033/attempt-01/op65/main.qli"
    );
    let mut counts = Vec::new();
    for n in [0, 7, 65, 100] {
        let source = first.replace("65, flip", &format!("{n}, flip"));
        let checked = report(&source);
        assert!(checked.native_decisions().complete());
        counts.push((n, checked.native_decisions().decisions()));
        let program = compile_project(&SourceRoot::new(&source).0).unwrap();
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert!(
            (actual[&vec![n % 2 == 1]] - 1.0).abs() < 1e-12,
            "{n}: {actual:?}"
        );
    }
    // The same provider is retained. Each further closed suffix gets
    // one additional native body check, including above depth 64.
    for pair in counts.windows(2) {
        let [(n, before), (m, after)] = pair else {
            unreachable!()
        };
        assert_eq!(after - before, m - n, "{counts:?}");
    }
    let failure =
        check_project(&SourceRoot::new(&first.replace("65, flip", "300, flip")).0).unwrap_err();
    assert_eq!(failure.code, ErrorCode::Limit, "{failure}");
    assert!(
        failure
            .message
            .contains("256 distinct operation specializations"),
        "{failure}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn suspended_operations_preserve_the_original_selection_context() {
    let source = include_str!(
        "fixtures/authoring_sessions/forwarded-controls-v033/attempt-01/qmatch/main.qli"
    );
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    let actual = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!(
        (actual[&vec![false, false]] - 1.0).abs() < 1e-12,
        "{actual:?}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn forwarded_calls_keep_providers_distinct_and_check_all_supplies() {
    let source = "unitary fn flip(q:Q<Bit>)->Q<Bit>{x(q)}
        unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        unitary fn rep[const n: Nat, const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires Applicable(U) {
            if static n == 0 { q } else { rep[n - 1, U](U(q)) }
        }
        observe fn main()->(Bit,Bit){
            (measure_z(rep[17, flip](init0())), measure_z(rep[17, idle](init0())))
        }";
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    let actual = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!(
        (actual[&vec![true, false]] - 1.0).abs() < 1e-12,
        "{actual:?}"
    );
    for (mutant, code) in [
        (source.replace("n - 1", "n"), ErrorCode::RecursiveCall),
        (source.replace("U(q)", "U(init0())"), ErrorCode::Ownership),
        (
            source
                .replace(
                    "idle(q:Q<Bit>)->Q<Bit>",
                    "idle(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>",
                )
                .replace("17, idle", "0, idle"),
            ErrorCode::TypeMismatch,
        ),
    ] {
        let failure = check_project(&SourceRoot::new(&mutant).0).unwrap_err();
        assert_eq!(failure.code, code, "{failure}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_keep_sibling_scopes_order_and_return_checks() {
    let source = r#"
unitary fn restore(q:Q<Bit>) -> Q<Bit> { h(h(q)) }
unitary fn nested[const n:Nat](q:Q<Bit>) -> Q<Bit> {
    if static n == 0 { q } else {
        let q = nested[n - 1](q);
        restore(x(q))
    }
}
observe fn main() -> Bit {
    measure_z(nested[24](nested[25](init0())))
}"#;
    let root = SourceRoot::new(source);
    let program = compile_project(&root.0).unwrap();
    assert_eq!(
        program
            .raw()
            .operations
            .iter()
            .filter(|op| matches!(op, RawOp::Gate { .. }))
            .count(),
        4 * 49
    );
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!((distribution[&vec![true]] - 1.0).abs() < 1e-10);
    for (mutant, code) in [
        (
            "unitary fn a(q:Q<Bit>)->Q<Bit>{b(q)} unitary fn b(q:Q<Bit>)->Q<Bit>{a(q)}".to_string(),
            ErrorCode::RecursiveCall,
        ),
        (source.replace("n - 1", "n"), ErrorCode::RecursiveCall),
        (source.replace("x(q)", "x(init0())"), ErrorCode::Ownership),
        (
            format!(
                "use std::state::reset;\n{}",
                source.replace("h(h(q))", "reset(q)")
            ),
            ErrorCode::Effect,
        ),
    ] {
        let error = check_project(&SourceRoot::new(&mutant).0).unwrap_err();
        assert_eq!(error.code, code, "{error}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_keep_project_work_limits_and_locate_the_outer_call() {
    // Both requests exhaust work during descent, before producing large roots.
    for (allocator, call) in [(false, "hs[2048]"), (true, "zeros[2048]")] {
        let source = decreasing_project(allocator, 2048);
        let root = SourceRoot::new(&source);
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("check")
            .arg(&root.0)
            .arg("--format=json")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("\"code\":\"limit\""), "{text}");
        assert!(
            text.contains("project-wide work limit of 1000000"),
            "{text}"
        );
        let note = format!(
            "\"related\":[{{\"message\":\"recursive expansion started at this call\",\"location\":{{\"path\":\"main.qli\",\"start\":{}",
            source.rfind(call).unwrap()
        );
        assert!(text.contains(&note), "{text}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_resume_boolean_operands_in_order() {
    for body in [
        "not (flips[n - 1](b))",
        "1 xor (flips[n - 1](b) and 1)",
        "if flips[n - 1](b) { 0 } else { 1 }",
        "not Wrapped { value: flips[n - 1](b) }.value",
    ] {
        let source = format!(
            "struct Wrapped {{ value: Bit }}
             unitary fn flips[const n: Nat](b: Bit) -> Bit {{
                if static n == 0 {{ b }} else {{ {body} }}
             }}
             observe fn main() -> Bit {{ flips[25](0) }}"
        );
        let root = SourceRoot::new(&source);
        let program = compile_project(&root.0).unwrap();
        let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(distribution[&vec![true]], 1.0);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_keep_caller_registers_out_of_standalone_branch_roots() {
    for selected in ["if 1 { h(q) } else { q }", "choose(q)"] {
        let source = format!(
            "unitary fn choose(q: Q<Bit>) -> Q<Bit> {{ if 1 {{ h(q) }} else {{ q }} }}
             unitary fn a[const n: Nat](q: Q<Bit>) -> Q<Bit> {{
                if static n == 0 {{ {selected} }} else {{ a[n - 1](q) }}
             }}
             observe fn main() -> (Bit, Bit) {{
                let s = init0();
                let q = a[1](init0());
                (measure_z(s), measure_z(q))
             }}"
        );
        let root = SourceRoot::new(&source);
        let program = compile_project(&root.0).unwrap();
        let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
        for bit in [false, true] {
            assert!((distribution[&vec![false, bit]] - 0.5).abs() < 1e-10);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn decreasing_calls_resume_the_original_fold_and_index() {
    for fold in [
        "qfor static k in 0..1 carry r=q {
            let r=a[n - 1](r);
            yield if static k == 0 { r } else { h(r) };
        }",
        "qfor static k in 0..1 carry r=a[n - 1](q) { yield r; }",
    ] {
        let source = format!(
            "unitary fn a[const n: Nat](q: Q<Bit>) -> Q<Bit> {{
                if static n == 0 {{ q }} else {{ h({fold}) }}
             }}
             observe fn main() -> Bit {{ measure_z(a[24](init0())) }}"
        );
        let root = SourceRoot::new(&source);
        let program = compile_project(&root.0).unwrap();
        let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
        assert!((distribution[&vec![false]] - 1.0).abs() < 1e-10);
    }
}
