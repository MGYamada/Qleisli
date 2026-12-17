//! Rechecking must bind the original subject to the retained execution data.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::contract::BasisType;
use crate::ir::{Effect, RawOp, SingleGate, WireId};

const ARTIFACT: &[u8] =
    include_bytes!("../../../tests/fixtures/verification_v022/finite/t.v2.qirf");
const REQUEST: &[u8] = br#"{"format":"qleisli.request","version":1,"signature":{"tag":"bit"},"meaning":{"tag":"phase8","table":[0,1]},"source_snapshot":null}"#;

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn recheck_retains_original_request_interface_and_graph_allocations() {
    let (kernel, log) = Kernel::selected(Edition::E2026).unwrap().recording();
    let original = kernel
        .check(ARTIFACT, Some(REQUEST))
        .unwrap()
        .into_program();
    let checked = kernel.check_program(&original).unwrap();
    let rebound = checked.program();
    assert_eq!(checked.artifact(), original.artifact());
    assert_eq!(checked.request(), Some(REQUEST));
    assert!(checked.imported().request_checked);
    assert_eq!(rebound.root_interface(), original.root_interface());
    assert_eq!(rebound.derived_effect(), original.derived_effect());
    assert_eq!(rebound.output_ports(), original.output_ports());
    assert_eq!(
        rebound.execution_view_description().unwrap(),
        original.execution_view_description().unwrap(),
    );
    assert!(Arc::ptr_eq(&rebound.decoded, &original.decoded));
    assert!(Arc::ptr_eq(
        &rebound.decoded.programs[rebound.decoded.root],
        &original.decoded.programs[original.decoded.root],
    ));
    assert!(!Arc::ptr_eq(&rebound.native, &original.native));
    assert!(!Arc::ptr_eq(
        &rebound.native.subject,
        &original.native.subject,
    ));
    assert_eq!(rebound.native.mode(), "--qirf-native");
    assert_eq!(
        rebound.native.context.scope(),
        crate::interchange::native_packet::Scope::Execution,
    );
    assert_eq!(log.summary().decisions(), 2);
    assert_eq!(log.summary().requests_checked(), 2);
    assert!(log.summary().complete());

    // An old accepted handle cannot replace a new invocation of this checker.
    let missing = Kernel::new("/missing-explicit-recheck-kernel", Edition::E2026);
    assert_eq!(missing.check_program(&original).unwrap_err().code, "io");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn recheck_uses_the_original_coefficient_domain() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let restricted = kernel
        .clone()
        .with_coefficient_paradigm(CoefficientParadigm::R3);
    let original = restricted
        .check(ARTIFACT, Some(REQUEST))
        .unwrap()
        .into_program();
    let rebound = kernel.check_program(&original).unwrap();
    assert_eq!(
        rebound.program().coefficient_paradigm(),
        Some(CoefficientParadigm::R3)
    );
    let wide = kernel.with_coefficient_paradigm(CoefficientParadigm::RInfinity);
    assert_eq!(
        wide.check_program(&original).unwrap_err().code,
        "coefficient_domain"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn finite_inclusion_rechecks_the_live_source_and_keeps_its_exact_view() {
    use crate::frontend::project::Project;
    use crate::interchange::verification_trace;

    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/finite-coefficient-inclusion-v031/attempt-01");
    let (kernel, log) = Kernel::selected(Edition::E2026).unwrap().recording();
    let r3 = kernel
        .clone()
        .with_coefficient_paradigm(CoefficientParadigm::R3);
    let phase = Project::load(&source)
        .unwrap()
        .compile_with_kernel(&r3)
        .unwrap();
    let phase = r3
        .check(phase.portable_artifact().unwrap(), None)
        .unwrap()
        .into_program();
    let with_request = kernel
        .check_finite_in_paradigm(ARTIFACT, Some(REQUEST), CoefficientParadigm::R3)
        .unwrap()
        .into_program();
    for source in [&phase, &with_request] {
        assert_eq!(source.coefficient_paradigm(), Some(CoefficientParadigm::R3));
        assert_eq!(source.coefficient_inclusion_source(), None);
        let previous = log.summary().decisions();
        let (result, trace) = verification_trace::capture(|| kernel.check_r3_inclusion(source));
        let included = result.unwrap().into_program();
        assert_eq!(log.summary().decisions(), previous + 1);
        assert_eq!(trace.requests.len(), 1);
        assert_eq!(trace.requests[0].obligation, "--qirf-native+R_3-inclusion");
        assert_eq!(trace.requests[0].scope, Some("execution"));
        assert_eq!(included.artifact(), source.artifact());
        assert_eq!(included.request(), source.request());
        assert!(Arc::ptr_eq(&included.decoded, &source.decoded));
        assert_eq!(
            included.coefficient_paradigm(),
            Some(CoefficientParadigm::RInfinity)
        );
        assert_eq!(
            included.coefficient_inclusion_source(),
            Some(CoefficientParadigm::R3)
        );
        let (result, trace) = verification_trace::capture(|| kernel.check_program(&included));
        let repeated = result.unwrap().into_program();
        assert_eq!(
            repeated.coefficient_inclusion_source(),
            Some(CoefficientParadigm::R3)
        );
        assert_eq!(trace.requests[0].obligation, "--qirf-native+R_3-inclusion");
        assert_eq!(
            kernel.check_r3_inclusion(&repeated).unwrap_err().code,
            "coefficient_domain"
        );
        assert_eq!(
            r3.check_r3_inclusion(source).unwrap_err().code,
            "coefficient_domain"
        );
        let mut changed = source.clone();
        changed.derived_effect = Effect::Isometry;
        let error = kernel.check_r3_inclusion(&changed).unwrap_err();
        assert_eq!(error.code, "decoded_view");
        assert_eq!(error.message, runtime::REJECTION_MESSAGE);
        let absent = Kernel::new("/missing-finite-inclusion-kernel", Edition::E2026);
        assert_eq!(absent.check_r3_inclusion(source).unwrap_err().code, "io");
    }
    let unchecked_domain = kernel.check(ARTIFACT, None).unwrap().into_program();
    assert_eq!(
        kernel
            .check_r3_inclusion(&unchecked_domain)
            .unwrap_err()
            .code,
        "coefficient_domain"
    );

    let direct = kernel
        .clone()
        .with_coefficient_paradigm(CoefficientParadigm::RInfinity)
        .check(ARTIFACT, Some(REQUEST))
        .unwrap()
        .into_program();
    assert_eq!(direct.coefficient_inclusion_source(), None);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn finite_inclusion_rechecks_the_original_caller_and_nonempty_aliases() {
    use crate::interchange::{json, verification_trace};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let restricted = kernel
        .clone()
        .with_coefficient_paradigm(CoefficientParadigm::R3);
    let rows = json::parse(include_bytes!(
        "../../../tests/fixtures/verification_v030/execution-view-binding/caller-alias-recipes.json"
    ))
    .unwrap();
    let recipe = rows
        .array()
        .unwrap()
        .iter()
        .find(|row| {
            row.field("name").unwrap().text().unwrap()
                == "equal-parent-snapshots-distinct-child-arcs"
        })
        .unwrap();
    let artifact = json::encode(recipe.field("artifact").unwrap()).unwrap();
    let decoded = restricted.check(&artifact, None).unwrap().into_program();
    let source = restricted
        .check_raw(decoded.raw(), decoded.root_interface(), Version::V2, None)
        .unwrap()
        .into_program();
    let caller = source.caller.as_ref().unwrap();
    assert!(!caller.indices.is_empty());
    assert_eq!(source.native.context.scope(), Scope::Caller);
    let (result, original) = verification_trace::capture(|| kernel.check_program(&source));
    assert!(Arc::ptr_eq(
        result.unwrap().program().caller.as_ref().unwrap(),
        caller
    ));
    assert_eq!(original.requests.len(), 1);
    assert_eq!(original.requests[0].scope, Some("caller"));
    assert_eq!(original.requests[0].obligation, "--qirf-native+R_3");

    let (result, execution) =
        verification_trace::capture(|| kernel.check_program_execution(&source));
    let executed = result.unwrap().into_program();
    assert!(executed.has_raw_execution_check());
    assert!(executed.caller.is_none());
    assert!(Arc::ptr_eq(&executed.decoded, &source.decoded));
    assert_eq!(executed.artifact(), source.artifact());
    assert_eq!(executed.request(), source.request());
    assert_eq!(execution.requests.len(), 1);
    assert_eq!(execution.requests[0].scope, Some("execution"));
    assert_eq!(execution.requests[0].obligation, "--qirf-native+R_3");
    assert!(kernel.check_program(&executed).is_ok());
    let mut changed_execution = source.clone();
    changed_execution.derived_effect = Effect::Isometry;
    assert_eq!(
        kernel
            .check_program_execution(&changed_execution)
            .unwrap_err()
            .code,
        "decoded_view"
    );

    let (result, trace) = verification_trace::capture(|| kernel.check_r3_inclusion(&source));
    let included = result.unwrap().into_program();
    assert_eq!(trace.requests.len(), 1);
    assert_eq!(trace.requests[0].obligation, "--qirf-native+R_3-inclusion");
    assert_eq!(trace.requests[0].scope, Some("caller"));
    assert_eq!(included.native.context.scope(), Scope::Caller);
    assert_eq!(included.artifact(), source.artifact());
    assert_eq!(
        included.coefficient_paradigm(),
        Some(CoefficientParadigm::RInfinity)
    );
    assert_eq!(
        included.coefficient_inclusion_source(),
        Some(CoefficientParadigm::R3)
    );
    assert!(Arc::ptr_eq(included.caller.as_ref().unwrap(), caller));
    assert!(Arc::ptr_eq(&included.decoded, &source.decoded));
    let (result, repeated) = verification_trace::capture(|| kernel.check_program(&included));
    assert!(Arc::ptr_eq(
        result.unwrap().program().caller.as_ref().unwrap(),
        caller
    ));
    assert_eq!(repeated.requests.len(), 1);
    assert_eq!(repeated.requests[0].scope, Some("caller"));
    assert_eq!(repeated.requests[0].identity, trace.requests[0].identity);
    assert_eq!(
        repeated.requests[0].obligation,
        "--qirf-native+R_3-inclusion"
    );

    let mut stale = source.clone();
    let mut changed = caller.bytes.clone();
    *changed.last_mut().unwrap() ^= 1;
    stale.caller = Some(Arc::new(Caller {
        bytes: changed,
        indices: caller.indices.clone(),
    }));
    let (result, trace) = verification_trace::capture(|| kernel.check_r3_inclusion(&stale));
    assert_eq!(result.unwrap_err().code, "decoded_view");
    assert_eq!(trace.requests[0].scope, Some("caller"));
    stale.caller = None;
    let (result, trace) = verification_trace::capture(|| kernel.check_r3_inclusion(&stale));
    assert_eq!(result.unwrap_err().code, "format");
    assert!(trace.requests.is_empty());

    let requested = restricted
        .check(ARTIFACT, Some(REQUEST))
        .unwrap()
        .into_program();
    let requested = restricted
        .check_raw(
            requested.raw(),
            requested.root_interface(),
            Version::V2,
            Some(REQUEST),
        )
        .unwrap()
        .into_program();
    let executed = kernel.check_program_execution(&requested).unwrap();
    assert_eq!(executed.request(), Some(REQUEST));
    assert!(executed.imported().request_checked);
    assert!(executed.program().has_raw_execution_check());
    let included = kernel.check_r3_inclusion(&requested).unwrap();
    assert_eq!(included.request(), Some(REQUEST));
    assert!(included.imported().request_checked);
    assert_eq!(included.program().native.context.scope(), Scope::Caller);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn recheck_rejects_divergent_retained_graph_and_metadata() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    for mutation in 0..4 {
        let mut original = kernel
            .check(ARTIFACT, Some(REQUEST))
            .unwrap()
            .into_program();
        match mutation {
            0 => {
                let graph = Arc::get_mut(&mut original.decoded).unwrap();
                let root = Arc::make_mut(&mut graph.programs[graph.root]);
                let RawOp::Gate { gate, .. } = &mut root.operations[0] else {
                    panic!("the recheck fixture must retain its gate")
                };
                assert_eq!(*gate, SingleGate::T);
                // Z is valid Raw too. Raw-only reserialization therefore
                // misses its disagreement with the retained original T bytes.
                *gate = SingleGate::Z;
            }
            1 => original.derived_effect = Effect::Observe,
            2 => {
                // Equal physical widths do not identify the original type tree.
                original.interface = Some(RootInterface {
                    input: BasisType::Bits(1),
                    output: BasisType::Bits(1),
                });
            }
            _ => original.output_ports[0].wires[0] = WireId(8),
        }
        // These unchanged original bytes/request remain independently valid.
        kernel
            .inspect(original.artifact(), original.request())
            .unwrap();
        assert_eq!(
            kernel.check_program(&original).unwrap_err().code,
            "decoded_view",
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn finite_contract_recheck_keeps_unitary_and_rectangular_requests() {
    use crate::contract::exact::{Budget, Exact, Matrix};
    use crate::contract::meaning::FiniteMeaning;
    use crate::frontend::compile::ParsedProgram;
    use crate::interchange::{finite_leaf, pure_leaf, verification_trace};

    let (kernel, log) = Kernel::selected(Edition::E2026).unwrap().recording();
    let r3 = kernel
        .clone()
        .with_coefficient_paradigm(CoefficientParadigm::R3);
    let raw = r3.check(ARTIFACT, None).unwrap().into_program();
    let boundary = finite_leaf::UnitaryBoundary::new(
        BasisType::Bit,
        raw.raw().quantum_inputs[0].clone(),
        raw.output_ports()[0].clone(),
    )
    .unwrap();
    let mut budget = Budget::new(crate::contract::DEFAULT_EXACT_WORK);
    let meaning = FiniteMeaning::phase(BasisType::Bit, vec![0, 1])
        .unwrap()
        .matrix(&mut budget)
        .unwrap();
    let (unitary, unitary_trace) = verification_trace::capture(|| {
        finite_leaf::check_with_kernel(&r3, ARTIFACT, &boundary, &meaning, &mut budget)
    });
    let unitary = unitary.unwrap();
    let wrong_unitary = LeafRequest::Unitary(boundary, Arc::new(Matrix::identity(2).unwrap()));

    let source = include_str!(
        "../../../tests/fixtures/authoring_sessions/finite-coefficient-inclusion-v031/attempt-03/main.qli"
    );
    let compiled = ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into())
        .unwrap()
        .instantiate("main::prepare", Default::default(), Default::default())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw()
        .unwrap();
    let raw = r3.check(compiled.payload(), None).unwrap().into_program();
    let subject = Proposal::from_raw(
        raw.raw(),
        Some(&RootInterface {
            input: BasisType::Unit,
            output: BasisType::Bit,
        }),
        Version::V2,
        None,
    )
    .unwrap();
    let boundary = pure_leaf::PureBoundary::new(
        BasisType::Unit,
        BasisType::Bit,
        raw.raw().quantum_inputs[0].clone(),
        raw.output_ports()[0].clone(),
    )
    .unwrap();
    let meaning = Matrix::new(2, 1, vec![Exact::one(), Exact::zero()]).unwrap();
    let (pure, pure_trace) = verification_trace::capture(|| {
        pure_leaf::check_with_kernel(&r3, subject.artifact(), &boundary, &meaning, &mut budget)
    });
    let pure = pure.unwrap();
    let wrong_pure = Matrix::new(2, 1, vec![Exact::zero(), Exact::one()]).unwrap();
    let wrong_pure = LeafRequest::Pure(boundary, Arc::new(wrong_pure));

    for (source, initial, wrong) in [
        (unitary.program(), unitary_trace, wrong_unitary),
        (pure.program(), pure_trace, wrong_pure),
    ] {
        assert_eq!(source.native.mode(), "--qirf-contract");
        assert!(source.request().is_some());
        let RetainedRequest::Leaf(leaf) = &source.retained_request else {
            panic!("expected the retained leaf request");
        };
        let before = log.summary();
        let (rechecked, recheck_trace) =
            verification_trace::capture(|| kernel.check_program(source));
        let rechecked = rechecked.unwrap().into_program();
        assert_eq!(recheck_trace.requests.len(), 1);
        assert_eq!(
            recheck_trace.requests[0].identity,
            initial.requests[0].identity
        );
        assert_eq!(
            rechecked.coefficient_paradigm(),
            Some(CoefficientParadigm::R3)
        );

        let (included, inclusion_trace) =
            verification_trace::capture(|| kernel.check_r3_inclusion(source));
        let included = included.unwrap().into_program();
        assert_eq!(inclusion_trace.requests.len(), 1);
        assert_eq!(
            inclusion_trace.requests[0].obligation,
            "--qirf-contract+R_3-inclusion"
        );
        assert_eq!(inclusion_trace.requests[0].scope, Some("execution"));
        assert_eq!(
            included.coefficient_paradigm(),
            Some(CoefficientParadigm::RInfinity)
        );
        assert_eq!(
            included.coefficient_inclusion_source(),
            Some(CoefficientParadigm::R3)
        );
        let (repeated, repeat_trace) =
            verification_trace::capture(|| kernel.check_program(&included));
        assert_eq!(repeat_trace.requests.len(), 1);
        assert_eq!(
            repeat_trace.requests[0].identity,
            inclusion_trace.requests[0].identity
        );
        for accepted in [rechecked, included, repeated.unwrap().into_program()] {
            assert_eq!(accepted.artifact(), source.artifact());
            assert_eq!(accepted.request(), source.request());
            assert!(Arc::ptr_eq(&accepted.decoded, &source.decoded));
            let RetainedRequest::Leaf(rechecked) = &accepted.retained_request else {
                panic!("recheck lost the retained leaf request");
            };
            assert!(Arc::ptr_eq(rechecked, leaf));
            assert!(!Arc::ptr_eq(&accepted.native, &source.native));
        }
        assert_eq!(
            log.summary().requests_checked(),
            before.requests_checked() + 3
        );

        let mut changed = source.clone();
        changed.retained_request = RetainedRequest::Leaf(Arc::new(wrong));
        let (rejected, trace) = verification_trace::capture(|| kernel.check_r3_inclusion(&changed));
        assert_eq!(rejected.unwrap_err().code, "decoded_view");
        assert_eq!(trace.requests.len(), 1);
        assert_eq!(
            trace.requests[0].obligation,
            "--qirf-contract+R_3-inclusion"
        );
        changed.retained_request = source.retained_request.clone();
        changed.derived_effect = Effect::Observe;
        assert_eq!(
            kernel.check_program(&changed).unwrap_err().code,
            "decoded_view"
        );
        changed.retained_request = RetainedRequest::None;
        let (rejected, trace) = verification_trace::capture(|| kernel.check_program(&changed));
        assert_eq!(rejected.unwrap_err().code, "format");
        assert!(trace.requests.is_empty());
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn finite_conversion_binds_relative_and_global_phase_to_the_original_view() {
    use crate::frontend::compile::ParsedProgram;

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let proposal = |text: &str| {
        ParsedProgram::parse(Edition::E2026, [("main".into(), text.into())].into())
            .unwrap()
            .instantiate("main::route", Default::default(), Default::default())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower_raw()
            .unwrap()
    };
    let identity = proposal(include_str!(
        "../../../tests/fixtures/authoring_sessions/finite-conversion-v031/attempt-02/main.qli"
    ));
    kernel.check(identity.payload(), None).unwrap();
    for source in [
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-conversion-v031/attempt-01/main.qli"
        ),
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-conversion-v031/attempt-03/main.qli"
        ),
    ] {
        let source = proposal(source);
        let before = kernel.check(source.payload(), None).unwrap();
        let error = kernel
            .check_against_finite_view(before.program(), identity.payload())
            .unwrap_err();
        assert_eq!(error.code, "decoded_view");
        assert_eq!(error.message, runtime::REJECTION_MESSAGE);

        let view = before.program().execution_view_description().unwrap();
        let legacy = kernel
            .convert(before.artifact(), Version::V1, None)
            .unwrap();
        let current = kernel
            .convert(legacy.artifact(), Version::V2, None)
            .unwrap();
        for output in [legacy, current] {
            assert_eq!(output.program().execution_view_description().unwrap(), view);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_pure_replacement_rechecks_both_originals_and_preserves_global_phase() {
    use crate::contract::meaning::FiniteMeaning;
    use crate::frontend::compile::ParsedProgram;
    use crate::interchange::{pure_leaf::PureBoundary, verification_trace};

    let sources = [
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-exact-replacement-v031/attempt-01/original.qli"
        ),
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-exact-replacement-v031/attempt-02/replacement.qli"
        ),
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-exact-replacement-v031/attempt-01/identity.qli"
        ),
        include_str!(
            "../../../tests/fixtures/authoring_sessions/finite-exact-replacement-v031/attempt-01/shifted.qli"
        ),
    ];
    let proposals = sources.map(|text| {
        ParsedProgram::parse(Edition::E2026, [("main".into(), text.into())].into())
            .unwrap()
            .instantiate("main::route", Default::default(), Default::default())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower_raw()
            .unwrap()
    });
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let boundary = |program: &AcceptedProgram| {
        let interface = program.root_interface().unwrap();
        let [input] = &program.raw().quantum_inputs[..] else {
            panic!("expected one input")
        };
        let [output] = program.output_ports() else {
            panic!("expected one output")
        };
        PureBoundary::new(
            interface.input.clone(),
            interface.output.clone(),
            input.clone(),
            output.clone(),
        )
        .unwrap()
    };
    let budget = || crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK);
    let operator = FiniteMeaning::phase(BasisType::Bit, vec![0, 2])
        .unwrap()
        .matrix(&mut budget())
        .unwrap();
    for paradigm in [CoefficientParadigm::R3, CoefficientParadigm::RInfinity] {
        let selected = kernel.clone().with_coefficient_paradigm(paradigm);
        let programs = proposals
            .each_ref()
            .map(|proposal| selected.accept(proposal.proposal()).unwrap());
        let [source, target, identity, shifted] = programs;
        assert_ne!(source.raw(), target.raw());
        let source_boundary = boundary(&source);
        let target_boundary = boundary(&target);
        let (result, trace) = verification_trace::capture(|| {
            kernel.check_pure_replacement(
                &source,
                target.artifact(),
                &source_boundary,
                &target_boundary,
                &operator,
                &mut budget(),
            )
        });
        let verified = result.unwrap();
        assert_eq!(verified.source().payload(), source.artifact());
        assert_eq!(verified.output().payload(), target.artifact());
        assert_eq!(verified.output().program().raw(), target.raw());
        assert_eq!(
            verified.source().program().coefficient_paradigm(),
            Some(paradigm)
        );
        assert_eq!(
            verified.output().program().coefficient_paradigm(),
            Some(paradigm)
        );
        assert_eq!(trace.requests.len(), 2);
        for request in &trace.requests {
            assert_eq!(
                request.obligation,
                format!("--qirf-contract+{}", paradigm.as_str())
            );
            assert_eq!(request.scope, Some("execution"));
            assert!(request.subject.is_some());
            assert_eq!(request.decision, "accepted");
        }
        assert_ne!(trace.requests[0].identity, trace.requests[1].identity);
        kernel
            .check_pure_replacement(
                verified.output().program(),
                source.artifact(),
                &target_boundary,
                &source_boundary,
                &operator,
                &mut budget(),
            )
            .unwrap();

        for wrong in [&identity, &shifted] {
            let error = kernel
                .check_pure_replacement(
                    &source,
                    wrong.artifact(),
                    &source_boundary,
                    &boundary(wrong),
                    &operator,
                    &mut budget(),
                )
                .unwrap_err();
            assert_eq!(error.code, "contract");
            assert_eq!(error.message, runtime::REJECTION_MESSAGE);
        }

        let mut altered = source.clone();
        altered.derived_effect = Effect::Isometry;
        let error = kernel
            .check_pure_replacement(
                &altered,
                target.artifact(),
                &source_boundary,
                &target_boundary,
                &operator,
                &mut budget(),
            )
            .unwrap_err();
        assert_eq!(error.code, "decoded_view");
        assert_eq!(error.message, runtime::REJECTION_MESSAGE);
    }
}

// The root reaches each distinct evidence entry, which in turn uses the
// same zero-step implementation and specification. This exercises staging
// before opening a checker process.
fn repeated_identity_subject(width: usize, count: usize, source: Option<&str>) -> Arc<Subject> {
    let wires = (0..width).collect::<Vec<_>>();
    let steps = (0..count)
        .map(|i| format!(r#"{{"action":{{"adjoint":false,"evidence":{i},"indices":{wires:?},"tag":"contract"}},"controls":[]}}"#))
        .collect::<Vec<_>>()
        .join(",");
    let (sources, rows) = match source {
        Some(text) => (format!(r#"[{{"path":"m","text":"// {text}\n"}}]"#), "[0]"),
        None => (String::from("[]"), "[]"),
    };
    let signature = if width == 1 {
        r#"{"tag":"bit"}"#.to_string()
    } else {
        format!(r#"{{"tag":"bits","width":{width}}}"#)
    };
    let entry = format!(
        r#"{{"identity":{{"implementation":"m::a","sources":{rows},"specification":"m::b"}},
        "implementation":1,"signature":{signature},"specification":1,"tag":"circuit"}}"#
    );
    let evidence = vec![entry; count].join(",");
    let artifact = format!(
        r#"{{
        "format":"qleisli.finite-ir","version":2,"profile":"finite-meaning-v1",
        "root":0,"root_interface":null,"evidence":[{evidence}],"sources":{sources},
        "programs":[
            {{"classical_inputs":[],"classical_outputs":[],"declared_effect":"observe",
              "operations":[{{"output":0,"tag":"pack_unit"}},
                {{"input":0,"output":1,"output_wires":{wires:?},"table":[0],"tag":"lift_basis"}},
                {{"input":1,"output":2,"steps":[{steps}],"tag":"apply_unitary"}},
                {{"input":2,"tag":"discard"}}],"quantum_inputs":[],"quantum_outputs":[]}},
            {{"classical_inputs":[],"classical_outputs":[],"declared_effect":"unitary",
              "operations":[],"quantum_inputs":[{{"shape":{{"bits":{width}}},"token":0,"wires":{wires:?}}}],
              "quantum_outputs":[0]}}
        ]}}"#
    );
    Arc::new(Subject {
        edition: Edition::E2026,
        artifact: artifact.into_bytes().into(),
        request: None,
        checker: PathBuf::from("staging-only"),
        decisions: None,
        finite_selection: None,
        exact_work_limit: crate::contract::DEFAULT_EXACT_WORK,
    })
}

#[test]
fn protected_evidence_bits_are_checked_before_staging_reads_them() {
    use crate::interchange::json::{self, Value};

    fn stage(table: &str, usage: &str) -> Result<Prepared> {
        let mut subject = repeated_identity_subject(1, 1, None);
        let mut graph = json::parse(subject.artifact()).unwrap();
        let Value::Object(fields) = &mut graph else {
            unreachable!()
        };
        let Some(Value::Array(programs)) = fields.get_mut("programs") else {
            unreachable!()
        };
        let Value::Object(helper) = &mut programs[1] else {
            unreachable!()
        };
        let operations = format!(
            r#"[{{"tag":"compute_use_uncompute","source":0,"source_out":1,
            "targets":[],"ancilla_wires":[1],"function":{table},"use_ops":[{usage}]}}]"#
        );
        helper.insert(
            "operations".into(),
            json::parse(operations.as_bytes()).unwrap(),
        );
        helper.insert(
            "quantum_outputs".into(),
            Value::Array(vec![Value::Number(1)]),
        );
        Arc::get_mut(&mut subject).unwrap().artifact = json::encode(&graph).unwrap().into();
        Prepared::new(subject)
    }

    let valid = r#"{"tag":"protected_gate","bit":{"region":"source","index":0},"gate":"z"}"#;
    stage("[0,1]", valid).unwrap();
    for usage in [
        r#"{"tag":"protected_gate","bit":{"region":"source","index":200},"gate":"z"}"#,
        r#"{"tag":"controlled_phase","controls":[{"bit":{"region":"ancilla","index":64},"when_one":true}],"phase":"minus_one"}"#,
        r#"{"tag":"controlled_target_gate","controls":[{"bit":{"region":"source","index":1},"when_one":true}],"target_index":0,"gate":"x"}"#,
    ] {
        let error = stage("[0,1]", usage).err().unwrap();
        assert_eq!(error.code, "invalid_ir", "{error}");
        assert_eq!(error.json_pointer, "/evidence/0", "{error}");
        assert!(error.message.contains("protected bit index"), "{error}");
    }
    for table in ["[0,1,0]", "[0,1,0,1]"] {
        let error = stage(table, valid).err().unwrap();
        assert_eq!(error.code, "invalid_ir", "{error}");
        assert!(error.message.contains("table"), "{error}");
    }
}

#[test]
fn identity_evidence_precharges_each_retained_matrix_and_bounds_the_graph() {
    use crate::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    use crate::interchange::{decode_subject, execution_view::finite};
    let subject = repeated_identity_subject(8, 2, None);
    let mut too_small = Budget::new(256 * 256 + 32);
    let error = decode_subject(&subject, &mut too_small).unwrap_err();
    assert_eq!(error.code, "limit");
    assert!(too_small.remaining() < 32);

    // The smallest possible scalar still requires four QDV dyadics.
    let size = |dimension| {
        let matrix = crate::contract::exact::Matrix::identity(dimension).unwrap();
        finite::without_dependencies(|view| view.matrix(&matrix))
            .unwrap()
            .len()
    };
    assert_eq!(size(2) - size(1), 3 * finite::MIN_SCALAR_BYTES);
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    let error = decode_subject(&repeated_identity_subject(8, 8, None), &mut budget).unwrap_err();
    assert_eq!(error.code, "limit");
    assert!(error.message.contains("execution view"));
    assert!(DEFAULT_EXACT_WORK - budget.remaining() >= 7 * 256 * 256);
}

#[test]
fn identity_evidence_shares_exact_source_bytes_across_snapshot_keys() {
    use crate::interchange::{finish_proposal, json::Value};
    let source = "π".repeat(50_000);
    let prepared = Prepared::new(repeated_identity_subject(1, 2, Some(&source))).unwrap();
    let evidence = &prepared.decoded.evidence;
    let first = evidence[0].snapshot_key();
    let second = evidence[1].snapshot_key();
    assert!(!Arc::ptr_eq(first, second));
    assert_eq!(first, second);
    assert!(first.graph.len() < 1024);
    assert!(Arc::ptr_eq(&first.sources[0], &second.sources[0]));
    assert!(first.sources[0].len() > source.len());

    // Source comparison still includes the exact text, and the original
    // escaping and delimiters still count toward the same byte limit.
    let mut encoder = Encoder::new(Version::V2);
    encoder.entries.push(Value::Null);
    let receipt = &evidence[0];
    encoder
        .evidence_fields(
            0,
            receipt.signature(),
            receipt.implementation(),
            receipt.specification(),
            receipt.identity_parts(),
            None,
        )
        .unwrap();
    assert_eq!(
        first.len(),
        finish_proposal(0, None, encoder).unwrap().len()
    );
    let changed = Prepared::new(repeated_identity_subject(1, 1, Some("changed"))).unwrap();
    assert_ne!(first, changed.decoded.evidence[0].snapshot_key());
}

// Evidence 0 uses a one-bit helper with the maximum number of steps. Each of
// the `count` later entries uses one program that applies evidence 0 once.
fn shared_dependency_subject(count: usize) -> Arc<Subject> {
    let contract = |evidence: usize| {
        format!(
            r#"{{"action":{{"adjoint":false,"evidence":{evidence},"indices":[0],"tag":"contract"}},"controls":[]}}"#
        )
    };
    let program = |steps: &str| {
        format!(
            r#"{{"classical_inputs":[],"classical_outputs":[],"declared_effect":"unitary",
            "operations":[{{"input":0,"output":1,"steps":[{steps}],"tag":"apply_unitary"}}],
            "quantum_inputs":[{{"shape":{{"bits":1}},"token":0,"wires":[0]}}],"quantum_outputs":[1]}}"#
        )
    };
    let entry = |implementation: usize| {
        format!(
            r#"{{"identity":{{"implementation":"m::a","sources":[],"specification":"m::b"}},
            "implementation":{implementation},"signature":{{"tag":"bit"}},
            "specification":{implementation},"tag":"circuit"}}"#
        )
    };
    let helper = vec![r#"{"action":{"tag":"hadamard","target":0},"controls":[]}"#; 1024].join(",");
    let calls = (1..=count).map(contract).collect::<Vec<_>>().join(",");
    let evidence = std::iter::once(entry(1))
        .chain(std::iter::repeat_n(entry(2), count))
        .collect::<Vec<_>>()
        .join(",");
    let artifact = format!(
        r#"{{
        "format":"qleisli.finite-ir","version":2,"profile":"finite-meaning-v1",
        "root":0,"root_interface":null,"evidence":[{evidence}],"sources":[],
        "programs":[
            {{"classical_inputs":[],"classical_outputs":[],"declared_effect":"observe",
              "operations":[{{"output":0,"tag":"pack_unit"}},
                {{"input":0,"output":1,"output_wires":[0],"table":[0],"tag":"lift_basis"}},
                {{"input":1,"output":2,"steps":[{calls}],"tag":"apply_unitary"}},
                {{"input":2,"tag":"discard"}}],"quantum_inputs":[],"quantum_outputs":[]}},
            {helper},{caller}
        ]}}"#,
        helper = program(&helper),
        caller = program(&contract(0)),
    );
    let mut subject = repeated_identity_subject(1, 1, None);
    Arc::get_mut(&mut subject).unwrap().artifact = artifact.into_bytes().into();
    subject
}

#[test]
fn receipts_sharing_a_dependency_charge_each_snapshot_key_to_one_graph_allowance() {
    use crate::contract::{DEFAULT_EXACT_WORK, exact::Budget};
    use crate::interchange::{MAX_SNAPSHOT_KEY_BYTES, decode_subject};
    let decode = |count| {
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        decode_subject(&shared_dependency_subject(count), &mut budget)
    };
    let small = decode(2).unwrap();
    let [dependency, first, second] = small.evidence.as_slice() else {
        panic!("three receipts required")
    };
    let helper = dependency.snapshot_key().retained();
    let each = first.snapshot_key().retained();
    // A dependent key encodes the helper again, as implementation and as
    // specification of the shared dependency, although its own program is tiny.
    assert!(helper > 2 * 1024 * 50);
    assert!(each > helper);
    assert_eq!(each, second.snapshot_key().retained());
    assert_eq!(first.snapshot_key().sources.len(), 0);
    assert_eq!(each, first.snapshot_key().len());

    // The allowance counts every key of the graph. The largest graph that
    // fits retains exactly its keys, and one more receipt ends decoding
    // instead of adding another copy of the helper.
    let fit = (MAX_SNAPSHOT_KEY_BYTES - helper) / each;
    let full = decode(fit).unwrap();
    let total = full
        .evidence
        .iter()
        .map(|receipt| receipt.snapshot_key().retained())
        .sum::<usize>();
    assert_eq!(total, helper + fit * each);
    assert!(MAX_SNAPSHOT_KEY_BYTES - total < each);
    let error = decode(fit + 1).unwrap_err();
    assert_eq!(error.code, "limit");
    assert!(error.message.contains("snapshot keys"), "{error}");
    assert!(error.json_pointer.starts_with("/evidence/"), "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn identity_evidence_still_accepts_a_small_native_invocation() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    kernel
        .check(repeated_identity_subject(1, 1, Some("ok")).artifact(), None)
        .unwrap();
}
