//! Native-gated evidence for the v0.3.2 analysis profiles.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use qleisli::analysis::{Assurance, CheckedSubject, Error, qcp, qlt};
use qleisli::contract::{BasisType, exact::Exact};
use qleisli::edition::Edition;
use qleisli::frontend::compile::ParsedProgram;
use qleisli::interchange::native::{CoefficientParadigm, Kernel};

const FIRST_SOURCE: &str =
    include_str!("fixtures/authoring_sessions/analysis-v032/first-source/main.qli");

fn kernel() -> Kernel {
    Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native test gate"),
        Edition::E2026,
    )
    .with_coefficient_paradigm(CoefficientParadigm::R3)
}

fn compile(parsed: &ParsedProgram, entry: &str) -> CheckedSubject {
    let selected = parsed
        .instantiate(entry, BTreeMap::new(), BTreeMap::new())
        .unwrap();
    CheckedSubject::compile(&selected, &kernel()).unwrap()
}

fn compile_text(source: &str) -> CheckedSubject {
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    compile(&parsed, "main::hadamard_pair")
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn exact_assertion_and_logical_profile_refer_to_the_same_checked_source() {
    let source: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/analysis-v032/first-source/main.qli");
    let parsed = ParsedProgram::load(BTreeMap::from([("main".into(), source)])).unwrap();
    let subject = compile(&parsed, "main::hadamard_pair");
    let identity = subject.identity();
    let success =
        qlt::compare_permutation(&subject, identity, &BasisType::Bit, &[0, 1], qlt::MAX_WORK)
            .unwrap();
    assert_eq!(success.result, qlt::Assertion::Passed);
    assert_eq!(success.assurance, Assurance::ExactComparison);
    let failure =
        qlt::compare_permutation(&subject, identity, &BasisType::Bit, &[1, 0], qlt::MAX_WORK)
            .unwrap();
    let qlt::Assertion::Failed(entry) = failure.result else {
        panic!("expected mismatch")
    };
    assert_eq!((entry.output_row, entry.input_column), (0, 0));
    assert_eq!(
        (entry.actual, entry.expected),
        (Exact::one(), Exact::zero())
    );
    assert_ne!(success.reference_sha256, failure.reference_sha256);

    let profile = qcp::profile(&subject, identity, qcp::MAX_WORK).unwrap();
    assert_eq!(profile.subject, success.subject);
    assert_eq!(profile.assurance, Assurance::StructuralMeasurement);
    assert_eq!(profile.result.primitive_operations, 2);
    assert_eq!(profile.result.logical_width, 1);
    assert_eq!(profile.result.dependency_depth, 2);
    assert!(matches!(
        profile.result.target_t_count,
        qcp::Metric::Unavailable(_)
    ));
    assert_eq!(compile(&parsed, "main::hadamard_pair").identity(), identity);

    assert!(matches!(
        qlt::compare_permutation(
            &subject,
            identity,
            &BasisType::Bits(1),
            &[0, 1],
            qlt::MAX_WORK
        ),
        Err(Error::InvalidReference(_))
    ));
    assert!(matches!(
        qlt::compare_permutation(&subject, identity, &BasisType::Bit, &[0, 0], qlt::MAX_WORK),
        Err(Error::InvalidReference(_))
    ));
    assert!(matches!(
        qlt::compare_permutation(&subject, identity, &BasisType::Bit, &[0, 1], 1),
        Err(Error::WorkLimit)
    ));
    assert!(matches!(
        qcp::profile(&subject, identity, 1),
        Err(Error::WorkLimit)
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn same_name_edits_invalidate_analysis_and_the_exact_test_retains_phase() {
    let original = compile_text(FIRST_SOURCE);
    let edited = compile_text(&FIRST_SOURCE.replace("h(h(q))", "z(x(z(x(q))))"));
    assert_eq!(original.identity().entry, edited.identity().entry);
    assert_ne!(
        original.identity().artifact_sha256,
        edited.identity().artifact_sha256
    );
    assert!(matches!(
        qlt::compare_permutation(
            &edited,
            original.identity(),
            &BasisType::Bit,
            &[0, 1],
            qlt::MAX_WORK
        ),
        Err(Error::StaleSubject)
    ));
    assert!(matches!(
        qcp::profile(&edited, original.identity(), qcp::MAX_WORK),
        Err(Error::StaleSubject)
    ));
    let outcome = qlt::compare_permutation(
        &edited,
        edited.identity(),
        &BasisType::Bit,
        &[0, 1],
        qlt::MAX_WORK,
    )
    .unwrap()
    .result;
    let qlt::Assertion::Failed(entry) = outcome else {
        panic!("expected exact phase mismatch")
    };
    assert_eq!((entry.output_row, entry.input_column), (0, 0));
    assert_eq!(
        (entry.actual, entry.expected),
        (Exact::integer(-1), Exact::one())
    );

    assert!(matches!(
        qlt::compare_dft(
            &edited,
            original.identity(),
            &BasisType::Bit,
            2,
            qlt::MAX_WORK
        ),
        Err(Error::StaleSubject)
    ));
    assert!(matches!(
        qcp::lifetimes(&edited, original.identity(), qcp::MAX_WORK),
        Err(Error::StaleSubject)
    ));
    assert!(matches!(
        qcp::lifetimes(&original, original.identity(), 1),
        Err(Error::WorkLimit)
    ));
    let documentation_change = compile_text(&format!("{FIRST_SOURCE}\n// Retained source note.\n"));
    assert_eq!(
        original.identity().artifact_sha256,
        documentation_change.identity().artifact_sha256
    );
    assert_ne!(
        original.identity().source_sha256,
        documentation_change.identity().source_sha256
    );
    assert!(matches!(
        qcp::profile(&documentation_change, original.identity(), qcp::MAX_WORK),
        Err(Error::StaleSubject)
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn profiling_uses_wire_dependencies_through_ownership_changes() {
    let subject = compile_text(
        "pub unitary fn hadamard_pair(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {
            let (a, b) = split(q);
            join(h(a), h(b))
        }",
    );
    let report = qcp::profile(&subject, subject.identity(), qcp::MAX_WORK).unwrap();
    assert_eq!(report.result.logical_width, 2);
    assert_eq!(report.result.primitive_operations, 2);
    assert_eq!(report.result.dependency_depth, 1);

    let observed = compile_text("pub observe fn hadamard_pair() -> Bit { measure_z(init0()) }");
    assert!(matches!(
        qcp::profile(&observed, observed.identity(), qcp::MAX_WORK),
        Err(Error::Unsupported(_))
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn structural_workspace_trace_uses_two_literal_words() {
    let source = include_str!("fixtures/authoring_sessions/analysis-v034/direct-pair/main.qli");
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let selection = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
        )
        .unwrap();
    let compiled = selection.compile_runtime_with_kernel(&kernel()).unwrap();
    let [
        qleisli::ir::RawOp::StructuralCompute {
            forward,
            inverse,
            uses,
            ..
        },
    ] = compiled.program().raw().operations.as_slice()
    else {
        panic!("expected one structural scope for main::keep");
    };
    assert_eq!(uses.len(), 1);
    for word in [forward, inverse] {
        assert_eq!(word.len(), 2);
        assert!(word[0].controls.is_empty());
        assert_eq!(
            word[1]
                .controls
                .iter()
                .map(|control| control.index)
                .collect::<Vec<_>>(),
            [3, 0]
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn closed_nat_argument_changes_the_instance_even_with_identical_raw() {
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([(
            "main".into(),
            "pub unitary fn indexed[const n: Nat](q: Q<Bit>) -> Q<Bit> { q }".into(),
        )]),
    )
    .unwrap();
    let checked = |n| {
        let selection = parsed
            .instantiate(
                "main::indexed",
                BTreeMap::from([("n".into(), n)]),
                BTreeMap::new(),
            )
            .unwrap();
        CheckedSubject::compile(&selection, &kernel()).unwrap()
    };
    let first = checked(1);
    let second = checked(2);
    assert_eq!(
        first.identity().source_sha256,
        second.identity().source_sha256
    );
    assert_eq!(
        first.identity().artifact_sha256,
        second.identity().artifact_sha256
    );
    assert_ne!(
        first.identity().instance_sha256,
        second.identity().instance_sha256
    );
    assert!(matches!(
        qcp::profile(&second, first.identity(), qcp::MAX_WORK),
        Err(Error::StaleSubject)
    ));
}
