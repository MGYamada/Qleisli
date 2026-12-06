#![doc = include_str!("fixtures/authoring_sessions/logical-register-width-v031/README.md")]
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;

use common::SourceRoot;
use qleisli::contract::BasisType;
use qleisli::edition::Edition;
use qleisli::frontend::compile::{ErrorCode, check_project, check_project_report_with_kernel};
use qleisli::frontend::project::{Project, SourcePolicy};
use qleisli::interchange::native::Kernel;
use qleisli::interchange::{self, RootInterface, Version};
use qleisli::ir::{BasisShape, Effect, QuantumPort, RawOp, RawProgram, TokenId, WireId};

const WIDE_SOURCE: &str =
    include_str!("fixtures/authoring_sessions/logical-register-width-v031/wide.qli");

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_project_checks_wide_words_and_quantum_registers() {
    let root = SourceRoot::new(WIDE_SOURCE);
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let original = include_str!(
        "fixtures/authoring_sessions/logical-register-width-v031/baseline/response.json"
    );
    assert!(original.contains(r#""outcome":"error""#));
    assert!(original.contains("basis type exceeds the initial 12-bit limit"));
    let baseline = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/logical-register-width-v031/baseline");
    let manifest = baseline.join("Qlirgo.toml");
    let baseline_report =
        check_project_report_with_kernel(manifest.parent().unwrap(), SourcePolicy::Legacy, &kernel)
            .unwrap();
    assert_eq!(baseline_report.concrete_local_roots(), 1);
    assert!(baseline_report.native_decisions().complete());
    let report = check_project_report_with_kernel(&root.0, SourcePolicy::Legacy, &kernel).unwrap();
    assert_eq!(report.concrete_local_roots(), 4);
    assert!(report.native_decisions().complete());

    let oversize = SourceRoot::new("pub unitary fn pass(q: Q<Bits<256>>) -> Q<Bits<256>> { q }");
    let error = check_project(&oversize.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit);
    assert!(error.message.contains("Raw input width 256"), "{error:?}");

    let huge_word =
        SourceRoot::new("pub unitary fn pass(q: Bits<4294967295>) -> Bits<4294967295> { q }");
    let error = check_project(&huge_word.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn wide_qirf_keeps_order_and_checks_the_original_frame() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let wires: Vec<_> = (0..100).map(WireId).collect();
    let raw = RawProgram {
        quantum_inputs: vec![QuantumPort {
            token: TokenId(0),
            wires: wires.clone(),
            shape: BasisShape { bits: 100 },
        }],
        classical_inputs: vec![],
        operations: vec![
            RawOp::Split {
                input: TokenId(0),
                left: TokenId(1),
                right: TokenId(2),
                left_bits: 1,
            },
            RawOp::Join {
                left: TokenId(2),
                right: TokenId(1),
                output: TokenId(3),
            },
        ],
        quantum_outputs: vec![TokenId(3)],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    };
    let accepted = kernel.accept_raw(raw.clone()).unwrap();
    let interface = RootInterface {
        input: BasisType::Bits(100),
        output: BasisType::pair(BasisType::Bits(99), BasisType::Bit),
    };
    let bytes = interchange::export(&accepted, Some(&interface), Version::V2).unwrap();
    let imported = interchange::import(Edition::E2026, &bytes, None).unwrap();
    let mut expected = wires.clone();
    expected.rotate_left(1);
    assert_eq!(imported.root_interface, Some(interface));
    assert_eq!(imported.program.output_ports()[0].wires, expected);
    assert!(!imported.request_checked);

    let mut alias = raw;
    alias.quantum_inputs[0].wires[99] = wires[0];
    assert!(kernel.accept_raw(alias).is_err());
}

const SELECTED_SOURCE: &str =
    include_str!("fixtures/authoring_sessions/logical-register-width-v031/selected/main.qli");

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_structural_width_uses_the_live_frame_capacity() {
    use qleisli::frontend::compile::ParsedProgram;
    use std::collections::BTreeMap;

    let prior_raw = include_str!(
        "fixtures/authoring_sessions/logical-register-width-v031/selected/baseline/raw-13.json"
    );
    let prior_hierarchy = include_str!(
        "fixtures/authoring_sessions/logical-register-width-v031/selected/baseline/hierarchy-13.json"
    );
    for prior in [prior_raw, prior_hierarchy] {
        assert!(prior.contains(r#""outcome":"error""#));
        assert!(prior.contains("concrete quantum owner exceeds eight bits"));
    }
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/logical-register-width-v031/selected/Qlirgo.toml");
    let project = Project::load(fixture.parent().unwrap()).unwrap();
    assert_eq!(project.module("main").unwrap().source, SELECTED_SOURCE);
    let parsed = ParsedProgram::parse(
        project.edition(),
        BTreeMap::from([("main".into(), SELECTED_SOURCE.into())]),
    )
    .unwrap();
    let checker = std::env::var_os("QLEISLI_KERNEL").unwrap();
    let kernel = Kernel::new(&checker, Edition::E2026);
    let hierarchy_kernel = interchange::hierarchical::Kernel::new(checker, Edition::E2026);
    for width in [8, 13, 16] {
        let instance = parsed
            .instantiate(
                "main::rotate",
                BTreeMap::from([("n".into(), width)]),
                BTreeMap::new(),
            )
            .unwrap();
        let source = instance.elaborate().unwrap();
        let raw = source.lower_raw().unwrap();
        let accepted = kernel.accept(raw.proposal()).unwrap();
        raw.validate_source_steps(&accepted).unwrap();
        let mut expected = accepted.raw().quantum_inputs[0].wires.clone();
        expected.rotate_left(1);
        assert_eq!(accepted.output_ports()[0].wires, expected);

        let hierarchy = source.lower().unwrap();
        assert!(
            hierarchy_kernel
                .inspect(hierarchy.payload())
                .unwrap()
                .leaves()
                .is_empty()
        );
        let request = hierarchy.comparison_request();
        let checked = hierarchy
            .check_pure_with_native(&hierarchy_kernel, request)
            .unwrap();
        assert_eq!(checked.request(), Some(request));

        if width == 13 {
            let request = std::str::from_utf8(request).unwrap();
            let original = r#""position":0,"tag":"take_bit","width":13"#;
            let changed = r#""position":1,"tag":"take_bit","width":13"#;
            assert!(request.contains(original));
            let wrong = request.replace(original, changed);
            assert!(
                hierarchy
                    .check_pure_with_native(&hierarchy_kernel, wrong.as_bytes())
                    .is_err()
            );
        }
    }
    let width = parsed
        .instantiate(
            "main::rotate",
            BTreeMap::from([("n".into(), 17)]),
            BTreeMap::new(),
        )
        .unwrap_err();
    assert_eq!(width.code(), "limit");
    assert!(width.message().contains("16 live-wire capacity"));

    let combined =
        "pub unitary fn hold(a: Q<Bits<9>>, b: Q<Bits<8>>) -> (Q<Bits<9>>, Q<Bits<8>>) { (a, b) }";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), combined.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate("main::hold", BTreeMap::new(), BTreeMap::new())
        .unwrap();
    let frame = instance.elaborate().unwrap_err();
    assert_eq!(frame.code(), "limit");
    assert!(frame.message().contains("16 live quantum wires"));

    let generic = "pub unitary fn hold[const A: Basis](q: Q<A>) -> Q<A> { q }";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), generic.into())]),
    )
    .unwrap();
    let wide = parsed.basis_binding("Bits<100>").unwrap();
    let above_frame = parsed
        .instantiate_with_types(
            "main::hold",
            BTreeMap::from([("A".into(), wide)]),
            BTreeMap::new(),
            BTreeMap::new(),
        )
        .unwrap_err();
    assert_eq!(above_frame.code(), "limit");
    let admitted = parsed.basis_binding("Bits<13>").unwrap();
    let instance = parsed
        .instantiate_with_types(
            "main::hold",
            BTreeMap::from([("A".into(), admitted)]),
            BTreeMap::new(),
            BTreeMap::new(),
        )
        .unwrap();
    let raw = instance.elaborate().unwrap().lower_raw().unwrap();
    let accepted = kernel.accept(raw.proposal()).unwrap();
    raw.validate_source_steps(&accepted).unwrap();
    assert_eq!(accepted.output_ports()[0].shape.bits, 13);
}
