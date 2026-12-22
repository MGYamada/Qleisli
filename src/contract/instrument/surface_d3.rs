//! Native, finite checks of the distance-three observing fold in #750.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod states;
mod trace;

use super::{
    AcceptedProgram, BasisType, Budget, ContractError, InstrumentEvidence, Kernel, RawProgram,
    ResultAtom, RetainedIdentity, Signature,
};
use crate::contract::{DEFAULT_EXACT_WORK, FunctionIdentity};
use crate::edition::Edition;
use crate::frontend::compile::ParsedProgram;
use crate::ir::{
    BasisShape, CircuitAction, CircuitStep, ClassicalId, Effect, QuantumPort, RawOp, TokenId,
    WireId,
};
use std::collections::BTreeMap;
use trace::{METER, Step};

const SOURCE: &str =
    include_str!("../../../tests/fixtures/authoring_sessions/surface-d3-v035/attempt-01/main.qli");

// Independent transcription of the positive Pauli rows in #750, q0 through q8.
// The last two rows are the logical X and Z, in that order.
const TABLE: [&str; 10] = [
    "XXIXXIIII",
    "IIIIXXIXX",
    "IXXIIIIII",
    "IIIIIIXXI",
    "IZZIZZIII",
    "IIIZZIZZI",
    "ZIIZIIIII",
    "IIIIIZIIZ",
    "XIIXIIXII",
    "ZZZIIIIII",
];

fn selected(
    kernel: &Kernel,
    source: &str,
    name: &str,
    naturals: BTreeMap<String, u32>,
    budget: &mut Budget,
) -> AcceptedProgram {
    let program = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let proposal = program
        .instantiate(name, naturals, BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower_raw_with_kernel(kernel, budget)
        .unwrap();
    let accepted = kernel.accept(proposal.proposal()).unwrap();
    budget.charge(accepted.native_exact_work()).unwrap();
    proposal.validate_source_steps(&accepted).unwrap();
    accepted
}

// Diagonalize the Pauli on the data. Embed |w> as |w,parity(w)> with a
// single basis table, then restore the data basis. This construction has no
// dependence on the source's meter preparations, couplings or lowering.
fn reference(n: u8, x: bool) -> RawProgram {
    let turn = |input, output| RawOp::ApplyUnitary {
        input: TokenId(input),
        output: TokenId(output),
        steps: (0..usize::from(n))
            .map(|target| CircuitStep {
                controls: vec![],
                action: CircuitAction::Hadamard { target },
            })
            .collect(),
    };
    let mut operations = Vec::new();
    if x {
        operations.push(turn(0, 1));
    }
    operations.push(RawOp::LiftBasis {
        input: TokenId(u32::from(x)),
        output: TokenId(2),
        output_wires: (0..=u32::from(n)).map(WireId).collect(),
        table: (0..1_u16 << n)
            .map(|word| word | ((word.count_ones() as u16 & 1) << n))
            .collect(),
    });
    operations.push(RawOp::Split {
        input: TokenId(2),
        left: TokenId(3),
        right: TokenId(4),
        left_bits: n,
    });
    operations.push(RawOp::MeasureZ {
        input: TokenId(4),
        output: ClassicalId(0),
    });
    if x {
        operations.push(turn(3, 5));
    }
    RawProgram {
        quantum_inputs: vec![QuantumPort {
            token: TokenId(0),
            wires: (0..u32::from(n)).map(WireId).collect(),
            shape: BasisShape { bits: n },
        }],
        classical_inputs: vec![],
        operations,
        quantum_outputs: vec![TokenId(if x { 5 } else { 3 })],
        classical_outputs: vec![ClassicalId(0)],
        declared_effect: Effect::Observe,
    }
}

fn sites(word: &str) -> Vec<usize> {
    word.bytes()
        .enumerate()
        .filter_map(|(i, pauli)| (pauli != b'I').then_some(i))
        .collect()
}

#[test]
fn lean_fixture_agrees_with_the_issue_table() {
    use crate::interchange::json;

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("experimental/family-induction/SurfaceFixture.lean");
    let lean = std::fs::read_to_string(path).unwrap();
    let checks = &TABLE[..8];
    let axes = checks.iter().map(|word| sites(word)).collect::<Vec<_>>();
    let x_checks = checks
        .iter()
        .map(|word| word.contains('X'))
        .collect::<Vec<_>>();
    // These four Lean list literals are also valid JSON. Compare their
    // contents, preserving string bytes and rejecting duplicate bindings.
    for (name, literal) in [
        ("pauliTable", format!("{TABLE:?}")),
        ("axes", format!("{axes:?}")),
        ("xChecks", format!("{x_checks:?}")),
        ("syndromeOrder", format!("{:?}", [0, 1, 2, 3, 4, 5, 6, 7])),
    ] {
        let prefix = format!("def {name} : ");
        let definitions = lean
            .lines()
            .filter_map(|line| line.strip_prefix(&prefix))
            .map(|line| json::parse(line.split_once(":=").unwrap().1.as_bytes()).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            definitions,
            [json::parse(literal.as_bytes()).unwrap()],
            "{name}"
        );
    }
}

fn local_source(i: usize, helper: &str, width: usize) -> String {
    // Use the very same generic body at its local width. The open round
    // below checks the embedding of every resulting gate and result label.
    let imports = SOURCE.split_once("\n\n").unwrap().0;
    let prefix = format!("observe fn {helper}[");
    let body = SOURCE
        .split("\n\n")
        .find(|block| block.starts_with(&prefix))
        .unwrap();
    let args = (0..width)
        .map(|axis| format!(", {axis}"))
        .collect::<String>();
    format!(
        "{imports}\n\n{body}\n\npub observe fn s{i}(data: Q<Bits<{width}>>) -> (Q<Bits<{width}>>, Bit) {{\n    {helper}[{width}{args}](data)\n}}\n"
    )
}

fn check_local(kernel: &Kernel, i: usize, source: String) -> Result<Vec<Step>, ContractError> {
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    let name = format!("main::s{i}");
    let axes = sites(TABLE[i]);
    let n = u8::try_from(axes.len()).unwrap();
    assert!(matches!(n, 2 | 4));
    let actual = selected(kernel, &source, &name, BTreeMap::new(), &mut budget);
    let expected = kernel
        .accept_raw(reference(n, TABLE[i].contains('X')))
        .unwrap();
    budget.charge(expected.native_exact_work()).unwrap();
    let basis = BasisType::Bits(n.into());
    let signature = Signature {
        input: basis.clone(),
        result: vec![
            ResultAtom::Pair,
            ResultAtom::Quantum(basis),
            ResultAtom::Bit,
        ],
    };
    let identity = RetainedIdentity::Owned(FunctionIdentity {
        implementation: name,
        specification: format!("reference::positive_s{i}"),
        sources: vec![
            ("main".into(), source),
            ("reference".into(), TABLE[i].into()),
        ],
    });
    // Request the full original pair once, without an enclosing source
    // caller. The pair and its output instrument have fresh native checks.
    let checked = InstrumentEvidence::check(
        kernel,
        signature.clone(),
        signature,
        &actual,
        &expected,
        identity,
        &mut budget,
    )?;
    assert_eq!(checked.native.artifact(), actual.artifact());
    assert!(checked.native.request().is_some());
    Ok(trace::steps(&actual, &axes, i, &mut budget))
}

fn open_round(kernel: &Kernel) -> Vec<Step> {
    // The selected Raw route receives the open family, including all four
    // helpers. The closed harness uses discard and runs via compile_project.
    let source = SOURCE.split_once("isometry fn encoded_zero").unwrap().0;
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    let actual = selected(
        kernel,
        source,
        "main::surface_code_d3",
        BTreeMap::from([("r".into(), 1)]),
        &mut budget,
    );
    trace::steps(&actual, &[0, 1, 2, 3, 4, 5, 6, 7, 8], 0, &mut budget)
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn eight_native_instruments_match_the_accepted_round_and_positive_paulis() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let mut all = Vec::new();
    let helpers = ["x4", "x4", "x2", "x2", "z4", "z4", "z2", "z2"];
    for (i, helper) in helpers.into_iter().enumerate() {
        let axes = sites(TABLE[i]);
        let actual = check_local(&kernel, i, local_source(i, helper, axes.len()))
            .unwrap_or_else(|error| panic!("s[{i}]: {error}"));
        let x = TABLE[i].contains('X');
        let mut expected = vec![Step::Prepare];
        if x {
            expected.push(Step::H);
        }
        for axis in axes {
            expected.push(if x {
                Step::Cnot(METER, axis)
            } else {
                Step::Cnot(axis, METER)
            });
        }
        if x {
            expected.push(Step::H);
        }
        expected.push(Step::Read(i));
        assert_eq!(actual, expected, "s[{i}]");
        all.extend(actual);
    }
    assert_eq!(open_round(&kernel), all);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_instrument_rejects_a_changed_sign_site_or_residual_phase() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let source = local_source(6, "z2", 2);
    for (from, to) in [
        ("measure_z(meter)", "not measure_z(meter)"),
        ("z2[2, 0, 1](data)", "z2[2, 0, 0](data)"),
        ("z2[2, 0, 1](data)", "z(excl data[0]); z2[2, 0, 1](data)"),
    ] {
        let changed = source.replace(from, to);
        assert_ne!(changed, source);
        assert_eq!(
            check_local(&kernel, 6, changed).unwrap_err(),
            ContractError::EquationMismatch,
            "{to}"
        );
    }
}
