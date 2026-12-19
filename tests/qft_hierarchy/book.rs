//! Check the actual lesson modules. An inverse round trip on one input
//! cannot detect every phase or output-order error.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::contract::exact::{Budget, Exact, Matrix};
use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
use qleisli::edition::Edition;
use qleisli::frontend::compile::ParsedProgram;
use qleisli::interchange::native::Kernel;
use qleisli::interchange::pure_leaf::{PureBoundary, check_pure};
use std::collections::BTreeMap;

#[path = "counting.rs"]
mod counting;

const PHASE: &str = include_str!("../../docs/src/learn/phase.md");
const QFT: &str = include_str!("../../docs/src/learn/qft.md");

fn listings<const N: usize>(chapter: &str) -> [&str; N] {
    let mut blocks = chapter
        .split("```qli\n")
        .skip(1)
        .map(|s| s.split_once("\n```").unwrap().0);
    let result = std::array::from_fn(|_| blocks.next().expect("missing lesson block"));
    assert!(blocks.next().is_none(), "untested lesson block");
    result
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn textbook_qft_preserves_phase_and_order() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    // F[y,x] = exp(2πi xy/8)/√8 in the lesson's low-axis-first order.
    // √2/4 is the exact normalisation in the eighth-root coefficient ring.
    let scale = Exact::new([0, 1, 0, 0], 2).unwrap();
    let entries = (0..8)
        .flat_map(|y| (0..8).map(move |x| scale.mul(Exact::phase(x * y)).unwrap()))
        .collect();
    let expected = Matrix::new(8, 8, entries).unwrap();
    let [_, turns, _, _] = listings(PHASE);
    let [_, _, fourier, _] = listings(QFT);
    let compare = |body: &str, lesson: Option<(&str, &str)>| {
        let mut modules = BTreeMap::new();
        let import = if let Some((circuit, rotations)) = lesson {
            modules.insert("fourier".into(), circuit.to_owned());
            modules.insert("turns".into(), rotations.to_owned());
            "use fourier::forward3;"
        } else {
            "use std::transform::qft;"
        };
        let client =
            format!("{import} pub unitary fn transform(q: Q<Bits<3>>) -> Q<Bits<3>> {{ {body} }}");
        modules.insert("main".into(), client);
        let proposal = ParsedProgram::parse(Edition::E2026, modules)
            .unwrap()
            .instantiate("main::transform", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower_raw_with_kernel(&kernel, &mut Budget::new(DEFAULT_EXACT_WORK))
            .unwrap_or_else(|e| panic!("{body}: {e:?}"));
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        let boundary = PureBoundary::new(
            BasisType::Bits(3),
            BasisType::Bits(3),
            accepted.raw().quantum_inputs[0].clone(),
            accepted.output_ports()[0].clone(),
        )
        .unwrap();
        check_pure(
            Edition::E2026,
            accepted.artifact(),
            &boundary,
            &expected,
            &mut Budget::new(DEFAULT_EXACT_WORK),
        )
    };

    compare("qft[3](q)", None).unwrap();
    compare("forward3(q)", Some((fourier, turns))).unwrap();

    // All controls must pass native checking individually. Only the exact
    // comparison with the standard transform should reject them.
    let no_reversal = fourier.replace(
        "transpose_axes[3, 0, 2](qft_stages[3](q))",
        "qft_stages[3](q)",
    );
    let no_eighth = turns.replace(
        "phase[1, k](q)",
        "if static k == 3 { q } else { phase[1, k](q) }",
    );
    for (name, wrong) in [
        ("inverse", compare("adjoint(qft[3])(q)", None)),
        (
            "axis order",
            compare("forward3(q)", Some((&no_reversal, turns))),
        ),
        (
            "missing R3",
            compare("forward3(q)", Some((fourier, &no_eighth))),
        ),
    ] {
        assert_eq!(wrong.unwrap_err().code, "contract", "{name}");
    }
}

// Assemble the actual lesson files. Check the union of the distributions so
// that neither a missing word nor an extra one is silently dropped.
fn check_distribution(main: &str, modules: &[(&str, &str)], expected: &[(&str, f64)]) {
    use super::common::SourceRoot;
    use qleisli::frontend::compile::compile_project;
    use qleisli::sim::{SimulationLimits, run_closed};

    let project = SourceRoot::new(main);
    project.write("Qlirgo.toml", include_str!("../Qargo.toml"));
    for (file, code) in modules {
        project.write(file, code);
    }
    let program = compile_project(&project.0).unwrap_or_else(|e| panic!("{main}: {e:?}"));
    let actual = run_closed(&program, SimulationLimits::default()).unwrap();
    let expected: BTreeMap<Vec<_>, _> = expected
        .iter()
        .map(|&(word, p)| (word.bytes().map(|b| b == b'1').collect(), p))
        .collect();
    assert!((actual.values().sum::<f64>() - 1.0).abs() < 1e-12);
    for bits in actual.keys().chain(expected.keys()) {
        let a = actual.get(bits).copied().unwrap_or_default();
        let e = expected.get(bits).copied().unwrap_or_default();
        assert!(
            (a - e).abs() < 1e-12,
            "{bits:?}: {a}, expected {e}; {actual:?}"
        );
    }
}

fn check(main: &str, modules: &[(&str, &str)], words: &[&str]) {
    let uniform: Vec<_> = words
        .iter()
        .map(|&w| (w, 1.0 / words.len() as f64))
        .collect();
    check_distribution(main, modules, &uniform);
}

// Run the blocks as readers use them. Some blocks are edits to an earlier file.
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn lesson_projects_reproduce_the_printed_bits() {
    let [bell, reg, gate] = listings(include_str!("../../docs/src/learn/registers.md"));
    check(bell, &[], &["00", "11"]);
    check(reg, &[], &["00", "10"]);
    let with_gate = reg.replace("    let (a, reg)", &format!("{gate}\n    let (a, reg)"));
    check(&with_gate, &[], &["00", "11"]);

    let [chain, fold] = listings(include_str!("../../docs/src/learn/static-loops.md"));
    check(chain, &[], &["000", "110"]);
    let looped = chain.replace(gate, fold);
    check(&looped, &[], &["000", "111"]);
    check(&looped.replace("0..2", "0..1"), &[], &["000", "110"]);

    let [sign, turns, controlled, ccz] = listings(PHASE);
    let rotations = [("turns.qli", turns)];
    check(sign, &[], &["0", "1"]);
    check(
        &sign.replace("measure_z(q)", "measure_z(h(q))"),
        &[],
        &["1"],
    );
    check(controlled, &rotations, &["00"]);
    let enabled = controlled.replace("control = init0()", "control = x(init0())");
    check(&enabled, &rotations, &["11"]);
    check(
        &enabled.replace("cphase[1]", "cphase[2]"),
        &rotations,
        &["10", "11"],
    );

    check(ccz, &rotations, &["111"]);
    check(
        &ccz.replace("a = x(init0())", "a = init0()"),
        &rotations,
        &["010"],
    );
    check(
        &ccz.replace("b = x(init0())", "b = init0()"),
        &rotations,
        &["100"],
    );
    check(&ccz.replace("x(init0())", "init0()"), &rotations, &["000"]);

    let [one, pair, fourier, readout] = listings(QFT);
    check(one, &rotations, &["0", "1"]);
    check(pair, &rotations, &["00", "01", "10", "11"]);
    let inverse = pair.replace("measure_z2(output)", "measure_z2(adjoint(qft2)(output))");
    check(&inverse, &rotations, &["10"]);
    check(
        &inverse.replace("adjoint(qft2)", "qft2"),
        &rotations,
        &["11"],
    );
    check(readout, &[rotations[0], ("fourier.qli", fourier)], &["100"]);

    let [kick, phases, decode] = listings(include_str!("../../docs/src/learn/qpe.md"));
    check(kick, &[], &["11"]);
    check(phases, &[], &["001", "011", "101", "111"]);
    let angle = phases.replace("    let (a, b) = split(pair);", decode);
    check(&angle, &[], &["101"]);
    check(&angle.replace("s(q)", "z(q)"), &[], &["011"]);

    let [switch, readout] = listings(include_str!("../../docs/src/learn/shor.md"));
    check(switch, &[], &["11"]);
    let original = include_str!("../../examples/shor15_lesson/main.qli");
    let (helpers, _) = original.split_once("observe fn main").unwrap();
    let rotation = format!("{helpers}{readout}");
    check(&rotation, &[], &["0100"]);
    for (power, bits) in [(2, "0010"), (4, "1000")] {
        let circuit = rotation.replace(
            "multiply_by_two(work);",
            &format!("power(multiply_by_two, {power})(work);"),
        );
        check(&circuit, &[], &[bits]);
    }
    check(
        original,
        &[],
        &["00000000", "00000010", "00000001", "00000011"],
    );
    // tests/shor21.rs runs all three projects and both failure cases.
    let [binding] = listings(include_str!("../../docs/src/learn/shor21.md"));
    assert!(include_str!("../../examples/shor21/factors/main.qli").contains(binding));
}
