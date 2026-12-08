// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

mod common;

use common::SourceRoot;
use qleisli::frontend::compile::compile_project;
use qleisli::sim::{SimulationLimits, run_closed};
use std::path::Path;

const PERIOD: &str = include_str!("../examples/shor21/period/main.qli");
const FACTORS: &str = include_str!("../examples/shor21/factors/main.qli");

fn classical_result(source: &str) -> Vec<bool> {
    let root = SourceRoot::new(source);
    root.write(
        "Qlirgo.toml",
        include_str!("../examples/shor21/period/Qlirgo.toml"),
    );
    let program = compile_project(&root.0).unwrap();
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(distribution.len(), 1);
    let (bits, probability) = distribution.into_iter().next().unwrap();
    assert_eq!(probability, 1.0);
    bits
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn checked_shor21_stages_recover_factors_and_refuse_trivial_roots() {
    let phase_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/shor21/phase");
    let phase = compile_project(&phase_path).unwrap();
    let distribution = run_closed(&phase, SimulationLimits::default()).unwrap();
    assert_eq!(distribution.len(), 2);
    for bits in [vec![false, false], vec![false, true]] {
        assert!((distribution[&bits] - 0.5).abs() < 1e-12);
    }

    let reading_input = "validate[8, 21]((0, 1))";
    let factor_input = "let (valid, root) = (1, (0, 0, 0, 1, 0));";
    assert!(PERIOD.contains(reading_input));
    assert!(FACTORS.contains(factor_input));
    for (reading, expected_candidate, valid, half_power, factors) in [
        (
            "(0, 1)",
            [false, true, false],
            true,
            [false, false, false, true, false],
            [
                true, true, true, true, false, false, true, true, false, false, false,
            ],
        ),
        (
            "(0, 0)",
            [false; 3],
            false,
            [true, false, false, false, false],
            [false; 11],
        ),
        (
            "(1, 0)",
            [false, false, true],
            true,
            [true, false, false, false, false],
            [false; 11],
        ),
    ] {
        let period = PERIOD.replace(reading_input, &format!("validate[8, 21]({reading})"));
        let result = classical_result(&period);
        assert_eq!(&result[..3], &expected_candidate, "reading {reading}");
        assert_eq!(result[3], valid, "reading {reading}");
        assert_eq!(&result[4..], &half_power, "reading {reading}");
        let root = result[4..]
            .iter()
            .map(|bit| if *bit { "1" } else { "0" })
            .collect::<Vec<_>>()
            .join(", ");
        let supplied = format!("let (valid, root) = ({}, ({root}));", u8::from(result[3]));
        let factor_source = FACTORS.replace(factor_input, &supplied);
        assert_eq!(
            classical_result(&factor_source),
            factors,
            "reading {reading}"
        );
    }
}
