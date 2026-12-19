//! Deterministic probability comparisons on the accepted closed program.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    Error, Identity,
    commands::{Failure, string},
};
use crate::{
    AcceptedProgram,
    interchange::json::Value,
    sim::{self, SimulationError, SimulationLimits},
};

pub(super) const PROFILE: &str = "closed-probabilities-f64-v2";
pub(super) const LIMITS: SimulationLimits = SimulationLimits {
    max_qubits: 8,
    max_components: 256,
    max_amplitude_cells: 65536,
    max_execution_steps: 1_000_000,
};
pub(super) const SUITE_STEPS: usize = 10_000_000;
const TOLERANCE: f64 = 1e-12;
const NORMALIZATION_TOLERANCE: f64 = 1e-10;

pub(super) fn settings() -> Value {
    Value::object([
        ("evaluator", string("qleisli::sim::run_closed")),
        ("probability_order", string("basis_ordinal")),
        ("release", string(env!("CARGO_PKG_VERSION"))),
        ("architecture", string(std::env::consts::ARCH)),
        ("os", string(std::env::consts::OS)),
        ("absolute_tolerance", string(TOLERANCE.to_string())),
        (
            "normalization_tolerance",
            string(NORMALIZATION_TOLERANCE.to_string()),
        ),
        ("max_qubits", Value::Number(LIMITS.max_qubits as u64)),
        (
            "max_components",
            Value::Number(LIMITS.max_components as u64),
        ),
        (
            "max_amplitude_cells",
            Value::Number(LIMITS.max_amplitude_cells as u64),
        ),
        (
            "max_execution_steps",
            Value::Number(LIMITS.max_execution_steps as u64),
        ),
    ])
}

pub(super) fn reference(weights: &[u16], denominator: u32) -> String {
    let mut id = Identity::new("qleisli.qlt.distribution.v2");
    id.add(&denominator.to_be_bytes());
    for n in weights {
        id.add(&n.to_be_bytes());
    }
    id.finish()
}

// The simulator returns the first bit first. It has weight one in the
// basis ordinal and is the leftmost bit in a printed measurement key.
fn outcome_bits(index: usize, width: usize) -> Vec<bool> {
    (0..width).map(|bit| index & (1 << bit) != 0).collect()
}

pub(super) fn compare(
    program: &AcceptedProgram,
    weights: &[u16],
    denominator: u32,
    remaining: &mut usize,
    probabilities: &mut Value,
) -> Result<Option<(String, Value)>, Failure> {
    let width = program.raw().classical_outputs.len();
    if !(1..=8).contains(&width) {
        return Err(Error::Unsupported("expected one to eight output bits").into());
    }
    if weights.len() != 1usize << width
        || denominator == 0
        || weights.iter().map(|&n| u32::from(n)).sum::<u32>() != denominator
    {
        return Err(Error::InvalidReference(
            "expected one weight per outcome summing to the positive denominator",
        )
        .into());
    }
    // run_closed does not return measured usage. Reserve the entire allowance.
    *remaining = remaining
        .checked_sub(LIMITS.max_execution_steps)
        .ok_or(Error::WorkLimit)?;
    let actual = sim::run_closed(program, LIMITS).map_err(|e| {
        Failure(
            match e {
                SimulationError::NotClosed(_) => "unsupported",
                SimulationError::InconsistentVerifiedIr(_) => "evaluator_error",
                _ => "work_limit",
            },
            e.to_string(),
        )
    })?;
    if actual
        .iter()
        .any(|(bits, p)| bits.len() != width || !p.is_finite() || *p < 0.0)
        || (actual.values().sum::<f64>() - 1.0).abs() > NORMALIZATION_TOLERANCE
    {
        return Err(Failure(
            "inconclusive",
            "invalid numerical distribution".into(),
        ));
    }
    let mut entries = Vec::with_capacity(weights.len());
    let mut first = None;
    for (index, &weight) in weights.iter().enumerate() {
        let bits = outcome_bits(index, width);
        let p = actual.get(&bits).copied().unwrap_or_default();
        let expected = f64::from(weight) / f64::from(denominator);
        entries.push(string(p.to_string()));
        if first.is_none() && (expected - p).abs() > TOLERANCE {
            let key: String = bits
                .iter()
                .map(|&bit| if bit { '1' } else { '0' })
                .collect();
            first = Some((
                format!(
                    "outcome {key}: actual {p}, expected {expected} (absolute tolerance {TOLERANCE})"
                ),
                Value::object([
                    ("index", Value::Number(index as u64)),
                    ("bits", string(key)),
                    ("actual", string(p.to_string())),
                    ("expected", string(expected.to_string())),
                ]),
            ));
        }
    }
    *probabilities = Value::Array(entries);
    Ok(first)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_supported_outcome_has_its_basis_ordinal() {
        for width in 1..=8 {
            for index in 0..1 << width {
                let bits = outcome_bits(index, width);
                assert_eq!(bits.len(), width);
                let value = bits
                    .iter()
                    .rfold(0usize, |acc, &bit| 2 * acc + usize::from(bit));
                assert_eq!(value, index, "{bits:?}");
            }
        }
    }
}
