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
use std::collections::BTreeMap;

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

/// The surrounding case binds the subject, reference, observed distribution,
/// evaluator and tolerance. Re-run ordinary acceptance when opening a handoff.
pub(super) fn handoff(program: &AcceptedProgram, weights: &[u16], denominator: u32) -> Value {
    let bytes = program.artifact();
    let request = program.request();
    let width = program.raw().classical_outputs.len();
    // Keep the suite report bounded even at the ten-assertion simulation limit.
    let retain = bytes.len() + request.map_or(0, <[u8]>::len) <= 512 * 1024;
    let capture = |data: &[u8]| {
        std::str::from_utf8(data)
            .ok()
            .filter(|_| retain)
            .map_or(Value::Null, string)
    };
    Value::object([
        ("format", string("qdb.qlt.distribution.v1")),
        ("output_order", string("written_first_bit_is_low")),
        ("bits", Value::Number(width as u64)),
        (
            "weights",
            Value::Array(weights.iter().map(|&n| Value::Number(n.into())).collect()),
        ),
        ("denominator", Value::Number(denominator.into())),
        ("artifact", capture(bytes)),
        ("native_request", request.map_or(Value::Null, capture)),
        ("large_inputs_by_digest", Value::Bool(!retain)),
    ])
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
    // The suite reserves the entire allowance independently of measured usage.
    crate::frontend::work::shared(
        "suite_reservations",
        "reserved_steps",
        SUITE_STEPS,
        SUITE_STEPS - *remaining,
        LIMITS.max_execution_steps,
    );
    *remaining = remaining
        .checked_sub(LIMITS.max_execution_steps)
        .ok_or_else(|| {
            let steps = LIMITS.max_execution_steps;
            Failure("work_limit", format!(
                "QLT reserves {steps} of {SUITE_STEPS} simulator steps for each `probabilities` assertion. Across all files, at most {} fit per run. Split the assertions into separate runs.",
                SUITE_STEPS / steps
            ))
        })?;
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
    Ok(compare_outcomes(
        &actual,
        width,
        weights,
        denominator,
        probabilities,
    ))
}

fn compare_outcomes(
    actual: &BTreeMap<Vec<bool>, f64>,
    width: usize,
    weights: &[u16],
    denominator: u32,
    probabilities: &mut Value,
) -> Option<(String, Value)> {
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
    first
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_supported_outcome_has_its_basis_ordinal_in_comparison_and_json() {
        for width in 1..=8 {
            // Enumerate written keys independently of outcome_bits. Give each
            // key a different weight so no axis permutation is invisible.
            let count = 1usize << width;
            let weights: Vec<u16> = (1..=count as u16).collect();
            let total = weights.iter().copied().map(u32::from).sum::<u32>();
            let mut actual = BTreeMap::new();
            for key in 0..count {
                let bits: Vec<_> = format!("{key:0width$b}")
                    .bytes()
                    .map(|b| b == b'1')
                    .collect();
                let ordinal = bits
                    .iter()
                    .rfold(0usize, |acc, &bit| 2 * acc + usize::from(bit));
                actual.insert(bits, (ordinal + 1) as f64 / f64::from(total));
            }
            let mut probabilities = Value::Null;
            let mismatch = compare_outcomes(&actual, width, &weights, total, &mut probabilities);
            assert_eq!(mismatch, None, "width {width}");
            let entries = probabilities.array().unwrap();
            assert_eq!(entries.len(), count);
            for (value, weight) in entries.iter().zip(weights) {
                let expected = f64::from(weight) / f64::from(total);
                assert_eq!(value.text().unwrap().parse::<f64>().unwrap(), expected);
            }
        }
    }
}
