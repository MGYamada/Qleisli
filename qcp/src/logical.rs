//! Structural profiling of straight-line logical gates in checked Raw IR.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::collections::BTreeMap;

use super::{Assurance, CheckedSubject, DRAFT_REPORT_VERSION, Error, Observation, SubjectIdentity};
use crate::contract::exact::Budget;
use crate::ir::{Effect, RawOp, TokenId};

pub const MAX_WIDTH: usize = 16;
pub const MAX_WORK: usize = 8192;
pub const PROFILE: &str = "straight-line-logical-v1";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Metric<T> {
    Value(T),
    Unavailable(&'static str),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LogicalMetrics {
    pub primitive_operations: u64,
    pub logical_width: u64,
    pub dependency_depth: u64,
    pub target_t_count: Metric<u64>,
}

/// Count direct gate occurrences and their dependency depth. Split, join and
/// width-zero ownership steps preserve the logical wires and cost zero gates.
pub fn profile(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
) -> Result<Observation<LogicalMetrics>, Error> {
    subject.require(expected)?;
    let raw = subject.program.raw();
    if subject.program.derived_effect() != Effect::Unitary
        || !raw.classical_inputs.is_empty()
        || !raw.classical_outputs.is_empty()
    {
        return Err(Error::Unsupported(
            "expected a straight-line unitary circuit",
        ));
    }
    if work_limit > MAX_WORK {
        return Err(Error::WorkLimit);
    }
    let mut budget = Budget::new(work_limit);
    budget
        .charge(raw.quantum_inputs.len())
        .map_err(|_| Error::WorkLimit)?;
    let width = raw
        .quantum_inputs
        .iter()
        .map(|port| port.wires.len())
        .sum::<usize>();
    if width > MAX_WIDTH {
        return Err(Error::Unsupported(
            "logical width exceeds the prototype profile",
        ));
    }
    budget
        .charge(width + raw.operations.len())
        .map_err(|_| Error::WorkLimit)?;

    let mut state = LogicalLayers {
        registers: BTreeMap::new(),
        last_layer: vec![0; width],
        gates: 0,
    };
    let mut next = 0;
    for port in &raw.quantum_inputs {
        let end = next + port.wires.len();
        state.registers.insert(port.token, (next..end).collect());
        next = end;
    }
    for operation in &raw.operations {
        state.visit(operation)?;
    }
    Ok(Observation {
        draft_version: DRAFT_REPORT_VERSION,
        subject: subject.identity().clone(),
        tool_id: "qcp",
        analysis_profile: PROFILE,
        assurance: Assurance::StructuralMeasurement,
        reference_sha256: None,
        work_limit,
        work_used: work_limit - budget.remaining(),
        result: LogicalMetrics {
            primitive_operations: state.gates,
            logical_width: width as u64,
            dependency_depth: state.last_layer.into_iter().max().unwrap_or(0),
            target_t_count: Metric::Unavailable("requires a target decomposition"),
        },
    })
}

struct LogicalLayers {
    registers: BTreeMap<TokenId, Vec<usize>>,
    last_layer: Vec<u64>,
    gates: u64,
}

impl LogicalLayers {
    fn take(&mut self, token: TokenId) -> Vec<usize> {
        self.registers.remove(&token).expect("live checked owner")
    }

    fn gate<const N: usize>(&mut self, inputs: [TokenId; N], outputs: [TokenId; N]) {
        let registers = inputs.map(|input| self.take(input));
        let layer = registers
            .iter()
            .flatten()
            .map(|&wire| self.last_layer[wire])
            .max()
            .expect("checked gate touches at least one wire")
            + 1;
        for (output, register) in outputs.into_iter().zip(registers) {
            for &wire in &register {
                self.last_layer[wire] = layer;
            }
            self.registers.insert(output, register);
        }
        self.gates += 1;
    }

    fn visit(&mut self, operation: &RawOp) -> Result<(), Error> {
        match *operation {
            RawOp::Gate { input, output, .. } => self.gate([input], [output]),
            RawOp::Cnot {
                control,
                target,
                control_out,
                target_out,
            } => {
                self.gate([control, target], [control_out, target_out]);
            }
            RawOp::Toffoli {
                control_a,
                control_b,
                target,
                control_a_out,
                control_b_out,
                target_out,
            } => self.gate(
                [control_a, control_b, target],
                [control_a_out, control_b_out, target_out],
            ),
            RawOp::Split {
                input,
                left,
                right,
                left_bits,
            } => {
                let mut low = self.take(input);
                let high = low.split_off(usize::from(left_bits));
                self.registers.insert(left, low);
                self.registers.insert(right, high);
            }
            RawOp::Join {
                left,
                right,
                output,
            } => {
                let mut combined = self.take(left);
                combined.extend(self.take(right));
                self.registers.insert(output, combined);
            }
            RawOp::PackUnit { output } => {
                self.registers.insert(output, Vec::new());
            }
            RawOp::UnpackUnit { input } => {
                self.take(input);
            }
            _ => return Err(Error::Unsupported("operation has no prototype depth rule")),
        }
        Ok(())
    }
}
