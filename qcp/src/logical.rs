//! Structural profiling of straight-line logical gates in checked Raw IR.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::collections::BTreeMap;

use super::{Assurance, CheckedSubject, DRAFT_REPORT_VERSION, Error, Observation, SubjectIdentity};
use crate::contract::exact::Budget;
use crate::ir::{
    Effect, ProtectedBit, ProtectedRegion, ProtectedUse, RawOp, TargetTransition, TokenId, WireId,
};

pub const LIFETIME_PROFILE: &str = "raw-workspace-v1";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lifetime {
    pub operation: usize,
    pub wire: WireId,
    pub slot: usize,
    pub first_layer: u64,
    pub last_layer: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WorkspaceMetrics {
    pub data_width: usize,
    pub peak_live: usize,
    pub peak_workspace: usize,
    pub dependency_depth: u64,
    pub logical_actions: u64,
    pub lifetimes: Vec<Lifetime>,
    pub expected_depth: Metric<u64>,
}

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
    let (state, work_used) = measure(subject, expected, work_limit, false)?;
    Ok(Observation {
        draft_version: DRAFT_REPORT_VERSION,
        subject: subject.identity().clone(),
        tool_id: "qcp",
        analysis_profile: PROFILE,
        assurance: Assurance::StructuralMeasurement,
        reference_sha256: None,
        work_limit,
        work_used,
        result: LogicalMetrics {
            primitive_operations: state.gates,
            logical_width: state.width as u64,
            dependency_depth: state.last_layer.into_iter().max().unwrap_or(0),
            target_t_count: Metric::Unavailable("requires a target decomposition"),
        },
    })
}

/// Track one reusable bank of workspace slots. A compute and its inverse
/// each count as one logical table action, independent of synthesis cost.
pub fn lifetimes(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
) -> Result<Observation<WorkspaceMetrics>, Error> {
    let (state, work_used) = measure(subject, expected, work_limit, true)?;
    Ok(Observation {
        draft_version: DRAFT_REPORT_VERSION,
        subject: subject.identity().clone(),
        tool_id: "qcp",
        analysis_profile: LIFETIME_PROFILE,
        assurance: Assurance::StructuralMeasurement,
        reference_sha256: None,
        work_limit,
        work_used,
        result: WorkspaceMetrics {
            data_width: state.width,
            peak_live: state.last_layer.len(),
            peak_workspace: state.last_layer.len() - state.width,
            dependency_depth: state.last_layer.into_iter().max().unwrap_or(0),
            logical_actions: state.gates,
            lifetimes: state.lifetimes,
            expected_depth: Metric::Unavailable("no branch probability model"),
        },
    })
}

fn measure(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
    workspace: bool,
) -> Result<(LogicalLayers, usize), Error> {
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
        width,
        lifetimes: Vec::new(),
    };
    let mut next = 0;
    for port in &raw.quantum_inputs {
        let end = next + port.wires.len();
        state.registers.insert(port.token, (next..end).collect());
        next = end;
    }
    for (index, operation) in raw.operations.iter().enumerate() {
        match operation {
            RawOp::ComputeUseUncompute {
                source,
                source_out,
                ancilla_wires,
                targets,
                use_ops,
                ..
            } if workspace => {
                budget
                    .charge(ancilla_wires.len() + targets.len() + use_ops.len())
                    .map_err(|_| Error::WorkLimit)?;
                let data = state.take(*source);
                state.compute(index, &data, ancilla_wires, targets, use_ops, &mut budget)?;
                state.registers.insert(*source_out, data);
            }
            RawOp::ClassicalBranch { .. } | RawOp::QuantumIf { .. } => {
                return Err(Error::Unsupported(
                    "branch-dependent scheduling is unavailable",
                ));
            }
            _ => state.visit(operation)?,
        }
    }
    Ok((state, work_limit - budget.remaining()))
}

struct LogicalLayers {
    registers: BTreeMap<TokenId, Vec<usize>>,
    last_layer: Vec<u64>,
    gates: u64,
    width: usize,
    lifetimes: Vec<Lifetime>,
}

impl LogicalLayers {
    fn take(&mut self, token: TokenId) -> Vec<usize> {
        self.registers.remove(&token).expect("live checked owner")
    }

    fn schedule(&mut self, wires: &[usize]) -> Result<u64, Error> {
        let layer = wires
            .iter()
            .map(|&i| self.last_layer[i])
            .max()
            .ok_or(Error::Unsupported("a scalar action has no wire schedule"))?
            .checked_add(1)
            .ok_or(Error::WorkLimit)?;
        self.gates = self.gates.checked_add(1).ok_or(Error::WorkLimit)?;
        for &i in wires {
            self.last_layer[i] = layer;
        }
        Ok(layer)
    }

    fn gate<const N: usize>(
        &mut self,
        inputs: [TokenId; N],
        outputs: [TokenId; N],
    ) -> Result<(), Error> {
        let registers = inputs.map(|input| self.take(input));
        self.schedule(&registers.iter().flatten().copied().collect::<Vec<_>>())?;
        self.registers.extend(outputs.into_iter().zip(registers));
        Ok(())
    }

    fn compute(
        &mut self,
        operation: usize,
        data: &[usize],
        ancillas: &[WireId],
        targets: &[TargetTransition],
        uses: &[ProtectedUse],
        budget: &mut Budget,
    ) -> Result<(), Error> {
        let peak = self
            .width
            .checked_add(ancillas.len())
            .ok_or(Error::WorkLimit)?;
        if peak > MAX_WIDTH {
            return Err(Error::Unsupported(
                "live width exceeds the workspace profile",
            ));
        }
        let width = self.width;
        self.last_layer.resize(peak.max(self.last_layer.len()), 0);
        let protected = |bit: ProtectedBit| match bit.region {
            ProtectedRegion::Source => data[usize::from(bit.index)],
            ProtectedRegion::Ancilla => width + usize::from(bit.index),
        };
        let axes = data.iter().copied().chain(width..peak).collect::<Vec<_>>();
        let target_registers = targets
            .iter()
            .map(|t| self.take(t.input))
            .collect::<Vec<_>>();
        let first_layer = self.schedule(&axes)?;
        for usage in uses {
            let mut touched = Vec::new();
            match usage {
                ProtectedUse::ProtectedGate { bit, .. } => touched.push(protected(*bit)),
                ProtectedUse::ControlledTargetGate { controls, .. }
                | ProtectedUse::ControlledPhase { controls, .. } => {
                    budget
                        .charge(controls.len())
                        .map_err(|_| Error::WorkLimit)?;
                    touched.extend(controls.iter().map(|c| protected(c.bit)));
                    if let ProtectedUse::ControlledTargetGate { target_index, .. } = usage {
                        touched.extend_from_slice(&target_registers[*target_index]);
                    }
                }
            }
            self.schedule(&touched)?;
        }
        let last_layer = self.schedule(&axes)?;
        for (target, register) in targets.iter().zip(target_registers) {
            self.registers.insert(target.output, register);
        }
        for (slot, &wire) in ancillas.iter().enumerate() {
            self.lifetimes.push(Lifetime {
                operation,
                wire,
                slot,
                first_layer,
                last_layer,
            });
        }
        Ok(())
    }

    fn visit(&mut self, operation: &RawOp) -> Result<(), Error> {
        match *operation {
            RawOp::Gate { input, output, .. } => self.gate([input], [output])?,
            RawOp::Cnot {
                control,
                target,
                control_out,
                target_out,
            } => {
                self.gate([control, target], [control_out, target_out])?;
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
            )?,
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

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn refuse_depth_and_action_overflow() {
        let mut state = LogicalLayers {
            width: 1,
            registers: BTreeMap::new(),
            gates: 0,
            last_layer: vec![u64::MAX],
            lifetimes: vec![],
        };
        assert!(matches!(state.schedule(&[0]), Err(Error::WorkLimit)));
        state.last_layer[0] = 0;
        state.gates = u64::MAX;
        assert!(matches!(state.schedule(&[0]), Err(Error::WorkLimit)));
    }
}
