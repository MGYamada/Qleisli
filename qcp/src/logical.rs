//! Structural profiling of straight-line logical gates in checked Raw IR.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::collections::BTreeMap;

use super::{Assurance, CheckedSubject, DRAFT_REPORT_VERSION, Error, Observation, SubjectIdentity};
use crate::contract::exact::Budget;
use crate::ir::{
    CircuitAction, CircuitStep, Effect, ProtectedBit, ProtectedRegion, ProtectedUse, RawOp,
    TargetTransition, TokenId, WireId,
};

pub const LIFETIME_PROFILE: &str = "raw-workspace-v1";
pub(super) const FINITE_PROFILE: &str = "finite-logical-v1";
pub(super) const SCALAR_ACTION: &str = "a scalar action has no wire schedule";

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

/// Track one reusable bank of workspace slots. Count one action per table
/// or literal structural XOR step, independent of synthesis cost.
pub fn lifetimes(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
) -> Result<Observation<WorkspaceMetrics>, Error> {
    scheduled(subject, expected, work_limit, LIFETIME_PROFILE)
}

/// A finite implementation has logical actions instead of compact hierarchy
/// nodes. Keep the same wire schedule, including every scratch interval.
pub(super) fn finite_logical(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
) -> Result<Observation<WorkspaceMetrics>, Error> {
    scheduled(subject, expected, work_limit, FINITE_PROFILE)
}

fn scheduled(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    work_limit: usize,
    profile: &'static str,
) -> Result<Observation<WorkspaceMetrics>, Error> {
    let (state, work_used) = measure(subject, expected, work_limit, true)?;
    Ok(Observation {
        draft_version: DRAFT_REPORT_VERSION,
        subject: subject.identity().clone(),
        tool_id: "qcp",
        analysis_profile: profile,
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
    let mut budget = Budget::new(work_limit).observed("qcp_logical");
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
            RawOp::LiftBasis {
                input,
                output,
                output_wires,
                ..
            } if workspace => {
                let data = state.take(*input);
                if data.len() != output_wires.len() {
                    return Err(Error::Unsupported("expected a width-preserving basis map"));
                }
                // The only reversible zero-width table is the identity.
                if !data.is_empty() {
                    state.schedule(&data)?;
                }
                state.registers.insert(*output, data);
            }
            RawOp::ApplyUnitary {
                input,
                output,
                steps,
            } if workspace => {
                let data = state.take(*input);
                state.circuit(&data, &[], steps, false, &mut budget)?;
                state.registers.insert(*output, data);
            }
            RawOp::ComputeUseUncompute {
                source,
                source_out,
                ancilla_wires,
                targets,
                use_ops,
                ..
            } if workspace => {
                let scope = Scope {
                    ancillas: ancilla_wires,
                    targets,
                    uses: use_ops,
                    circuits: None,
                };
                state.compute(index, *source, *source_out, scope, &mut budget)?;
            }
            RawOp::StructuralCompute {
                source,
                source_out,
                scratch,
                forward,
                inverse,
                uses,
            } if workspace => {
                let scope = Scope {
                    ancillas: std::slice::from_ref(scratch),
                    targets: &[],
                    uses,
                    circuits: Some((forward, inverse)),
                };
                state.compute(index, *source, *source_out, scope, &mut budget)?;
            }
            _ => state.visit(operation)?,
        }
    }
    Ok((state, work_limit - budget.remaining()))
}

struct Scope<'a> {
    ancillas: &'a [WireId],
    targets: &'a [TargetTransition],
    uses: &'a [ProtectedUse],
    circuits: Option<(&'a [CircuitStep], &'a [CircuitStep])>,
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
            .ok_or(Error::Unsupported(SCALAR_ACTION))?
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

    // The native-bound implementation circuit uses local coordinates. Every
    // gate in a controlled call depends on the enclosing controls. Adjoint
    // reverses the order at each level, without changing the touched wires.
    fn circuit(
        &mut self,
        data: &[usize],
        outer: &[usize],
        steps: &[CircuitStep],
        inverse: bool,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        budget.charge(steps.len()).map_err(|_| Error::WorkLimit)?;
        for i in 0..steps.len() {
            let step = &steps[if inverse { steps.len() - 1 - i } else { i }];
            let indices = match &step.action {
                CircuitAction::Hadamard { target } => std::slice::from_ref(target),
                CircuitAction::Monomial { indices, .. }
                | CircuitAction::Contract { indices, .. } => indices.as_slice(),
            };
            budget
                .charge(outer.len() + step.controls.len() + indices.len())
                .map_err(|_| Error::WorkLimit)?;
            let mut touched = outer.to_vec();
            touched.extend(step.controls.iter().map(|c| data[c.index]));
            let targets = indices.iter().map(|&axis| data[axis]);
            if let CircuitAction::Contract {
                evidence, adjoint, ..
            } = &step.action
            {
                // Circuit extraction can replace a compute scope with its
                // logical action. Never use that to report zero workspace.
                let body = &evidence.implementation().operations;
                budget.charge(body.len()).map_err(|_| Error::WorkLimit)?;
                if !body.iter().all(|op| {
                    matches!(
                        op,
                        RawOp::Gate { .. }
                            | RawOp::Cnot { .. }
                            | RawOp::Toffoli { .. }
                            | RawOp::LiftBasis { .. }
                            | RawOp::ApplyUnitary { .. }
                            | RawOp::Split { .. }
                            | RawOp::Join { .. }
                            | RawOp::PackUnit { .. }
                            | RawOp::UnpackUnit { .. }
                    )
                }) {
                    return Err(Error::Unsupported(
                        "contract scheduling requires a straight-line body without workspace",
                    ));
                }
                self.circuit(
                    &targets.collect::<Vec<_>>(),
                    &touched,
                    evidence.circuit().steps(),
                    inverse ^ adjoint,
                    budget,
                )?;
            } else {
                touched.extend(targets);
                self.schedule(&touched)?;
            }
        }
        Ok(())
    }

    // StructuralXor uses source-local control indices and toggles the last
    // axis (scratch). Every step therefore shares a dependency on slot zero.
    fn xor_layers(
        &mut self,
        data: &[usize],
        steps: &[CircuitStep],
        budget: &mut Budget,
    ) -> Result<(u64, u64), Error> {
        budget.charge(steps.len()).map_err(|_| Error::WorkLimit)?;
        let mut first = None;
        for step in steps {
            if !matches!(&step.action, CircuitAction::Monomial { indices, .. }
                if indices.as_slice() == [data.len()])
            {
                return Err(Error::Unsupported("expected a structural scratch toggle"));
            }
            budget
                .charge(step.controls.len() + 1)
                .map_err(|_| Error::WorkLimit)?;
            let mut touched = vec![self.width];
            for control in &step.controls {
                touched.push(*data.get(control.index).ok_or(Error::Unsupported(
                    "expected a source control in a structural compute",
                ))?);
            }
            let layer = self.schedule(&touched)?;
            first.get_or_insert(layer);
        }
        let first = first.ok_or(Error::Unsupported("empty structural XOR circuit"))?;
        Ok((first, self.last_layer[self.width]))
    }

    fn compute(
        &mut self,
        operation: usize,
        source: TokenId,
        source_out: TokenId,
        scope: Scope<'_>,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        let Scope {
            ancillas,
            targets,
            uses,
            circuits,
        } = scope;
        budget
            .charge(ancillas.len() + targets.len() + uses.len())
            .map_err(|_| Error::WorkLimit)?;
        let data = self.take(source);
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
        let first_layer = match circuits {
            Some((forward, _)) => self.xor_layers(&data, forward, budget)?.0,
            None => self.schedule(&axes)?,
        };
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
        let last_layer = match circuits {
            Some((_, inverse)) => self.xor_layers(&data, inverse, budget)?.1,
            None => self.schedule(&axes)?,
        };
        self.registers.insert(source_out, data);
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
            RawOp::ClassicalBranch { .. } | RawOp::QuantumIf { .. } => {
                return Err(Error::Unsupported(
                    "branch-dependent scheduling is unavailable",
                ));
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
    fn raw_quantum_if_refuses_branch_dependent_scheduling() {
        let mut state = LogicalLayers {
            width: 2,
            registers: BTreeMap::from([(TokenId(0), vec![0]), (TokenId(1), vec![1])]),
            last_layer: vec![0, 0],
            gates: 0,
            lifetimes: vec![],
        };
        let branch = RawOp::QuantumIf {
            control: TokenId(0),
            target: TokenId(1),
            control_out: TokenId(2),
            target_out: TokenId(3),
            zero_ops: vec![],
            one_ops: vec![],
        };
        assert!(matches!(
            state.visit(&branch),
            Err(Error::Unsupported(
                "branch-dependent scheduling is unavailable"
            ))
        ));
        assert_eq!(state.gates, 0);
        assert_eq!(state.last_layer, [0, 0]);
    }

    #[test]
    fn structural_depth_tracks_remapped_controls_and_prior_scratch_use() {
        let mut state = LogicalLayers {
            width: 3,
            registers: BTreeMap::new(),
            gates: 0,
            last_layer: vec![4, 1, 9, 2],
            lifetimes: vec![],
        };
        let toggle = |index| CircuitStep {
            controls: vec![crate::ir::BitControl {
                index,
                when_one: true,
            }],
            action: CircuitAction::Monomial {
                indices: vec![3],
                permutation: vec![1, 0],
                phases: vec![0, 0],
            },
        };
        let mut budget = Budget::new(6);
        let data = [1, 0, 2];
        assert!(matches!(
            state.xor_layers(&data, &[], &mut budget),
            Err(Error::Unsupported(_))
        ));
        let layers = state
            .xor_layers(&data, &[toggle(0), toggle(1)], &mut budget)
            .unwrap();
        assert_eq!(layers, (3, 5));
        assert_eq!(state.last_layer, [5, 3, 9, 5]);
        assert_eq!(budget.remaining(), 0);
        assert!(matches!(
            state.xor_layers(&data, &[toggle(0), toggle(1)], &mut Budget::new(5)),
            Err(Error::WorkLimit)
        ));
    }

    #[test]
    fn circuit_charges_remapped_and_enclosing_controls_before_scheduling() {
        let mut state = LogicalLayers {
            width: 4,
            registers: BTreeMap::new(),
            last_layer: vec![3, 15, 4, 7],
            gates: 0,
            lifetimes: vec![],
        };
        let step = CircuitStep {
            controls: vec![crate::ir::BitControl {
                index: 1,
                when_one: false,
            }],
            action: CircuitAction::Hadamard { target: 0 },
        };
        let steps = std::slice::from_ref(&step);
        assert!(matches!(
            state.circuit(&[2, 0], &[3], steps, false, &mut Budget::new(3)),
            Err(Error::WorkLimit)
        ));
        assert_eq!(state.gates, 0);
        let mut budget = Budget::new(4);
        state
            .circuit(&[2, 0], &[3], steps, false, &mut budget)
            .unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!(state.gates, 1);
        assert_eq!(state.last_layer, [8, 15, 8, 8]);
    }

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
