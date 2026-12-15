//! Non-authoritative execution metadata prepared before native acceptance.
//! This maps token coordinates; it does not check liveness, freshness, effects,
//! equations, separability, controls or basis-table injectivity.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::{Error, Result};
use crate::interchange::MAX_NODES;
use crate::ir::*;
use std::collections::BTreeMap;
use std::rc::Rc;

// Branch arms can refer to the same input tokens. Share unchanged lists
// across token names and charge every materialized coordinate before copying.
type Coordinates = BTreeMap<TokenId, Rc<[WireId]>>;

struct WireBudget(usize);

impl WireBudget {
    fn charge(&mut self, width: usize) -> Result<()> {
        if width > usize::from(u8::MAX) {
            return Err(Error::limit("native metadata exceeds the port width limit"));
        }
        self.0 = self
            .0
            .checked_sub(width)
            .ok_or_else(|| Error::limit("native metadata coordinate limit exceeded"))?;
        Ok(())
    }

    fn copy(&mut self, wires: &[WireId]) -> Result<Rc<[WireId]>> {
        self.charge(wires.len())?;
        Ok(Rc::from(wires))
    }
}

pub(super) fn metadata(program: &RawProgram) -> Result<(Effect, Vec<QuantumPort>)> {
    metadata_with_budget(program, &mut WireBudget(MAX_NODES))
}

fn metadata_with_budget(
    program: &RawProgram,
    budget: &mut WireBudget,
) -> Result<(Effect, Vec<QuantumPort>)> {
    let mut coordinates = Coordinates::new();
    for port in &program.quantum_inputs {
        coordinates.insert(port.token, budget.copy(&port.wires)?);
    }
    fn wires(map: &Coordinates, token: TokenId) -> Result<Rc<[WireId]>> {
        map.get(&token)
            .cloned()
            .ok_or_else(|| Error::format("native execution view has no token coordinates"))
    }
    fn visit(ops: &[RawOp], map: &mut Coordinates, budget: &mut WireBudget) -> Result<Effect> {
        let mut effect = Effect::Unitary;
        for op in ops {
            match op {
                RawOp::PackUnit { output } => {
                    map.insert(*output, Rc::from([]));
                }
                RawOp::UnpackUnit { input } => {
                    wires(map, *input)?;
                }
                RawOp::ApplyUnitary { input, output, .. } | RawOp::Gate { input, output, .. } => {
                    map.insert(*output, wires(map, *input)?);
                }
                RawOp::CertifiedCompute {
                    source, source_out, ..
                }
                | RawOp::StructuralCompute {
                    source, source_out, ..
                } => {
                    map.insert(*source_out, wires(map, *source)?);
                }
                RawOp::Init0 { output, wire } => {
                    map.insert(*output, budget.copy(&[*wire])?);
                    effect = effect.max(Effect::Isometry);
                }
                RawOp::Reset {
                    output, fresh_wire, ..
                } => {
                    map.insert(*output, budget.copy(&[*fresh_wire])?);
                    effect = Effect::Observe;
                }
                RawOp::Cnot {
                    control,
                    target,
                    control_out,
                    target_out,
                }
                | RawOp::QuantumIf {
                    control,
                    target,
                    control_out,
                    target_out,
                    ..
                } => {
                    map.insert(*control_out, wires(map, *control)?);
                    map.insert(*target_out, wires(map, *target)?);
                }
                RawOp::Toffoli {
                    control_a,
                    control_b,
                    target,
                    control_a_out,
                    control_b_out,
                    target_out,
                } => {
                    for (input, output) in [
                        (control_a, control_a_out),
                        (control_b, control_b_out),
                        (target, target_out),
                    ] {
                        map.insert(*output, wires(map, *input)?);
                    }
                }
                RawOp::Split {
                    input,
                    left,
                    right,
                    left_bits,
                } => {
                    let source = wires(map, *input)?;
                    let split = usize::from(*left_bits);
                    let (left_wires, right_wires) = source
                        .split_at_checked(split)
                        .ok_or_else(|| Error::format("native split view exceeds coordinates"))?;
                    map.insert(*left, budget.copy(left_wires)?);
                    map.insert(*right, budget.copy(right_wires)?);
                }
                RawOp::Join {
                    left,
                    right,
                    output,
                } => {
                    let left = wires(map, *left)?;
                    let right = wires(map, *right)?;
                    // Both inputs have already passed the u8 width check.
                    budget.charge(left.len() + right.len())?;
                    map.insert(*output, left.iter().chain(right.iter()).copied().collect());
                }
                RawOp::LiftBasis {
                    input,
                    output,
                    output_wires,
                    ..
                } => {
                    if wires(map, *input)?.len() != output_wires.len() {
                        effect = effect.max(Effect::Isometry);
                    }
                    map.insert(*output, budget.copy(output_wires)?);
                }
                RawOp::MeasureZ { .. } | RawOp::Discard { .. } => {
                    effect = Effect::Observe;
                }
                RawOp::ClassicalBranch {
                    then_ops,
                    else_ops,
                    quantum_phis,
                    ..
                } => {
                    effect = effect
                        .max(visit(then_ops, map, budget)?)
                        .max(visit(else_ops, map, budget)?);
                    for phi in quantum_phis {
                        map.insert(phi.output, budget.copy(&phi.output_wires)?);
                    }
                }
                RawOp::ComputeUseUncompute {
                    source,
                    source_out,
                    targets,
                    ..
                } => {
                    map.insert(*source_out, wires(map, *source)?);
                    for t in targets {
                        map.insert(t.output, wires(map, t.input)?);
                    }
                }
                RawOp::ClassicalConst { .. }
                | RawOp::ClassicalNot { .. }
                | RawOp::ClassicalXor { .. }
                | RawOp::ClassicalAnd { .. } => {}
            }
        }
        Ok(effect)
    }
    let effect = visit(&program.operations, &mut coordinates, budget)?;
    let ports = program
        .quantum_outputs
        .iter()
        .map(|&token| {
            let wires = wires(&coordinates, token)?;
            budget.charge(wires.len())?;
            let bits = u8::try_from(wires.len())
                .map_err(|_| Error::format("native output shape exceeds representation"))?;
            Ok(QuantumPort {
                token,
                wires: wires.to_vec(),
                shape: BasisShape { bits },
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok((effect, ports))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root(bits: u8, operations: Vec<RawOp>, output: TokenId) -> RawProgram {
        RawProgram {
            quantum_inputs: vec![QuantumPort {
                token: TokenId(0),
                wires: (0..u32::from(bits)).map(WireId).collect(),
                shape: BasisShape { bits },
            }],
            classical_inputs: vec![],
            operations,
            quantum_outputs: vec![output],
            classical_outputs: vec![],
            declared_effect: Effect::Unitary,
        }
    }

    #[test]
    fn self_joins_stop_before_materializing_an_oversized_port() {
        let operations = (0..12)
            .map(|i| RawOp::Join {
                left: TokenId(i),
                right: TokenId(i),
                output: TokenId(i + 1),
            })
            .collect();
        let mut budget = WireBudget(1024);
        let error =
            metadata_with_budget(&root(1, operations, TokenId(12)), &mut budget).unwrap_err();
        assert_eq!(error.code, "limit");
        assert!(error.message.contains("port width"));
        // The last allocated list has 128 entries. No 256-entry list is built.
        assert_eq!(budget.0, 1024 - 255);
    }

    #[test]
    fn long_wide_gate_chain_only_materializes_input_and_return_coordinates() {
        let operations = (0..1024)
            .map(|i| RawOp::ApplyUnitary {
                input: TokenId(i),
                output: TokenId(i + 1),
                steps: vec![],
            })
            .collect();
        let program = root(255, operations, TokenId(1024));
        let mut budget = WireBudget(2 * 255);
        let (effect, ports) = metadata_with_budget(&program, &mut budget).unwrap();
        assert_eq!(effect, Effect::Unitary);
        assert_eq!(ports[0].wires, program.quantum_inputs[0].wires);
        assert_eq!(budget.0, 0);
        let error = metadata_with_budget(&program, &mut WireBudget(2 * 255 - 1)).unwrap_err();
        assert_eq!(error.code, "limit");
    }

    #[test]
    fn both_branch_arms_and_returned_ports_share_one_coordinate_budget() {
        let split = |left, right| RawOp::Split {
            input: TokenId(0),
            left: TokenId(left),
            right: TokenId(right),
            left_bits: 1,
        };
        let branch = RawOp::ClassicalBranch {
            condition: ClassicalId(0),
            then_ops: vec![split(1, 2)],
            else_ops: vec![split(3, 4)],
            quantum_phis: vec![QuantumPhi {
                then_token: TokenId(1),
                else_token: TokenId(3),
                output: TokenId(5),
                output_wires: vec![WireId(0)],
            }],
            classical_phis: vec![],
        };
        let program = root(2, vec![branch], TokenId(5));
        let mut budget = WireBudget(2 + 2 + 2 + 1);
        let error = metadata_with_budget(&program, &mut budget).unwrap_err();
        assert_eq!(error.code, "limit");
        assert_eq!(budget.0, 0);
        metadata_with_budget(&program, &mut WireBudget(8)).unwrap();
    }
}
