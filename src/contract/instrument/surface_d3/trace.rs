//! Read the particular accepted Raw operations in this regression. Operations
//! outside this small vocabulary fail the test.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{AcceptedProgram, BasisType, Budget, RawOp};
use crate::contract::{Circuit, exact::Exact};
use crate::ir::SingleGate;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Step {
    Prepare,
    H,
    Cnot(usize, usize),
    Read(usize),
}

pub(super) const METER: usize = 9;

/// Map a local data register back to its patch axes. A new logical wire
/// occupies the meter position only after the preceding readout.
pub(super) fn steps(
    program: &AcceptedProgram,
    axes: &[usize],
    first_bit: usize,
    budget: &mut Budget,
) -> Vec<Step> {
    let raw = program.raw();
    assert!(raw.classical_inputs.is_empty());
    let [input] = raw.quantum_inputs.as_slice() else {
        panic!("expected one data register")
    };
    assert_eq!(input.wires.len(), axes.len());
    let mut owners = BTreeMap::from([(input.token, axes.to_vec())]);
    let mut live_meter = false;
    let mut result = vec![];
    let mut readouts = vec![];
    let mut init = vec![];
    for op in &raw.operations {
        match op {
            RawOp::ClassicalConst { value, output } => init.push((*value, *output)),
            RawOp::PackUnit { output } => {
                owners.insert(*output, vec![]);
            }
            RawOp::LiftBasis {
                input,
                output,
                output_wires,
                table,
            } => {
                assert!(!live_meter);
                assert!(owners.remove(input).unwrap().is_empty());
                assert_eq!(output_wires.len(), 1);
                assert_eq!(table, &[0]);
                live_meter = true;
                owners.insert(*output, vec![METER]);
                result.push(Step::Prepare);
            }
            RawOp::Split {
                input,
                left,
                right,
                left_bits,
            } => {
                let mut wires = owners.remove(input).unwrap();
                owners.insert(*right, wires.split_off(usize::from(*left_bits)));
                owners.insert(*left, wires);
            }
            RawOp::Join {
                left,
                right,
                output,
            } => {
                let mut wires = owners.remove(left).unwrap();
                wires.extend(owners.remove(right).unwrap());
                owners.insert(*output, wires);
            }
            RawOp::Gate {
                gate: SingleGate::H,
                input,
                output,
            } => {
                let wires = owners.remove(input).unwrap();
                assert_eq!(wires, [METER]);
                owners.insert(*output, wires);
                result.push(Step::H);
            }
            RawOp::ApplyUnitary {
                input,
                output,
                steps,
            } => {
                let wires = owners.remove(input).unwrap();
                let [control, target] = wires.as_slice() else {
                    panic!("expected a two-bit coupling")
                };
                // Check the lowered controlled provider, including its phases.
                let pair = BasisType::pair(BasisType::Bit, BasisType::Bit);
                let matrix = Circuit::new(pair, steps.clone())
                    .unwrap()
                    .matrix(budget)
                    .unwrap();
                for (column, image) in [0, 3, 2, 1].into_iter().enumerate() {
                    for row in 0..4 {
                        assert_eq!(
                            matrix.get(row, column),
                            Some(Exact::integer(i128::from(row == image)))
                        );
                    }
                }
                result.push(Step::Cnot(*control, *target));
                owners.insert(*output, wires);
            }
            RawOp::MeasureZ { input, output } => {
                assert!(live_meter);
                assert_eq!(owners.remove(input).unwrap(), [METER]);
                live_meter = false;
                result.push(Step::Read(first_bit + readouts.len()));
                readouts.push(*output);
            }
            other => panic!("unexpected Raw step {other:?}"),
        }
    }
    assert!(!live_meter);
    let [output] = program.output_ports() else {
        panic!("expected one residual register")
    };
    assert_eq!(owners.remove(&output.token).unwrap(), axes);
    assert!(owners.is_empty());
    assert_eq!(output.wires, input.wires);
    if axes.len() == 9 {
        assert_eq!(
            init.iter().map(|(value, _)| *value).collect::<Vec<_>>(),
            [false, false, false, false, false, false, false, false, true]
        );
        readouts.push(init[8].1);
    } else {
        assert!(init.is_empty());
    }
    assert_eq!(raw.classical_outputs, readouts);
    result
}
