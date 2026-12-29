use super::{InteropError, InteropErrorKind, MAX_GATES, MAX_OPERATIONS, MAX_QUBITS};
use crate::AcceptedProgram;
use crate::interchange::{carrier::Atom, runtime_root};
use crate::ir::*;
use crate::sim::ExecutableProgram;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Gate {
    H,
    X,
    Y,
    Z,
    S,
    Sdg,
    T,
    Tdg,
    Cx,
    Cz,
    Swap,
    Ccx,
}

impl Gate {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "h" => Self::H,
            "x" => Self::X,
            "y" => Self::Y,
            "z" => Self::Z,
            "s" => Self::S,
            "sdg" => Self::Sdg,
            "t" => Self::T,
            "tdg" => Self::Tdg,
            "cx" => Self::Cx,
            "cz" => Self::Cz,
            "swap" => Self::Swap,
            "ccx" => Self::Ccx,
            _ => return None,
        })
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::H => "h",
            Self::X => "x",
            Self::Y => "y",
            Self::Z => "z",
            Self::S => "s",
            Self::Sdg => "sdg",
            Self::T => "t",
            Self::Tdg => "tdg",
            Self::Cx => "cx",
            Self::Cz => "cz",
            Self::Swap => "swap",
            Self::Ccx => "ccx",
        }
    }
    pub fn arity(self) -> usize {
        match self {
            Self::Cx | Self::Cz | Self::Swap => 2,
            Self::Ccx => 3,
            _ => 1,
        }
    }
    pub(super) fn single(gate: SingleGate) -> Self {
        match gate {
            SingleGate::H => Self::H,
            SingleGate::X => Self::X,
            SingleGate::Z => Self::Z,
            SingleGate::T => Self::T,
        }
    }
    pub fn step(self) -> CircuitStep {
        let (indices, permutation, phases) = match self {
            Self::H => {
                return CircuitStep {
                    controls: vec![],
                    action: CircuitAction::Hadamard { target: 0 },
                };
            }
            Self::X | Self::Cx | Self::Ccx => (vec![self.arity() - 1], vec![1, 0], vec![0, 0]),
            Self::Y => (vec![0], vec![1, 0], vec![2, 6]),
            Self::Z | Self::Cz => (vec![self.arity() - 1], vec![0, 1], vec![0, 4]),
            Self::S => (vec![0], vec![0, 1], vec![0, 2]),
            Self::Sdg => (vec![0], vec![0, 1], vec![0, 6]),
            Self::T => (vec![0], vec![0, 1], vec![0, 1]),
            Self::Tdg => (vec![0], vec![0, 1], vec![0, 7]),
            Self::Swap => (vec![0, 1], vec![0, 2, 1, 3], vec![0; 4]),
        };
        let controls = match self {
            Self::Cx | Self::Cz | Self::Ccx => (0..self.arity() - 1)
                .map(|index| BitControl {
                    index,
                    when_one: true,
                })
                .collect(),
            _ => vec![],
        };
        CircuitStep {
            controls,
            action: CircuitAction::Monomial {
                indices,
                permutation,
                phases,
            },
        }
    }
}

pub(super) struct GateOp {
    pub gate: Gate,
    pub wires: Vec<usize>,
}
pub(super) struct TerminalCircuit {
    pub qubits: usize,
    pub gates: Vec<GateOp>,
    /// Physical qubits in visible result order. Hidden terminal results trace out.
    pub measurements: Vec<usize>,
}

impl TerminalCircuit {
    /// Target qubits start in zero; allocation never reuses an earlier axis.
    /// Both original Init0 and a singleton coefficient-+1 lift use this bound.
    fn allocate_zero(&mut self) -> Result<usize, InteropError> {
        if self.qubits >= MAX_QUBITS {
            return Err(InteropError::limit("at most 12 allocated qubits"));
        }
        let axis = self.qubits;
        self.qubits += 1;
        Ok(axis)
    }
    pub fn push(&mut self, gate: Gate, wires: Vec<usize>) -> Result<(), InteropError> {
        if self.gates.len() >= MAX_GATES {
            return Err(InteropError::limit("at most 4096 gates"));
        }
        if wires.len() != gate.arity()
            || wires.iter().any(|&q| q >= self.qubits)
            || wires.iter().collect::<BTreeSet<_>>().len() != wires.len()
        {
            return Err(InteropError::unsupported(
                "gate operands must be distinct in-range qubits of the required arity",
            ));
        }
        self.gates.push(GateOp { gate, wires });
        Ok(())
    }
    pub fn lower_with_kernel(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<AcceptedProgram, InteropError> {
        let mut operations = Vec::new();
        let mut next = 0u32;
        let mut fresh = || {
            let id = TokenId(next);
            next += 1;
            id
        };
        let mut owners = Vec::new();
        for q in 0..self.qubits {
            let output = fresh();
            operations.push(RawOp::Init0 {
                output,
                wire: WireId(q as u32),
            });
            owners.push(Some(output));
        }
        for op in &self.gates {
            let mut input = owners[op.wires[0]].take().expect("profile owner");
            for &q in &op.wires[1..] {
                let output = fresh();
                operations.push(RawOp::Join {
                    left: input,
                    right: owners[q].take().expect("profile owner"),
                    output,
                });
                input = output;
            }
            let output = fresh();
            operations.push(RawOp::ApplyUnitary {
                input,
                output,
                steps: vec![op.gate.step()],
            });
            let mut input = output;
            for i in (1..op.wires.len()).rev() {
                let left = fresh();
                let right = fresh();
                operations.push(RawOp::Split {
                    input,
                    left,
                    right,
                    left_bits: i as u8,
                });
                owners[op.wires[i]] = Some(right);
                input = left;
            }
            owners[op.wires[0]] = Some(input);
        }
        let mut classical_outputs = Vec::new();
        for (i, &q) in self.measurements.iter().enumerate() {
            let output = ClassicalId(i as u32);
            operations.push(RawOp::MeasureZ {
                input: owners[q].take().expect("profile measurement"),
                output,
            });
            classical_outputs.push(output);
        }
        for input in owners.into_iter().flatten() {
            operations.push(RawOp::Discard { input });
        }
        kernel
            .accept_raw(RawProgram {
                quantum_inputs: vec![],
                classical_inputs: vec![],
                operations,
                quantum_outputs: vec![],
                classical_outputs,
                declared_effect: Effect::Observe,
            })
            .map_err(|e| InteropError::new(InteropErrorKind::InvalidIr, e.to_string()))
    }
}

pub(super) fn recognize(
    step: &CircuitStep,
    wires: &[usize],
) -> Result<(Gate, Vec<usize>), InteropError> {
    let mut axes = Vec::new();
    for control in &step.controls {
        if !control.when_one {
            return Err(InteropError::unsupported("negative gate controls"));
        }
        axes.push(control.index);
    }
    let gate = match &step.action {
        CircuitAction::Hadamard { target } if axes.is_empty() => {
            axes.push(*target);
            Gate::H
        }
        CircuitAction::Monomial {
            indices,
            permutation,
            phases,
        } => {
            let n = axes.len();
            axes.extend(indices);
            match (n, indices.len(), permutation.as_slice(), phases.as_slice()) {
                (0, 1, [1, 0], [0, 0]) => Gate::X,
                (0, 1, [1, 0], [2, 6]) => Gate::Y,
                (0, 1, [0, 1], [0, 4]) => Gate::Z,
                (0, 1, [0, 1], [0, 2]) => Gate::S,
                (0, 1, [0, 1], [0, 6]) => Gate::Sdg,
                (0, 1, [0, 1], [0, 1]) => Gate::T,
                (0, 1, [0, 1], [0, 7]) => Gate::Tdg,
                (1, 1, [1, 0], [0, 0]) => Gate::Cx,
                (1, 1, [0, 1], [0, 4]) => Gate::Cz,
                (2, 1, [1, 0], [0, 0]) => Gate::Ccx,
                (0, 2, [0, 2, 1, 3], [0, 0, 0, 0]) => Gate::Swap,
                _ => {
                    return Err(InteropError::unsupported(
                        "monomial phases/table or controls outside the terminal gate vocabulary",
                    ));
                }
            }
        }
        _ => {
            return Err(InteropError::unsupported(
                "circuit action outside the terminal gate vocabulary",
            ));
        }
    };
    Ok((gate, axes.into_iter().map(|axis| wires[axis]).collect()))
}

fn terminal_result_atom(atom: &Atom) -> bool {
    match atom {
        Atom::Bit | Atom::Pair | Atom::Tuple(_) => true,
        Atom::Bits(width) => *width != 0,
        Atom::Unit | Atom::Enum(..) | Atom::Record(..) => false,
    }
}

pub(super) fn check_openqasm_result(program: &AcceptedProgram) -> Result<(), InteropError> {
    let supported = if let Some(request) = program.ordinary_result() {
        request.basis.as_slice() == [Atom::Unit] || request.basis.iter().all(terminal_result_atom)
    } else if let Some(request) = program.runtime_result() {
        request.result.as_slice() == [runtime_root::Atom::Finite(Atom::Unit)]
            || request.result.iter().all(|atom| {
                matches!(atom, runtime_root::Atom::Finite(atom) if terminal_result_atom(atom))
            })
    } else {
        true
    };
    if !supported {
        return Err(InteropError::unsupported(
            "terminal OpenQASM result must be Unit or a product of measured bits",
        ));
    }
    Ok(())
}

pub(super) fn extract(
    program: &AcceptedProgram,
    failed_steps: &mut Option<std::ops::Range<usize>>,
) -> Result<TerminalCircuit, InteropError> {
    let (circuit, _) = extract_with_alignment(program, None, failed_steps)?;
    Ok(circuit)
}

fn append_compute_workspace(
    circuit: &mut TerminalCircuit,
    workspace: &mut Vec<usize>,
    wires: &mut Vec<usize>,
    count: usize,
) -> Result<(), InteropError> {
    while workspace.len() < count {
        workspace.push(circuit.allocate_zero()?);
    }
    wires.extend_from_slice(&workspace[..count]);
    Ok(())
}

pub(super) fn extract_with_alignment(
    program: &AcceptedProgram,
    intervals: Option<&[crate::interchange::qmatch::WorkspaceInterval]>,
    failed_steps: &mut Option<std::ops::Range<usize>>,
) -> Result<(TerminalCircuit, super::placement::Alignment), InteropError> {
    extract_inner(program, intervals, failed_steps, BasisLifts::Standard)
}

enum BasisLifts {
    Standard,
    WithBitFanout,
}

impl BasisLifts {
    fn lower(
        &self,
        circuit: &mut TerminalCircuit,
        wires: &[usize],
        width: usize,
        table: &[u16],
    ) -> Result<Vec<usize>, InteropError> {
        // Raw lifts have coefficient +1. Match both widths and the full table.
        match (self, wires, width, table) {
            (_, [], 1, [0]) => Ok(vec![circuit.allocate_zero()?]),
            (Self::WithBitFanout, &[control], 2, [0, 3]) => {
                // CX on |x⟩|0⟩ gives |xx⟩ on both basis columns.
                let target = circuit.allocate_zero()?;
                circuit.push(Gate::Cx, vec![control, target])?;
                Ok(vec![control, target])
            }
            (Self::WithBitFanout, ..) if wires.len() != width => Err(InteropError::unsupported(
                "LLQ only supports a width-changing basis table (LiftBasis) for |0⟩ preparation and |x⟩ to |xx⟩",
            )),
            _ => {
                let axes = super::export::axis_permutation(table, wires.len(), width)?;
                Ok(axes.into_iter().map(|axis| wires[axis]).collect())
            }
        }
    }
}

pub(super) fn extract_llq(program: &AcceptedProgram) -> Result<TerminalCircuit, InteropError> {
    let (circuit, _) = extract_inner(program, None, &mut None, BasisLifts::WithBitFanout)?;
    Ok(circuit)
}

fn extract_inner(
    program: &AcceptedProgram,
    intervals: Option<&[crate::interchange::qmatch::WorkspaceInterval]>,
    failed_steps: &mut Option<std::ops::Range<usize>>,
    lifts: BasisLifts,
) -> Result<(TerminalCircuit, super::placement::Alignment), InteropError> {
    let raw = program.raw();
    if program.has_source_parameters()
        || !raw.quantum_inputs.is_empty()
        || !raw.classical_inputs.is_empty()
        || !raw.quantum_outputs.is_empty()
    {
        return Err(InteropError::unsupported(
            "closed terminal computation required",
        ));
    }
    if raw.operations.len() > MAX_OPERATIONS {
        return Err(InteropError::limit("at most 65536 raw operations"));
    }
    if raw.classical_outputs.len() > MAX_QUBITS {
        return Err(InteropError::limit("at most 12 result bits"));
    }
    let mut circuit = TerminalCircuit {
        qubits: 0,
        gates: vec![],
        measurements: vec![],
    };
    let mut owners = BTreeMap::<TokenId, Vec<usize>>::new();
    let mut scratch = Vec::new();
    let mut clean_workspace = None;
    let mut predicate_workspace = Vec::new();
    let mut expansion = super::export::ExpansionBudget::for_program(program);
    let mut measured = BTreeMap::new();
    let mut observed = false;
    // Classical producers often precede the branch that needs them. Report
    // the feed-forward operation itself, preserving earlier quantum errors.
    let branch = raw
        .operations
        .iter()
        .position(|op| matches!(op, RawOp::ClassicalBranch { .. }));
    // Fixed storage: at most one boundary per original gate position. Record
    // allocation/observation boundaries before final target normalization;
    // duplicate zero-gate boundaries cannot grow an unbounded side table.
    let mut normalization_barriers = [false; MAX_GATES + 1];
    let mut alignment = super::placement::AlignmentBuilder::new(intervals, raw.operations.len());
    for (index, op) in raw.operations.iter().enumerate() {
        alignment.record(index, circuit.gates.len(), &mut normalization_barriers);
        if let Some(branch) = branch.filter(|_| {
            matches!(
                op,
                RawOp::ClassicalConst { .. }
                    | RawOp::ClassicalNot { .. }
                    | RawOp::ClassicalXor { .. }
                    | RawOp::ClassicalAnd { .. }
                    | RawOp::ClassicalBranch { .. }
            )
        }) {
            let mut error = InteropError::unsupported(
                "classical branch (feed-forward) outside the terminal profile",
            );
            error.operation = Some(branch);
            return Err(error);
        }
        let result = (|| {
            // A checked 0 -> 0 basis map has the sole column +1. Retain the
            // owner transition and the normal table check below. It emits
            // neither a wire nor a gate after observation.
            let empty_basis = matches!(op, RawOp::LiftBasis { input, output_wires, table, .. }
                if matches!(lifts, BasisLifts::Standard)
                    && owners.get(input).is_some_and(Vec::is_empty)
                    && output_wires.is_empty() && table.as_slice() == [0]);
            if observed
                && !empty_basis
                && !matches!(
                    op,
                    RawOp::MeasureZ { .. }
                        | RawOp::Discard { .. }
                        | RawOp::Split { .. }
                        | RawOp::Join { .. }
                        | RawOp::PackUnit { .. }
                        | RawOp::UnpackUnit { .. }
                )
            {
                return Err(InteropError::unsupported(match op {
                    RawOp::ClassicalConst { .. } => "classical constant after terminal observation",
                    RawOp::ClassicalNot { .. }
                    | RawOp::ClassicalXor { .. }
                    | RawOp::ClassicalAnd { .. } => {
                        "classical post-processing after terminal observation"
                    }
                    _ => {
                        "quantum operation after terminal observation (measurement or discard). Move this call before the first measurement or discard"
                    }
                }));
            }
            let computed = matches!(
                op,
                RawOp::StructuralCompute { .. } | RawOp::ComputeUseUncompute { .. }
            );
            if computed
                || matches!(
                    op,
                    RawOp::Init0 { .. }
                        | RawOp::MeasureZ { .. }
                        | RawOp::Discard { .. }
                        | RawOp::LiftBasis { .. }
                )
            {
                normalization_barriers[circuit.gates.len()] = true;
            }
            match op {
                RawOp::PackUnit { output } => {
                    owners.insert(*output, vec![]);
                }
                RawOp::UnpackUnit { input } => {
                    if !owners.remove(input).expect("verified owner").is_empty() {
                        return Err(InteropError::unsupported(
                            "Unit map has nonempty coordinates",
                        ));
                    }
                }
                RawOp::Init0 { output, .. } => {
                    owners.insert(*output, vec![circuit.allocate_zero()?]);
                }
                RawOp::Gate {
                    gate,
                    input,
                    output,
                } => {
                    let wires = owners.remove(input).expect("verified owner");
                    circuit.push(Gate::single(*gate), wires.clone())?;
                    owners.insert(*output, wires);
                }
                RawOp::Cnot {
                    control,
                    target,
                    control_out,
                    target_out,
                } => {
                    let a = owners.remove(control).expect("verified owner");
                    let b = owners.remove(target).expect("verified owner");
                    circuit.push(Gate::Cx, vec![a[0], b[0]])?;
                    owners.insert(*control_out, a);
                    owners.insert(*target_out, b);
                }
                RawOp::Toffoli {
                    control_a,
                    control_b,
                    target,
                    control_a_out,
                    control_b_out,
                    target_out,
                } => {
                    let a = owners.remove(control_a).expect("verified owner");
                    let b = owners.remove(control_b).expect("verified owner");
                    let c = owners.remove(target).expect("verified owner");
                    circuit.push(Gate::Ccx, vec![a[0], b[0], c[0]])?;
                    owners.insert(*control_a_out, a);
                    owners.insert(*control_b_out, b);
                    owners.insert(*target_out, c);
                }
                RawOp::Split {
                    input,
                    left,
                    right,
                    left_bits,
                } => {
                    let mut wires = owners.remove(input).expect("verified owner");
                    let tail = wires.split_off(usize::from(*left_bits));
                    owners.insert(*left, wires);
                    owners.insert(*right, tail);
                }
                RawOp::Join {
                    left,
                    right,
                    output,
                } => {
                    let mut wires = owners.remove(left).expect("verified owner");
                    wires.extend(owners.remove(right).expect("verified owner"));
                    owners.insert(*output, wires);
                }
                RawOp::ApplyUnitary {
                    input,
                    output,
                    steps,
                } => {
                    let wires = owners.remove(input).expect("verified owner");
                    super::export::steps(&mut circuit, &mut scratch, steps, &wires, &mut expansion)
                        .map_err(|failure| {
                            *failed_steps = failure.positions;
                            failure.error
                        })?;
                    owners.insert(*output, wires);
                }
                RawOp::StructuralCompute {
                    source,
                    source_out,
                    forward,
                    inverse,
                    uses,
                    ..
                } => {
                    let mut wires = owners.remove(source).expect("verified owner");
                    let word = super::export::protected_compute_word(
                        forward,
                        inverse,
                        uses,
                        0,
                        wires.len(),
                    );
                    append_compute_workspace(
                        &mut circuit,
                        &mut predicate_workspace,
                        &mut wires,
                        1,
                    )?;
                    super::export::steps(
                        &mut circuit,
                        &mut scratch,
                        &word,
                        &wires,
                        &mut expansion,
                    )?;
                    wires.pop();
                    owners.insert(*source_out, wires);
                }
                RawOp::ComputeUseUncompute {
                    source,
                    source_out,
                    targets,
                    ancilla_wires,
                    function,
                    use_ops,
                } => {
                    let mut wires = owners.remove(source).expect("verified owner");
                    let source_bits = wires.len();
                    for target in targets {
                        wires.extend(owners.remove(&target.input).expect("verified owner"));
                    }
                    let data_bits = wires.len();
                    append_compute_workspace(
                        &mut circuit,
                        &mut predicate_workspace,
                        &mut wires,
                        ancilla_wires.len(),
                    )?;
                    let compute = super::export::table_xor_word(
                        function,
                        source_bits,
                        data_bits,
                        ancilla_wires.len(),
                    )?;
                    let word = super::export::protected_compute_word(
                        &compute,
                        &compute,
                        use_ops,
                        source_bits,
                        data_bits,
                    );
                    super::export::steps(
                        &mut circuit,
                        &mut scratch,
                        &word,
                        &wires,
                        &mut expansion,
                    )?;
                    for (target, &wire) in targets.iter().zip(&wires[source_bits..data_bits]) {
                        owners.insert(target.output, vec![wire]);
                    }
                    wires.truncate(source_bits);
                    owners.insert(*source_out, wires);
                }
                RawOp::CertifiedCompute {
                    source,
                    source_out,
                    ancilla_wires,
                    function,
                    use_steps,
                    ..
                } if ancilla_wires.len() == 1 && function.iter().all(|&value| value == 0) => {
                    let wires = owners.remove(source).expect("verified owner");
                    // The zero predicate gives identity compute/uncompute. Emit the
                    // physical body on the accepted data-then-scratch interface.
                    // The verified zero return permits reuse by the next scope.
                    let auxiliary = match clean_workspace {
                        Some(axis) => axis,
                        None => {
                            let axis = circuit.allocate_zero()?;
                            clean_workspace = Some(axis);
                            axis
                        }
                    };
                    let mut layout = wires.clone();
                    layout.push(auxiliary);
                    normalization_barriers[circuit.gates.len()] = true;
                    super::export::steps(
                        &mut circuit,
                        &mut scratch,
                        use_steps,
                        &layout,
                        &mut expansion,
                    )
                    .map_err(|failure| {
                        *failed_steps = failure.positions;
                        failure.error
                    })?;
                    normalization_barriers[circuit.gates.len()] = true;
                    owners.insert(*source_out, wires);
                }
                RawOp::LiftBasis {
                    input,
                    output,
                    output_wires,
                    table,
                } => {
                    let wires = owners.remove(input).expect("verified owner");
                    let output_axes =
                        lifts.lower(&mut circuit, &wires, output_wires.len(), table)?;
                    owners.insert(*output, output_axes);
                }
                RawOp::MeasureZ { input, output } => {
                    observed = true;
                    let wires = owners.remove(input).expect("verified owner");
                    measured.insert(*output, wires[0]);
                }
                RawOp::Discard { input } => {
                    observed = true;
                    owners.remove(input);
                }
                _ => {
                    return Err(InteropError::unsupported(match op {
                        RawOp::QuantumIf { .. } => "coherent control outside the terminal profile",
                        RawOp::Reset { .. } => "reset outside the terminal profile",
                        RawOp::ClassicalConst { .. } => {
                            "classical constant outside the terminal profile"
                        }
                        RawOp::ClassicalNot { .. }
                        | RawOp::ClassicalXor { .. }
                        | RawOp::ClassicalAnd { .. } => {
                            "classical bit operation outside the terminal profile"
                        }
                        RawOp::CertifiedCompute { .. } => {
                            "unsupported certified compute scope in the terminal profile"
                        }
                        _ => "IR constructor outside the terminal profile",
                    }));
                }
            }
            if computed {
                normalization_barriers[circuit.gates.len()] = true;
            }
            Ok(())
        })();
        result.map_err(|mut e: InteropError| {
            e.operation = Some(index);
            e
        })?;
    }
    let mut outputs = BTreeSet::new();
    for id in &raw.classical_outputs {
        if !outputs.insert(id) {
            return Err(InteropError::unsupported("repeated classical output ID"));
        }
        circuit.measurements.push(
            *measured
                .get(id)
                .ok_or_else(|| InteropError::unsupported("output must be a measured bit"))?,
        );
    }
    alignment.record(
        raw.operations.len(),
        circuit.gates.len(),
        &mut normalization_barriers,
    );
    let gate_boundaries =
        super::export::finish(&mut circuit, &mut expansion, &normalization_barriers)?;
    let proposal = alignment.finish(
        raw,
        &circuit,
        &gate_boundaries,
        clean_workspace,
        predicate_workspace,
        scratch,
    )?;
    Ok((circuit, proposal))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract::exact::{Budget, Exact};
    use crate::contract::{BasisType, Circuit};
    use crate::interop::InteropErrorKind;

    #[test]
    fn zero_allocation_keeps_monotone_axes_and_the_existing_limit() {
        let mut circuit = TerminalCircuit {
            qubits: 2,
            gates: vec![],
            measurements: vec![],
        };
        assert_eq!(circuit.allocate_zero().unwrap(), 2);
        assert_eq!(circuit.qubits, 3);
        // Guard-only test: do not construct or check a maximum-size program.
        circuit.qubits = MAX_QUBITS;
        assert_eq!(
            circuit.allocate_zero().unwrap_err().kind,
            InteropErrorKind::Limit
        );
        assert_eq!(circuit.qubits, MAX_QUBITS);
    }

    #[test]
    fn terminal_gate_limit_keeps_the_last_admitted_gate() {
        let mut circuit = TerminalCircuit {
            qubits: 1,
            gates: vec![],
            measurements: vec![],
        };
        // Exercise the exporter's accounting without constructing a native stress program.
        for _ in 0..4095 {
            circuit.push(Gate::H, vec![0]).unwrap();
        }
        circuit.push(Gate::T, vec![0]).unwrap();
        assert_eq!(circuit.gates.len(), 4096);

        let error = circuit.push(Gate::X, vec![0]).unwrap_err();
        assert_eq!(error.kind, InteropErrorKind::Limit);
        assert_eq!(error.message, "at most 4096 gates");
        assert_eq!(circuit.gates.len(), 4096);
        let last = circuit.gates.last().unwrap();
        assert_eq!(last.gate, Gate::T);
        assert_eq!(last.wires.as_slice(), &[0]);
    }

    #[test]
    fn gate_columns_match_independent_exact_definitions_including_phase() {
        for name in [
            "h", "x", "y", "z", "s", "sdg", "t", "tdg", "cx", "cz", "swap", "ccx",
        ] {
            let gate = Gate::parse(name).unwrap();
            let basis =
                (1..gate.arity()).fold(BasisType::Bit, |ty, _| BasisType::pair(ty, BasisType::Bit));
            let matrix = Circuit::new(basis, vec![gate.step()])
                .unwrap()
                .matrix(&mut Budget::new(100_000))
                .unwrap();
            for col in 0..1usize << gate.arity() {
                for row in 0..1usize << gate.arity() {
                    let mut target = col;
                    let mut phase = 0;
                    match name {
                        "x" => target ^= 1,
                        "y" => {
                            target ^= 1;
                            phase = if col == 0 { 2 } else { 6 };
                        }
                        "z" => phase = 4 * col as i32,
                        "s" => phase = 2 * col as i32,
                        "sdg" => phase = -2 * col as i32,
                        "t" => phase = col as i32,
                        "tdg" => phase = -(col as i32),
                        "cx" if col & 1 != 0 => target ^= 2,
                        "cz" if col == 3 => phase = 4,
                        "swap" => target = ((col & 1) << 1) | (col >> 1),
                        "ccx" if col & 3 == 3 => target ^= 4,
                        _ => (),
                    }
                    let expected = if name == "h" {
                        if row == 1 && col == 1 {
                            Exact::inv_sqrt2().neg().unwrap()
                        } else {
                            Exact::inv_sqrt2()
                        }
                    } else if row == target {
                        Exact::phase(phase)
                    } else {
                        Exact::zero()
                    };
                    assert_eq!(matrix.get(row, col), Some(expected), "{name}[{row}, {col}]");
                }
            }
        }
    }
}
