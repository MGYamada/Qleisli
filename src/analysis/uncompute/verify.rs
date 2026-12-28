//! Check the lifted prefix, each occurrence, the actual repaired function and the closed root.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;
use crate::{
    contract::{
        BasisType, DEFAULT_EXACT_WORK, FunctionEvidence, FunctionIdentity,
        exact::{Budget, Exact, Matrix},
        function::{self, RetainedIdentity},
    },
    frontend::compile::ParsedProgram,
    interchange::{
        RootInterface, Version,
        finite_leaf::{self, UnitaryBoundary},
        native::Proposal,
    },
    ir::*,
};
use capture::Capture;

pub(super) struct Prepared {
    root: RawProgram,
    site: usize,
    prefix: Vec<CircuitStep>,
    budget: Budget,
    cut: usize,
    wire: WireId,
    joint_hash: String,
}
fn basis(n: usize) -> BasisType {
    if n == 1 {
        BasisType::Bit
    } else {
        BasisType::pair(basis(n - 1), BasisType::Bit)
    }
}
fn unary(bits: usize, op: RawOp) -> RawProgram {
    RawProgram {
        quantum_inputs: vec![QuantumPort {
            token: TokenId(0),
            wires: (0..bits as u32).map(WireId).collect(),
            shape: BasisShape { bits: bits as u8 },
        }],
        classical_inputs: vec![],
        operations: vec![op],
        quantum_outputs: vec![TokenId(1)],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    }
}
#[derive(Clone, Copy, PartialEq)]
enum Part {
    Update,
    Phase,
    Word,
}

// Check the whole lifted program separately from its gate intervals. The
// expected action includes the scratch=1 columns and the exact sign. Each
// individual gate is self-inverse under this full-space specification.
fn equation(k: &Kernel, n: usize, raw: &RawProgram, part: Part, budget: &mut Budget) -> Result<()> {
    let target = 1 << n;
    let dim = 2 * target;
    let mut entries = vec![Exact::zero(); dim * dim];
    for col in 0..dim {
        let flip = part != Part::Phase && col & (target - 1) == target - 1;
        let row = if flip { col ^ target } else { col };
        let negate = part != Part::Update && row & target != 0;
        entries[row * dim + col] = Exact::phase(if negate { 4 } else { 0 });
    }
    let expected = Matrix::new(dim, dim, entries).map_err(|e| format!("{e:?}"))?;
    let ([input], [output]) = (
        raw.quantum_inputs.as_slice(),
        raw.quantum_outputs.as_slice(),
    ) else {
        return Err("expected a unary joint circuit".into());
    };
    let sig = basis(n + 1);
    let boundary = UnitaryBoundary::new(
        sig.clone(),
        input.clone(),
        QuantumPort {
            token: *output,
            ..input.clone()
        },
    )
    .map_err(|e| e.message)?;
    let p = Proposal::from_raw(
        raw,
        Some(&RootInterface {
            input: sig.clone(),
            output: sig,
        }),
        Version::V2,
        None,
    )
    .map_err(|e| e.message)?;
    finite_leaf::check_with_kernel(k, p.artifact(), &boundary, &expected, budget)
        .map_err(|e| format!("gate equation: {}", e.message))?;
    Ok(())
}

fn occurrence(
    k: &Kernel,
    n: usize,
    steps: &[CircuitStep],
    part: Part,
    budget: &mut Budget,
) -> Result<()> {
    let raw = unary(
        n + 1,
        RawOp::ApplyUnitary {
            input: TokenId(0),
            output: TokenId(1),
            steps: steps.to_vec(),
        },
    );
    equation(k, n, &raw, part, budget)
}

pub(super) fn prepare(c: &Capture, k: &Kernel) -> Result<Prepared> {
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    let closed = c
        .project
        .compile_entry_with_related(k)
        .map_err(|e| format!("contract: {}", e.diagnostic.message))?;
    let root = closed.raw().clone();
    let mut sites = root.operations.iter().enumerate().filter_map(|(i, op)| {
        let RawOp::ApplyUnitary { steps, .. } = op else {
            return None;
        };
        let [step] = steps.as_slice() else {
            return None;
        };
        let CircuitAction::Contract {
            indices,
            evidence,
            adjoint: false,
        } = &step.action
        else {
            return None;
        };
        (step.controls.is_empty()
            && indices.iter().copied().eq(0..c.n)
            && evidence.identity().implementation == "main::qrLogical"
            && evidence.identity().specification == format!("main::{}", c.specification))
        .then_some(i)
    });
    let site = sites.next().ok_or("missing contract site")?;
    if sites.next().is_some() {
        return Err("duplicated contract site".into());
    }
    let parsed = ParsedProgram::from_project(&c.project)
        .map_err(|e| format!("joint source: {e:?}"))?
        .for_entry_checks();
    let selection = parsed
        .instantiate("main::qrJoint", Default::default(), Default::default())
        .map_err(|e| format!("{e:?}"))?;
    let joint = CheckedSubject::compile(&selection, k).map_err(|e| format!("joint body: {e:?}"))?;
    equation(k, c.n, joint.program.raw(), Part::Word, &mut budget)?;
    let prefix = function::extract_checked(&joint.program, &basis(c.n + 1), &mut budget)
        .map_err(|e| e.to_string())?
        .steps()
        .to_vec();
    let cut = prefix
        .iter()
        .position(|step| step.controls.is_empty())
        .ok_or("missing local phase")?;
    if cut == 0 || prefix[cut..].iter().any(|step| !step.controls.is_empty()) {
        return Err("unrecognized compute/phase boundary".into());
    }
    occurrence(k, c.n, &prefix[..cut], Part::Update, &mut budget)?;
    occurrence(k, c.n, &prefix[cut..], Part::Phase, &mut budget)?;
    Ok(Prepared {
        wire: fresh_wire(&root)?,
        root,
        site,
        prefix,
        budget,
        cut,
        joint_hash: sha256(joint.program.artifact()),
    })
}

fn fresh_wire(root: &RawProgram) -> Result<WireId> {
    let mut high = 0;
    for op in &root.operations {
        let wires = match op {
            RawOp::Init0 { wire, .. }
            | RawOp::Reset {
                fresh_wire: wire, ..
            }
            | RawOp::StructuralCompute { scratch: wire, .. } => std::slice::from_ref(wire),
            RawOp::LiftBasis { output_wires, .. }
            | RawOp::CertifiedCompute {
                ancilla_wires: output_wires,
                ..
            }
            | RawOp::ComputeUseUncompute {
                ancilla_wires: output_wires,
                ..
            } => output_wires.as_slice(),
            RawOp::ClassicalBranch { .. } | RawOp::QuantumIf { .. } => {
                return Err("only straight-line callers supported".into());
            }
            _ => continue,
        };
        for wire in wires {
            high = high.max(wire.0)
        }
    }
    high.checked_add(1)
        .map(WireId)
        .ok_or_else(|| "wire space exhausted".into())
}

impl Prepared {
    pub(super) fn check(
        mut self,
        c: &Capture,
        k: &Kernel,
        candidate: &Value,
    ) -> Result<(AcceptedProgram, Value)> {
        let n = c.n;
        let word = c
            .problem
            .field("goal")
            .and_then(|g| g.field("word"))
            .and_then(Value::array)
            .map_err(|e| e.message)?;
        let index = word
            .iter()
            .enumerate()
            .position(|(i, step)| &proposal(i, step.clone()) == candidate)
            .ok_or("incorrect gate, wiring or inverse witness")?;
        let mut physical = self.prefix;
        let exit = physical.len();
        let (interval, part) = if index == 0 {
            (0..self.cut, Part::Update)
        } else {
            (self.cut..exit, Part::Phase)
        };
        physical.extend_from_within(interval);
        occurrence(k, n, &physical[exit..], part, &mut self.budget)?;
        let wire = self.wire;
        let RawOp::ApplyUnitary {
            input,
            output,
            steps,
        } = &self.root.operations[self.site]
        else {
            return Err("lost contract site".into());
        };
        let CircuitAction::Contract { evidence, .. } = &steps[0].action else {
            return Err("lost evidence".into());
        };

        // A zero predicate makes the workspace wrapper's implicit XORs
        // identities. All physical work, including C, lives in use_steps.
        // Reuse these exact vectors for the unary and closed-root decisions.
        let workspace = |source, source_out, wire| RawOp::CertifiedCompute {
            source,
            source_out,
            ancilla_wires: vec![wire],
            function: vec![0; 1 << n],
            use_steps: physical.clone(),
            logical_steps: evidence.circuit().steps().to_vec(),
        };
        let implementation = unary(n, workspace(TokenId(0), TokenId(1), WireId(n as u32)));
        let id = FunctionIdentity {
            implementation: format!("main::{}", c.implementation),
            specification: format!("main::{}", c.specification),
            sources: c
                .project
                .modules
                .iter()
                .map(|(key, m)| {
                    (
                        key.clone(),
                        if key == "main" {
                            c.original.clone()
                        } else {
                            m.source.clone()
                        },
                    )
                })
                .collect(),
        };
        // Re-run the ordinary contract gate against V with the *actual*
        // completed F. Running the extracted contract here would erase C.
        FunctionEvidence::check_retained_with_kernel(
            k,
            basis(n),
            implementation,
            evidence.specification().clone(),
            RetainedIdentity::Owned(id),
            &mut self.budget,
        )
        .map_err(|e| format!("completed apply_contract: {}", e.error))?;
        self.root.operations[self.site] = workspace(*input, *output, wire);
        let program = k
            .accept_raw_with_budget(self.root, &mut self.budget)
            .map_err(|e| format!("completed root: {}", e.message))?;
        let proof = Value::object([
            ("equation", string("C W J = J V")),
            ("joint_sha256", string(self.joint_hash)),
            ("root_sha256", string(sha256(program.artifact()))),
            ("site", number(self.site)),
            ("scratch_wire", number(wire.0 as usize)),
            (
                "interval_boundaries",
                Value::Array(
                    [0, self.cut, exit, physical.len()]
                        .into_iter()
                        .map(number)
                        .collect(),
                ),
            ),
            (
                "checks",
                Value::Array(
                    [
                        "compute",
                        "phase",
                        "inverse",
                        "apply_contract",
                        "closed_root",
                    ]
                    .into_iter()
                    .map(string)
                    .collect(),
                ),
            ),
        ]);
        Ok((program, proof))
    }
}
