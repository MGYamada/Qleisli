//! Deterministic, structural Clifford+T scheduling. This is not native admission.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    Error, SubjectIdentity,
    commands::{Failure, identity, string},
    measurement::Metrics,
    qcp,
    straight::{Circuit, Kind, Profile},
};
use crate::{
    digest::sha256,
    frontend::work,
    interchange::{
        hierarchical::NativeChecked,
        json::{self, Value},
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Model {
    Full,
    Line,
}

impl Model {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Full => "clifford-t",
            Self::Line => "clifford-t-line",
        }
    }
    pub(super) fn id(self) -> &'static str {
        match self {
            Self::Full => "qcp.clifford-t.fully-connected.unit-latency.v1",
            Self::Line => "qcp.clifford-t.line.unit-latency.v1",
        }
    }
}

pub(super) struct Mapped {
    pub artifact: Value,
    pub digest: String,
    pub binding: String,
    pub counts: Metrics,
}

impl Mapped {
    pub(super) fn render(self) -> Value {
        let fields = [
            ("outcome", string("mapped")),
            ("artifact", self.artifact),
            ("artifact_sha256", string(self.digest)),
            ("binding_sha256", string(self.binding)),
            ("work_limit", Value::Number(qcp::MAX_WORK as u64)),
        ];
        Value::object(
            fields.into_iter().chain(
                self.counts
                    .into_iter()
                    .filter(|(k, _)| *k != "target_t_count")
                    .map(|(k, v)| (k, Value::Number(v))),
            ),
        )
    }
}

struct Schedule {
    model: Model,
    next: Vec<u64>,
    gates: Vec<Value>,
}

impl Schedule {
    fn emit(
        &mut self,
        kind: Kind,
        control: Option<usize>,
        wire: usize,
        routing: bool,
    ) -> Result<(), Failure> {
        let used = self.gates.len();
        work::charge("target_schedule", "gates", qcp::MAX_WORK, used, 1);
        if used >= qcp::MAX_WORK {
            return Err(Error::WorkLimit.into());
        }
        let wires: Vec<_> = control.into_iter().chain([wire]).collect();
        let layer = wires.iter().map(|&i| self.next[i]).max().unwrap() + 1;
        for &w in &wires {
            self.next[w] = layer;
        }
        let mut gate = vec![
            ("op", string(kind.name())),
            ("wires", numbers(wires)),
            ("layer", Value::Number(layer)),
        ];
        if self.model == Model::Line {
            gate.push(("routing", Value::Bool(routing)));
        }
        self.gates.push(Value::object(gate));
        Ok(())
    }

    fn build(c: Circuit, model: Model) -> Result<Value, Failure> {
        let width = c.layout.len();
        let mut s = Self {
            model,
            next: vec![0; width],
            gates: Vec::new(),
        };
        // Input wire -> current site. A logical rewire changes c.layout only.
        let mut site: Vec<_> = (0..width).collect();
        for gate in c.gates {
            let dst = site[gate.wire];
            if let (Model::Line, Some(control)) = (model, gate.control) {
                while site[control].abs_diff(dst) > 1 {
                    let a = site[control];
                    let b = if a < dst { a + 1 } else { a - 1 };
                    let neighbor = site.iter().position(|&x| x == b).expect("permutation");
                    s.emit(Kind::Cnot, Some(a), b, true)?;
                    s.emit(Kind::Cnot, Some(b), a, true)?;
                    s.emit(Kind::Cnot, Some(a), b, true)?;
                    site.swap(control, neighbor);
                }
            }
            s.emit(gate.kind, gate.control.map(|i| site[i]), dst, false)?;
        }
        let mut fields = vec![
            ("model", string(model.id())),
            ("layout", string("identity")),
            (
                "output_order",
                numbers(c.layout.into_iter().map(|i| site[i]).collect()),
            ),
            ("width", Value::Number(width as u64)),
            ("schedule", string("earliest-free")),
            ("gates", Value::Array(s.gates)),
        ];
        if model == Model::Line {
            fields.extend([
                ("connectivity", string("bidirectional-line")),
                (
                    "edges",
                    Value::Array((1..width).map(|i| numbers(vec![i - 1, i])).collect()),
                ),
                ("routing", string("move-control-retain-layout-v1")),
                ("final_layout", numbers(site)),
            ]);
        }
        Ok(Value::object(fields))
    }
}

pub(super) fn map(
    checked: &NativeChecked,
    subject: &SubjectIdentity,
    model: Model,
) -> Result<Mapped, Failure> {
    let circuit = Circuit::decode(checked, Profile::Target)?;
    let bytes = json::encode(&Schedule::build(circuit, model)?)?;
    let artifact = json::parse(&bytes)?;
    let ops = artifact.field("gates")?.array()?;
    let width = artifact.field("width")?.number()?;
    let mut depth = 0;
    let mut t = 0;
    let mut two = 0;
    let mut routing = 0;
    for op in ops {
        depth = depth.max(op.field("layer")?.number()?);
        if [Kind::T.name(), Kind::Tdg.name()].contains(&op.field("op")?.text()?) {
            t += 1;
        }
        if op.field("wires")?.array()?.len() == 2 {
            two += 1;
        }
        if model == Model::Line && op.field("routing")?.boolean()? {
            routing += 1;
        }
    }
    let counts = Metrics::from([
        ("gate_count", ops.len() as u64),
        ("depth", depth),
        ("target_t_count", t),
        ("two_qubit_gates", two),
        ("routing_cnots", routing),
        ("routing_swaps", routing / 3),
        ("logical_qubits", width),
        ("synthesis_qubits", 0),
        ("routing_qubits", 0),
        ("ancillas", 0),
        ("peak_live", width),
    ]);
    let digest = sha256(&bytes);
    let binding = sha256(&json::encode(&Value::object([
        ("subject", identity(subject)),
        ("target_sha256", string(&digest)),
    ]))?);
    Ok(Mapped {
        artifact,
        digest,
        binding,
        counts,
    })
}

fn numbers(values: Vec<usize>) -> Value {
    Value::Array(
        values
            .into_iter()
            .map(|i| Value::Number(i as u64))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::straight::Gate;

    #[test]
    fn routing_gates_share_the_emitted_operation_limit() {
        // The first gate needs two swaps. Every subsequent gate uses the
        // retained placement. Even one extra operation must refuse the map.
        let build = |n| {
            let gate = Gate {
                kind: Kind::Cnot,
                control: Some(0),
                wire: 3,
                end: false,
            };
            Schedule::build(
                Circuit {
                    gates: vec![gate; n],
                    layout: vec![0, 1, 2, 3],
                },
                Model::Line,
            )
        };
        let Ok(at_limit) = build(qcp::MAX_WORK - 6) else {
            panic!("inclusive gate limit")
        };
        assert_eq!(
            at_limit.field("gates").unwrap().array().unwrap().len(),
            qcp::MAX_WORK
        );
        assert!(matches!(
            build(qcp::MAX_WORK - 5),
            Err(Failure("work_limit", _))
        ));
    }
}
