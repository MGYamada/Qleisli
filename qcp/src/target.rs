//! Deterministic, structural Clifford+T scheduling. This is not native admission.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{
    commands::{Failure, Report, string},
    straight::{Circuit, Kind},
};
use crate::{
    digest::sha256,
    interchange::{
        hierarchical::NativeChecked,
        json::{self, Value},
    },
};

const MODEL: &str = "qcp.clifford-t.fully-connected.unit-latency.v1";

pub(super) fn refuse(report: &mut Report, Failure(reason, why): Failure) {
    let Value::Object(data) = &mut report.data else {
        unreachable!()
    };
    report
        .summary
        .push_str(&format!("target {reason}: {why}\n"));
    data.insert(
        "target".into(),
        Value::object([
            ("model", string(MODEL)),
            ("outcome", string(reason)),
            ("capability", string(&why)),
        ]),
    );
    data.insert("target_t_count_reason".into(), string(why));
    report.ok = false;
}

pub(super) fn attach(report: &mut Report, checked: &NativeChecked) -> Result<(), Failure> {
    let Value::Object(data) = &mut report.data else {
        unreachable!()
    };
    let c = match Circuit::decode(checked, false) {
        Err(failure) => {
            refuse(report, failure);
            return Ok(());
        }
        Ok(c) => c,
    };
    let mut next = vec![0u64; c.layout.len()];
    let mut operations = vec![];
    for gate in c.gates {
        let mut wires = vec![gate.wire];
        if let Some(control) = gate.control {
            wires.insert(0, control);
        }
        let layer = wires.iter().map(|&i| next[i]).max().unwrap() + 1;
        for &w in &wires {
            next[w] = layer;
        }
        operations.push(Value::object([
            ("op", string(gate.kind.name())),
            ("wires", numbers(wires)),
            ("layer", Value::Number(layer)),
        ]));
    }
    let artifact = Value::object([
        ("model", string(MODEL)),
        ("layout", string("identity")),
        ("output_order", numbers(c.layout)),
        ("width", Value::Number(next.len() as u64)),
        ("schedule", string("earliest-free")),
        ("gates", Value::Array(operations)),
    ]);
    let bytes = json::encode(&artifact)?;
    let emitted = json::parse(&bytes)?;
    let ops = emitted.field("gates")?.array()?;
    let t = ops
        .iter()
        .filter(|op| {
            op.field("op")
                .and_then(Value::text)
                .is_ok_and(|k| k == Kind::T.name())
        })
        .count() as u64;
    let depth = next.into_iter().max().unwrap_or(0);
    let digest = sha256(&bytes);
    let binding = sha256(&json::encode(&Value::object([
        ("subject", data["subject"].clone()),
        ("target_sha256", string(&digest)),
    ]))?);
    report.summary = report.summary.replace(
        "target T count: unavailable without decomposition",
        &format!(
            "target {MODEL}\ntarget depth: {depth}\ntarget T count: {t}\ntarget SHA-256: {digest}"
        ),
    );
    data.insert("target_t_count".into(), Value::Number(t));
    data.remove("target_t_count_reason");
    data.insert(
        "target".into(),
        Value::object([
            ("outcome", string("mapped")),
            ("artifact", artifact),
            ("artifact_sha256", string(digest)),
            ("binding_sha256", string(binding)),
            ("gate_count", Value::Number(ops.len() as u64)),
            ("depth", Value::Number(depth)),
            ("ancillas", Value::Number(0)),
            ("work_limit", Value::Number(8192)),
        ]),
    );
    Ok(())
}
fn numbers(values: Vec<usize>) -> Value {
    Value::Array(
        values
            .into_iter()
            .map(|i| Value::Number(i as u64))
            .collect(),
    )
}
