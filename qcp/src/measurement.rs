//! One checked measurement feeds the QCP renderer and QLT cost assertions.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    SubjectIdentity,
    commands::{Failure, Report, identity, string},
    qcp,
    target::{Mapped, Model},
};
use crate::interchange::json::Value;
use std::collections::BTreeMap;

pub(super) type Metrics = BTreeMap<&'static str, u64>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Mode {
    Logical,
    Lifetimes,
    Target(Model),
}

impl Mode {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Logical => "logical",
            Self::Lifetimes => "lifetimes",
            Self::Target(model) => model.name(),
        }
    }
}

pub(super) struct Measurement {
    pub subject: SubjectIdentity,
    pub profile: &'static str,
    pub counts: Metrics,
    pub details: Value,
    pub work_used: usize,
    pub summary: String,
    pub target: Option<(Model, Result<Mapped, Failure>)>,
}

impl Measurement {
    pub(super) fn into_report(self) -> Report {
        let Value::Object(mut fields) = self.details else {
            unreachable!()
        };
        fields.insert("subject".into(), identity(&self.subject));
        fields.insert("profile".into(), string(self.profile));
        fields.insert("work_used".into(), Value::Number(self.work_used as u64));
        fields.insert("work_limit".into(), Value::Number(qcp::MAX_WORK as u64));
        fields.insert("assurance".into(), string("structural_measurement"));
        fields.extend(
            self.counts
                .into_iter()
                .map(|(k, v)| (k.into(), Value::Number(v))),
        );
        let mut summary = self.summary;
        let mut ok = true;
        if self.profile != qcp::LIFETIME_PROFILE {
            match self.target {
                None => {
                    summary.push_str("target T count: unavailable without decomposition\n");
                    fields.insert("target_t_count".into(), Value::Null);
                    fields.insert(
                        "target_t_count_reason".into(),
                        string("no target decomposition"),
                    );
                }
                Some((model, Err(Failure(reason, why)))) => {
                    ok = false;
                    summary.push_str(&format!("target T count: unavailable without decomposition\ntarget {reason}: {why}\n"));
                    fields.insert("target_t_count".into(), Value::Null);
                    fields.insert("target_t_count_reason".into(), string(&why));
                    fields.insert(
                        "target".into(),
                        Value::object([
                            ("model", string(model.id())),
                            ("outcome", string(reason)),
                            ("capability", string(why)),
                        ]),
                    );
                }
                Some((model, Ok(mapped))) => {
                    let n = &mapped.counts;
                    summary.push_str(&format!(
                        "target {}\ntarget depth: {}\ntarget T count: {}\ntwo-qubit gates: {}\nrouting swaps: {}\npeak live qubits: {} (logical {}, synthesis {}, routing {})\ntarget SHA-256: {}\n",
                        model.id(), n["depth"], n["target_t_count"], n["two_qubit_gates"], n["routing_swaps"],
                        n["peak_live"], n["logical_qubits"], n["synthesis_qubits"], n["routing_qubits"], mapped.digest
                    ));
                    fields.insert("target_t_count".into(), Value::Number(n["target_t_count"]));
                    fields.insert("target".into(), mapped.render());
                }
            }
        }
        Report {
            ok,
            summary,
            data: Value::Object(fields),
        }
    }
}
