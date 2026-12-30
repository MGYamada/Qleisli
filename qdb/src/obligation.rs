//! Reconstruct the ordered equation, observation and navigation from checked bytes.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{Failure, Path, Report, Value, invalid, json, read, sha256, string, worker};
use crate::{
    analysis::{DRAFT_REPORT_VERSION, Error},
    frontend::{ast::Span, compile::ElaboratedProgram},
    interchange::hierarchical::NativeChecked,
};
use std::fmt::Write;

#[path = "witness.rs"]
mod witness;

const WORKER: &str = concat!(
    include_str!("../environment.py"),
    "\n",
    include_str!("../search.py"),
    "\n",
    include_str!("../proof.py"),
    "\n",
    include_str!("../ordered.py")
);
const PIN: &[u8] = include_bytes!("../macos-arm64.json");

pub(super) struct Job<'a> {
    pub native: &'a Path,
    pub qptl: Option<&'a str>,
    pub expected: Option<&'a str>,
    pub replay: Option<&'a str>,
}

/// The entry and original source steps are navigation aids. No correspondence
/// between a source step and an individual optimized gate is inferred.
pub(super) fn source_map(source: &ElaboratedProgram, root: &Path) -> Result<Value, Failure> {
    let selected = source.instantiation();
    let program = selected.program();
    let definition = &source.definitions()[source.root()];
    let location = |module: &str, span: Span| {
        let site = program.source_location(module, span)?;
        let file = site
            .path
            .strip_prefix(root)
            .ok()?
            .to_str()?
            .replace(std::path::MAIN_SEPARATOR, "/");
        Some(Value::object([
            ("file", string(file)),
            ("module", string(module)),
            ("start_byte", Value::Number(span.start as u64)),
            ("end_byte", Value::Number(span.end as u64)),
            ("line", Value::Number(site.line as u64)),
            ("column", Value::Number(site.column as u64)),
        ]))
    };
    let entry = definition.path();
    let Some((module, _)) = entry.rsplit_once("::") else {
        return Ok(Value::Null);
    };
    let Some(site) = program
        .public_declaration(entry)
        .and_then(|decl| location(module, decl.name.span))
    else {
        return Ok(Value::Null);
    };
    const LINKS: usize = 64;
    let steps = definition.steps();
    let links = steps
        .iter()
        .take(LINKS)
        .enumerate()
        .map(|(i, step)| {
            let callee = step
                .called_definition()
                .map(|j| string(source.definitions()[j].path()))
                .unwrap_or(Value::Null);
            Value::object([
                ("step", Value::Number(i as u64)),
                ("callee", callee),
                (
                    "location",
                    location(step.module(), step.span()).unwrap_or(Value::Null),
                ),
            ])
        })
        .collect();
    Ok(Value::object([
        ("entry", site),
        ("steps", Value::Array(links)),
        ("step_count", Value::Number(steps.len() as u64)),
        ("truncated", Value::Bool(steps.len() > LINKS)),
    ]))
}

fn hash(value: &Value) -> Result<String, Failure> {
    Ok(sha256(&json::encode(value)?))
}

fn reconstruct(
    checked: &NativeChecked,
    subject: Value,
    source_map: Value,
    claim: &str,
    order: &[usize],
    rows: &[String],
) -> Result<Value, Failure> {
    let graph = json::parse(checked.payload())?;
    let implementation = graph.field("entry")?.field("implementation")?.number()?;
    let definitions = graph.field("definitions")?;
    let definition = definitions
        .array()?
        .get(implementation as usize)
        .ok_or(Error::StaleSubject)?;
    let ir = Value::object([
        (
            "pointer",
            string(format!("/definitions/{implementation}/body")),
        ),
        ("implementation", Value::Number(implementation)),
        ("tag", definition.field("body")?.field("tag")?.clone()),
        ("definition_sha256", string(hash(definition)?)),
    ]);
    let dependencies = Value::object([
        ("definitions_sha256", string(hash(definitions)?)),
        ("proofs_sha256", string(hash(graph.field("proofs")?)?)),
        (
            "stdlib_sha256",
            subject
                .field("stdlib_sha256")
                .cloned()
                .unwrap_or(Value::Null),
        ),
        (
            "sources_sha256",
            subject
                .field("source_sha256")
                .cloned()
                .unwrap_or(Value::Null),
        ),
        ("worker_sha256", string(sha256(WORKER.as_bytes()))),
        ("proof_pin_sha256", string(sha256(PIN))),
    ]);
    let contract = Value::object([
        ("relation", string("operator_equality")),
        ("claim", string(claim)),
        ("phase", string("exact")),
        ("axis_order", string("low_first")),
        ("interface", definition.field("interface")?.clone()),
        (
            "native_request_sha256",
            subject.field("native_request_sha256")?.clone(),
        ),
    ]);
    Ok(Value::object([
        ("binding", string("qdb.ordered.v1")),
        ("subject", subject),
        ("contract", contract),
        ("dependencies", dependencies),
        ("assumptions", Value::Array(vec![])),
        ("source_map", source_map),
        ("ir", ir),
        ("width", Value::Number(order.len() as u64)),
        (
            "output_order",
            Value::Array(order.iter().map(|&i| Value::Number(i as u64)).collect()),
        ),
        (
            "matrix_product",
            Value::Array(rows.iter().map(string).collect()),
        ),
        (
            "nodes",
            Value::Number((rows.len() * 2 * order.len()) as u64),
        ),
    ]))
}

fn stale() -> Failure {
    Failure(
        "invalid_replay",
        "ordered report differs from the reconstructed obligation, comparison or checked proof"
            .into(),
    )
}

fn previous(
    path: &str,
    goal: &Value,
    digest: &str,
    comparison: &Value,
    lean: bool,
) -> Result<Value, Failure> {
    let prior = json::parse(&read(Path::new(path))?)?;
    let expected = prior.field("result").map_err(|_| stale())?;
    if prior
        .fields(&["tool", "draft_version", "outcome", "result"])
        .is_err()
        || prior.field("tool")? != &string("qdb")
        || prior.field("draft_version")? != &Value::Number(DRAFT_REPORT_VERSION.into())
        || prior.field("outcome")? != &string("ok")
        || expected.field("obligation").ok() != Some(goal)
        || expected.field("obligation_sha256").ok() != Some(&string(digest))
        || expected.field("comparison").ok() != Some(comparison)
        || expected.field("proof").is_ok_and(|p| p != &Value::Null) != lean
    {
        return Err(stale());
    }
    Ok(expected.clone())
}

impl Job<'_> {
    pub(super) fn run(
        self,
        checked: &NativeChecked,
        subject: Value,
        source_map: Value,
        claim: &str,
        order: &[usize],
        rows: &[String],
    ) -> Result<Report, Failure> {
        let goal = reconstruct(checked, subject, source_map, claim, order, rows)?;
        let digest = hash(&goal)?;
        if self.expected.is_some_and(|given| given != digest) {
            return Err(Error::StaleSubject.into());
        }
        let comparison = witness::compare(rows, order, claim)?;
        let prior = self
            .replay
            .map(|p| previous(p, &goal, &digest, &comparison, self.qptl.is_some()))
            .transpose()?;
        let different = comparison.field("witness")? != &Value::Null;
        let (proof, status, assurance, ok) = if let Some(root) = self.qptl {
            let input = Value::object([
                ("native", string(self.native.to_str().ok_or_else(invalid)?)),
                ("pin", json::parse(PIN)?),
                ("qptl", string(root)),
                ("obligation", goal.clone()),
                ("obligation_sha256", string(&digest)),
                ("comparison", comparison.clone()),
            ]);
            let proof = worker(&input, WORKER)?;
            if proof.field("obligation_sha256")?.text()? != digest {
                return Err(Error::StaleSubject.into());
            }
            if proof.field("status")?.text()? == "kernel_checked" {
                if proof.field("environment")? != input.field("pin")?
                    || proof.field("conclusion")?.text()?
                        != if different {
                            "entry_inequality"
                        } else {
                            "operator_equality"
                        }
                {
                    return Err(stale());
                }
                (
                    proof,
                    if different {
                        "counterexample"
                    } else {
                        "proved"
                    },
                    "kernel_checked",
                    true,
                )
            } else {
                (proof, "inconclusive", "exact_comparison", false)
            }
        } else {
            (
                Value::Null,
                if different { "counterexample" } else { "equal" },
                "exact_comparison",
                true,
            )
        };
        let mut summary = format!("Experimental QDB {status} ({assurance}, {digest})\n");
        let map = goal.field("source_map")?;
        if map != &Value::Null {
            let entry = map.field("entry")?;
            let _ = writeln!(
                summary,
                "{}:{}:{}",
                entry.field("file")?.text()?,
                entry.field("line")?.number()?,
                entry.field("column")?.number()?
            );
        }
        let _ = writeln!(
            summary,
            "IR {}  exact {claim}, low axis first",
            goal.field("ir")?.field("pointer")?.text()?
        );
        if different {
            let w = comparison.field("witness")?;
            let _ = writeln!(
                summary,
                "{} at row {}, column {}: {} versus {}",
                w.field("kind")?.text()?,
                w.field("row")?.number()?,
                w.field("column")?.number()?,
                w.field("actual")?.text()?,
                w.field("expected")?.text()?
            );
        }
        if !ok {
            let _ = writeln!(summary, "Lean: {}", proof.field("reason")?.text()?);
        }
        let data = Value::object([
            ("status", string(status)),
            ("assurance", string(assurance)),
            ("obligation", goal),
            ("obligation_sha256", string(digest)),
            ("comparison", comparison),
            ("proof", proof),
        ]);
        if let Some(prior) = prior {
            if prior != data || !ok {
                return Err(stale());
            }
            summary.push_str("Replay matched the reconstructed report.\n");
        }
        Ok(Report { ok, summary, data })
    }
}
