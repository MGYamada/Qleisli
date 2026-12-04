// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
//! Reachable hierarchy export with consistent definition and proof indices.
use super::{Graph, Result, fail};
use crate::interchange::json::{self, Value};
use std::collections::{BTreeMap, BTreeSet};

fn nat(value: &Value, field: &str) -> Option<usize> {
    usize::try_from(value.field(field).ok()?.number().ok()?).ok()
}
fn ns(value: &Value) -> Option<Vec<usize>> {
    value
        .array()
        .ok()?
        .iter()
        .map(|v| usize::try_from(v.number().ok()?).ok())
        .collect()
}
// Compact only when serializing. The producer graph remains available for the
// source trace and translation record. The checker requires every emitted row
// to be reachable; unused source rows must not be smuggled into it.
fn remap_body(body: &Value, indices: &BTreeMap<usize, usize>) -> Option<Value> {
    let Value::Object(mut fields) = body.clone() else {
        return None;
    };
    let tag = body.field("tag").ok()?.text().ok()?;
    let keys: &[&str] = match tag {
        "tensor" => &["left", "right"],
        "inverse" | "control" => {
            if fields.contains_key("definition") {
                &["definition"]
            } else {
                &["child"]
            }
        }
        "repeat" => &["definition"],
        "power" => &["child"],
        "leaf" | "finite" | "rewire" | "structural" | "dyadic_phase" | "phase" => &[],
        "sequence" => {
            let children = ns(body.field("children").ok()?)?;
            fields.insert(
                "children".into(),
                Value::Array(
                    children
                        .iter()
                        .map(|i| {
                            indices
                                .get(i)
                                .and_then(|&j| u64::try_from(j).ok())
                                .map(Value::Number)
                        })
                        .collect::<Option<Vec<_>>>()?,
                ),
            );
            &[]
        }
        _ => return None,
    };
    for key in keys {
        let old = nat(body, key)?;
        fields.insert(
            (*key).into(),
            Value::Number(u64::try_from(*indices.get(&old)?).ok()?),
        );
    }
    Some(Value::Object(fields))
}
fn encoded(value: &Value) -> Result<String> {
    String::from_utf8(json::encode(value).map_err(|e| fail(e.to_string()))?)
        .map_err(|_| fail("graph JSON is not UTF-8"))
}
impl Graph {
    /// A complete reachable export with consistent definition/meaning/proof
    /// indices. Input/output encodings are reconstructed as exact identities.
    pub(super) fn compact_export(
        &self,
        root: usize,
    ) -> Result<(Graph, usize, BTreeMap<usize, usize>)> {
        let mut live = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            if !live.insert(index) {
                continue;
            }
            let node = self
                .nodes
                .get(index)
                .ok_or_else(|| fail("missing compact graph node"))?;
            let proof = json::parse(node.proof.as_bytes()).map_err(|e| fail(e.to_string()))?;
            let children = ns(proof.field("premises").map_err(|e| fail(e.to_string()))?)
                .ok_or_else(|| fail("invalid compact graph premises"))?;
            if children.iter().any(|&child| child >= index) {
                return Err(fail("compact graph is not topological"));
            }
            pending.extend(children);
        }
        let mut compact = Graph::new();
        let mut indices = BTreeMap::new();
        for index in live {
            let node = &self.nodes[index];
            let definition =
                json::parse(node.definition.as_bytes()).map_err(|e| fail(e.to_string()))?;
            let meaning = json::parse(node.meaning.as_bytes()).map_err(|e| fail(e.to_string()))?;
            let proof = json::parse(node.proof.as_bytes()).map_err(|e| fail(e.to_string()))?;
            let remap = |v: &Value| -> Result<String> {
                let body = v.field("body").map_err(|e| fail(e.to_string()))?;
                encoded(
                    &remap_body(body, &indices)
                        .ok_or_else(|| fail("unsupported compact graph body"))?,
                )
            };
            let premises = ns(proof.field("premises").map_err(|e| fail(e.to_string()))?)
                .ok_or_else(|| fail("invalid compact graph premises"))?
                .iter()
                .map(|i| {
                    indices
                        .get(i)
                        .copied()
                        .ok_or_else(|| fail("missing compact premise"))
                })
                .collect::<Result<Vec<_>>>()?;
            let rule = proof
                .field("rule")
                .and_then(|v| v.field("tag"))
                .and_then(Value::text)
                .map_err(|e| fail(e.to_string()))?;
            let new = compact.add(
                node.before.clone(),
                node.after.clone(),
                remap(&definition)?,
                remap(&meaning)?,
                rule,
                premises,
            )?;
            indices.insert(index, new);
        }
        let entry = indices
            .get(&root)
            .copied()
            .ok_or_else(|| fail("missing compact entry"))?;
        Ok((compact, entry, indices))
    }
}
