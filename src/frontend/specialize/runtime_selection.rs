//! Choose the shared emitter from original AST occurrences, never diagnostics.
//! This metadata grants no execution, native acceptance or operation access.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use crate::frontend::{
    ast::ExprKind,
    check::{Budget, Interface, SourceError},
    resolve::{
        DefId, Target,
        locals::{Index, OriginalNode, ResolvedUse},
    },
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default)]
pub(super) struct Roots {
    pub(super) runtime: BTreeSet<DefId>,
    pub(super) computed: BTreeSet<DefId>,
}

pub(super) fn roots(
    dependency_order: &[DefId],
    interfaces: &BTreeMap<DefId, Interface>,
    indices: &BTreeMap<DefId, Index<'_>>,
    budget: &Budget,
) -> Result<Roots, SourceError> {
    let mut roots = Roots::default();
    // The common judgment supplies a dependency-first acyclic order. Borrow
    // its original occurrence table while it still owns the same AST indices.
    for id in dependency_order {
        let index = &indices[id];
        let nodes = index.original_nodes();
        let uses = index.table.resolved_uses();
        budget.charge(Default::default(), nodes.len() + uses.len() + 2)?;
        let mut runtime = interfaces[id].declares_access || index.table.reads_word_coordinate();
        let mut computed = false;
        for node in nodes {
            let OriginalNode::Expression(expr) = node else {
                continue;
            };
            // Keep the finite-only scope distinct from other runtime features
            // (some have a compact hierarchy). Reuse this bounded traversal.
            if matches!(expr.kind, ExprKind::WithComputed { .. }) {
                runtime = true;
                computed = true;
                break;
            }
            if runtime {
                continue;
            }
            runtime = match &expr.kind {
                // Coherent control needs the same runtime emitter regardless
                // of whether an arm names a function or contains a block.
                ExprKind::If { .. }
                | ExprKind::QuantumIf { .. }
                | ExprKind::QuantumMatch(_)
                | ExprKind::Workspace(_) => true,
                ExprKind::AccessCall { args, .. } => {
                    budget.charge(expr.span, args.len())?;
                    args.iter().any(|argument| argument.access().is_none())
                }
                _ => false,
            };
        }
        for usage in uses {
            if let ResolvedUse::Global(Target::Declaration(callee)) = usage.target {
                runtime |= roots.runtime.contains(&callee);
                computed |= roots.computed.contains(&callee);
            }
        }
        if runtime {
            roots.runtime.insert(*id);
        }
        if computed {
            roots.computed.insert(*id);
        }
    }
    Ok(roots)
}
