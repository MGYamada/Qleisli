//! Concrete work starts from resolved identities in one complete source judgment.
//! This selection grants no acceptance and never rewrites source bytes or ASTs.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::*;
use crate::frontend::resolve::{ModuleId, Target, locals::ResolvedUse};

#[derive(Debug, Default)]
pub(in crate::frontend) struct EntryClosure {
    pub declarations: BTreeSet<DefId>,
    pub types: BTreeSet<TypeId>,
    pub modules: BTreeSet<ModuleId>,
}

impl CheckedProgram {
    /// Visit each original declaration, type and obligation at most once.
    /// Both arms, zero repetitions, verified providers and the complete host
    /// bindings remain relevant even when a particular execution skips them.
    pub(in crate::frontend) fn entry_closure<'a>(
        &self,
        roots: impl IntoIterator<Item = DefId>,
        basis: impl IntoIterator<Item = &'a Type<u32>>,
    ) -> EntryClosure {
        let mut closure = EntryClosure::default();
        let mut pending = roots
            .into_iter()
            .map(Target::Declaration)
            .collect::<Vec<_>>();
        let mut actuals = basis.into_iter().collect::<Vec<_>>();
        while let Some(ty) = actuals.pop() {
            match &ty.kind {
                Kind::Nominal(nominal) => {
                    // These actuals have already been re-resolved against this
                    // collection by the original closed binding judgment.
                    let origin = &nominal.origin;
                    if let Some(target) = self
                        .resolution
                        .module(&origin.module)
                        .and_then(|owner| self.resolution.local_target(owner, &origin.name))
                    {
                        pending.push(target);
                    }
                }
                Kind::Tuple(fields) => actuals.extend(fields),
                Kind::Q(child) => actuals.push(child),
                Kind::Unit | Kind::Bit | Kind::Bits(_) | Kind::Parameter(_) => {}
            }
        }
        // Resolve indirect evidence by its owner, never by matching spellings.
        let mut evidence = BTreeMap::<DefId, Vec<Target>>::new();
        for item in &self.obligations {
            let edges = evidence.entry(item.definition).or_default();
            use ObligationKind::*;
            match item.kind {
                Provider {
                    provider, meaning, ..
                } => {
                    edges.push(Target::Declaration(provider));
                    edges.extend(meaning.map(Target::Declaration));
                }
                RuntimeGroupProvider { provider } => edges.push(Target::Declaration(provider)),
                FunctionEquality {
                    implementation,
                    specification,
                } => {
                    edges.extend([implementation, specification].map(Target::Declaration));
                }
                MeaningEquality { required, supplied } => {
                    edges.push(Target::Declaration(required));
                    edges.extend(supplied.map(Target::Declaration));
                }
                CertifiedClean {
                    logical: OperationIdentity::Global(target),
                } => edges.push(target),
                CertifiedClean {
                    logical: OperationIdentity::Formal(_),
                }
                | ControlSectors
                | Injectivity { .. }
                | ProtectedClean
                | WorkspaceRestoration
                | TransformedMeaning => {}
            }
        }
        let mut visit = |owner, name: &str| {
            self.resolution
                .visit_name_sources(owner, name, |module| {
                    closure.modules.insert(module);
                    Ok::<(), std::convert::Infallible>(())
                })
                .expect("infallible module set insertion");
        };
        while let Some(target) = pending.pop() {
            match target {
                Target::Declaration(id) if closure.declarations.insert(id) => {
                    let owner = self.resolution.declaration(id).module;
                    visit(owner, &self.resolution.declaration(id).name.1);
                    for usage in self.lexical[&id].resolved_uses() {
                        if let ResolvedUse::Global(dependency) = usage.target {
                            visit(owner, &usage.name);
                            pending.push(dependency);
                        }
                    }
                    if let Some(edges) = evidence.remove(&id) {
                        pending.extend(edges);
                    }
                }
                Target::Type(id) if closure.types.insert(id) => {
                    let record = self.resolution.type_declaration(id);
                    visit(record.module, &record.name.1);
                    for usage in &self.nominal_uses[&id] {
                        visit(record.module, &usage.name);
                        pending.push(usage.target);
                    }
                }
                _ => {}
            }
        }
        closure
    }

    /// Keep the unmodified resolver and lexical tables for original-source
    /// catalogue checks. Only the concrete work queues and plans are scoped.
    pub(in crate::frontend) fn select_concrete(&mut self, closure: &EntryClosure) {
        let includes = |id: &DefId| closure.declarations.contains(id);
        self.interfaces.retain(|id, _| includes(id));
        self.obligations.retain(|item| includes(&item.definition));
        self.static_calls.retain(|_, call| includes(&call.owner));
        self.body_statics.retain(|_, plan| includes(&plan.owner));
        self.inline_coherent_bodies.retain(includes);
        self.mixed_access_bodies.retain(includes);
        self.dependency_order.retain(includes);
        self.nominal_uses.retain(|id, _| closure.types.contains(id));
        Arc::make_mut(&mut self.nominals).retain(|id, _| closure.types.contains(id));
    }
}
