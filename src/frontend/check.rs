//! Complete original-source judgments, before concrete adapter eligibility.
//!
//! These are untrusted frontend facts. They authorize neither native acceptance
//! nor source preservation, exact cleanup, provider correspondence or a guarantee.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

mod body;
mod declarations;
mod entry;
mod nominal;
mod normalize;
pub(super) mod plans;
pub(super) mod primitive;
#[cfg(test)]
mod rectangular_meaning_tests;
mod static_helpers;

use super::ast::{self, FnKind, Span};
use super::effects::{
    BodyEffects, DeclarationEffectError, EffectContext, FunctionEffect, effect_at,
};
pub(super) use super::linear::{Context, Linear};
use super::resolve::locals::{BinderKey, Index, Table};
use super::resolve::{self, DefId, Resolution, TypeId};
use super::types::{Kind, Type};
pub(super) use entry::EntryClosure;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

pub(super) type Ty = Type<Linear>;
pub(super) type StaticHelpers = Rc<BTreeMap<DefId, Arc<StaticHelper>>>;
pub(in crate::frontend) type NominalTypes = Arc<BTreeMap<TypeId, Ty>>;
#[derive(Clone, Debug)]
pub(super) struct NominalUse {
    pub name: String,
    pub span: Span,
    pub target: resolve::Target,
}
#[derive(Debug)]
pub(super) struct StaticHelper {
    pub parameters: Vec<BinderKey>,
    pub result: Linear,
    pub requirements: Vec<(Linear, ast::Compare, Linear)>,
}
pub(super) type Result<T> = std::result::Result<T, SourceError>;

fn runtime_quantum_group(ty: &Ty, span: Span, budget: &Budget) -> Result<bool> {
    budget.charge(span, 1)?;
    let mut pending = vec![ty];
    while let Some(node) = pending.pop() {
        budget.charge(span, 1)?;
        match &node.kind {
            Kind::Q(_) => {}
            Kind::Tuple(fields) if !fields.is_empty() => {
                budget.charge(span, fields.len())?;
                pending.extend(fields);
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Borrowed bounded preflight: Q is transparent in retained storage, while
/// its actual visit and stack entry are charged before traversal.
pub(super) fn type_size_budgeted<N>(
    ty: &Type<N>,
    nodes: usize,
    depth: usize,
    basis_only: bool,
    span: Span,
    charge: &mut impl FnMut(Span, usize) -> Result<()>,
) -> Result<super::types::TreeSize> {
    charge(span, 1)?;
    let mut pending = vec![(ty, 1usize)];
    let mut size = super::types::TreeSize::default();
    while let Some((node, level)) = pending.pop() {
        charge(span, 1)?;
        if level > depth {
            return Err(SourceError::new(
                "limit",
                span,
                "type exceeds depth capacity",
            ));
        }
        if let Kind::Q(child) = &node.kind {
            if basis_only {
                return Err(SourceError::new(
                    "type",
                    span,
                    "a Basis binding cannot contain quantum ownership",
                ));
            }
            charge(span, 1)?;
            pending.push((child, level));
            continue;
        }
        size.nodes = size
            .nodes
            .checked_add(1)
            .ok_or_else(|| SourceError::new("limit", span, "type cell count overflow"))?;
        size.depth = size.depth.max(level);
        if size.nodes > nodes {
            return Err(SourceError::new(
                "limit",
                span,
                "type exceeds storage capacity",
            ));
        }
        if let Kind::Tuple(fields) = &node.kind {
            if fields.len() > 64 {
                return Err(SourceError::new(
                    "limit",
                    span,
                    "type tuple exceeds 64 fields",
                ));
            }
            charge(span, fields.len())?;
            pending.extend(fields.iter().rev().map(|field| (field, level + 1)));
        }
        if let Kind::Nominal(nominal) = &node.kind {
            charge(span, nominal.metadata_cells() + nominal.fields().len())?;
            pending.extend(nominal.fields().rev().map(|field| (field, level + 1)));
        }
    }
    Ok(size)
}

#[derive(Clone, Debug)]
pub(super) struct SourceError {
    pub code: &'static str,
    pub module: Option<String>,
    pub span: Span,
    pub message: String,
    pub boundary: Option<super::diagnostic::DiagnosticBoundary>,
    pub related_declaration: Option<Box<(String, Span)>>,
    // Diagnostic provenance only; outer primitive calls must not move an
    // already located inner argument failure to their own call span.
    pub(super) primitive_argument_located: bool,
}
impl SourceError {
    pub fn new(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self {
            code,
            module: None,
            span,
            message: message.into(),
            boundary: None,
            related_declaration: None,
            primitive_argument_located: false,
        }
    }
    pub(super) fn with_ownership_boundary(
        mut self,
        reason: super::diagnostic::QuantumOwnershipBoundary,
    ) -> Self {
        self.boundary = Some(super::diagnostic::DiagnosticBoundary::QuantumOwnership(
            reason,
        ));
        self
    }
    pub(super) fn with_control_flow_boundary(
        mut self,
        reason: super::diagnostic::ControlFlowBoundary,
    ) -> Self {
        self.boundary = Some(super::diagnostic::DiagnosticBoundary::ControlFlow(reason));
        self
    }
    pub fn in_module(mut self, module: &str) -> Self {
        if self.module.is_none() {
            self.module = Some(module.into());
        }
        self
    }
}
impl From<super::error::Error> for SourceError {
    fn from(error: super::error::Error) -> Self {
        let code = match error.code() {
            "limit" => "limit",
            "size" => "size",
            "type" => "type",
            "name" => "name",
            "static" => "static",
            "access" => "access",
            "ownership" => "ownership",
            "effect" => "effect",
            "cycle" => "cycle",
            "contract" => "contract",
            "unsupported" => "unsupported",
            "module" => "module",
            "visibility" => "visibility",
            "arity" => "arity",
            _ => "source",
        };
        Self {
            code,
            module: error.module().map(str::to_owned),
            span: error.span(),
            message: error.message().into(),
            boundary: error.boundary(),
            related_declaration: None,
            primitive_argument_located: false,
        }
    }
}

/// Capacity options select limits, never another source semantics.
#[derive(Clone, Copy, Debug)]
pub(super) struct SourceLimits {
    pub work: usize,
    pub retained_scope_cells: Option<usize>,
}
impl SourceLimits {
    pub fn finite() -> Self {
        Self {
            work: 1_000_000,
            retained_scope_cells: None,
        }
    }
    pub fn selected() -> Self {
        Self {
            work: 1_000_000,
            retained_scope_cells: Some(16_384),
        }
    }
}

pub(in crate::frontend) struct Budget {
    remaining: Cell<usize>,
    limits: SourceLimits,
}
impl Budget {
    pub fn charge(&self, span: Span, cells: usize) -> Result<()> {
        super::work::shared(
            "source_judgment",
            "work_units",
            self.limits.work,
            self.limits.work.saturating_sub(self.remaining.get()),
            cells,
        );
        let remaining = self.remaining.get().checked_sub(cells).ok_or_else(|| {
            SourceError::new(
                "limit",
                span,
                "common source judgment exceeds its 1000000 work capacity",
            )
        })?;
        self.remaining.set(remaining);
        Ok(())
    }
    pub fn preparation_charge(&self, span: Span, cells: usize) -> super::error::Result<()> {
        self.charge(span, cells)
            .map_err(|e| super::error::Error::new(e.code, e.span, e.message))
    }
    fn ty(&self, span: Span, ty: &Ty) -> Result<usize> {
        self.charge(span, 1)?;
        let mut pending = vec![(ty, 1usize)];
        let mut cells = 0usize;
        while let Some((node, depth)) = pending.pop() {
            self.charge(span, 1)?;
            if depth > 64 {
                return Err(SourceError::new("limit", span, "type exceeds depth 64"));
            }
            if !matches!(node.kind, Kind::Q(_)) {
                cells = cells
                    .checked_add(1)
                    .ok_or_else(|| SourceError::new("limit", span, "type cell count overflow"))?;
            }
            if cells > 4096 {
                return Err(SourceError::new("limit", span, "type exceeds 4096 cells"));
            }
            match &node.kind {
                Kind::Bits(size) => self.charge(span, size.storage_cells()?)?,
                Kind::Parameter(parameter) => self.charge(
                    span,
                    parameter.name.len()
                        + parameter.key.as_ref().map_or(0, |key| key.name.len())
                        + 1,
                )?,
                Kind::Q(child) => {
                    self.charge(span, 1)?;
                    pending.push((child, depth));
                }
                Kind::Tuple(fields) => {
                    if fields.len() > 64 {
                        return Err(SourceError::new(
                            "limit",
                            span,
                            "type tuple exceeds 64 fields",
                        ));
                    }
                    self.charge(span, fields.len())?;
                    pending.extend(fields.iter().rev().map(|field| (field, depth + 1)));
                }
                Kind::Nominal(nominal) => {
                    self.charge(span, nominal.metadata_cells() + nominal.fields().len())?;
                    pending.extend(nominal.fields().rev().map(|field| (field, depth + 1)));
                }
                _ => {}
            }
        }
        Ok(cells)
    }
    fn copy_ty(&self, span: Span, ty: &Ty) -> Result<Ty> {
        self.ty(span, ty)?;
        Ok(ty.clone())
    }
    fn key(&self, span: Span, key: &BinderKey) -> Result<BinderKey> {
        self.charge(span, key.name.len() + 1)?;
        Ok(key.clone())
    }
    fn values(
        &self,
        span: Span,
        values: &BTreeMap<BinderKey, Binding>,
    ) -> Result<BTreeMap<BinderKey, Binding>> {
        let mut copied = BTreeMap::new();
        for (key, value) in values {
            let key = self.key(span, key)?;
            let ty = self.copy_ty(span, &value.ty)?;
            self.charge(span, 1)?;
            copied.insert(
                key,
                Binding {
                    identity: value.identity,
                    ty,
                },
            );
        }
        Ok(copied)
    }
    fn copy_context(&self, span: Span, context: &Context) -> Result<Context> {
        Ok(context.copy_budgeted(span, &mut |span, cells| {
            self.preparation_charge(span, cells)
        })?)
    }
}

#[derive(Clone, Debug)]
pub(super) enum StaticKind {
    Natural,
    Basis,
    Operation {
        basis: Ty,
        codomain: Option<Ty>,
        meaning: Option<DefId>,
        access: [bool; 3],
    },
}
#[derive(Clone, Debug)]
pub(super) struct StaticFormal {
    pub key: BinderKey,
    pub kind: StaticKind,
}
#[derive(Clone, Debug)]
pub(super) struct NumericPremise {
    pub left: Linear,
    pub comparison: ast::Compare,
    pub right: Linear,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub(super) struct Interface {
    pub module: String,
    pub ast_index: usize,
    pub kind: FnKind,
    pub statics: Vec<StaticFormal>,
    pub params: Vec<Ty>,
    /// A Unit-valued surface signature with an ordered implicit owner return.
    pub declares_access: bool,
    pub meaning_domain: Option<Ty>,
    pub result: Ty,
    pub premises: Context,
    // Already checked source comparisons, retained only for closed-failure
    // diagnostics. The declaring module is `module`; Context remains the
    // symbolic and closed constraint judgment.
    pub numeric_premises: Vec<NumericPremise>,
}

impl Interface {
    pub(super) fn meaning_input(&self) -> &Ty {
        self.meaning_domain.as_ref().unwrap_or(&self.result)
    }
}

#[derive(Clone, Debug)]
pub(super) enum ObligationKind {
    ControlSectors,
    Injectivity {
        typed_ports: bool,
    },
    ProtectedClean,
    WorkspaceRestoration,
    CertifiedClean {
        logical: OperationIdentity,
    },
    Provider {
        provider: DefId,
        ceiling: crate::ir::Effect,
        meaning: Option<DefId>,
    },
    RuntimeGroupProvider {
        provider: DefId,
    },
    MeaningEquality {
        required: DefId,
        supplied: Option<DefId>,
    },
    FunctionEquality {
        implementation: DefId,
        specification: DefId,
    },
    TransformedMeaning,
}
#[derive(Clone, Debug)]
pub(super) enum OperationIdentity {
    Global(resolve::Target),
    Formal(BinderKey),
}
#[derive(Clone, Debug)]
pub(super) struct Obligation {
    pub id: plans::ObligationId,
    pub definition: DefId,
    pub span: Span,
    pub kind: ObligationKind,
    pub plan: plans::EvidencePlan,
}

/// Immutable identities and checked facts from one current original collection.
#[derive(Debug)]
pub(super) struct CheckedProgram {
    pub resolution: Resolution,
    pub nominals: NominalTypes,
    pub nominal_uses: BTreeMap<TypeId, Vec<NominalUse>>,
    pub interfaces: BTreeMap<DefId, Interface>,
    pub effects: BTreeMap<DefId, FunctionEffect>,
    pub lexical: BTreeMap<DefId, Arc<Table>>,
    pub obligations: Vec<Obligation>,
    pub inline_coherent_bodies: BTreeSet<DefId>,
    pub mixed_access_bodies: BTreeSet<DefId>,
    /// Original typed locations for explaining selected word limits only.
    pub quantum_word_ifs: Vec<(DefId, Span, u32)>,
    pub static_calls: BTreeMap<super::resolve::locals::UseSiteId, plans::StaticCallPlan>,
    pub body_statics: BTreeMap<super::resolve::locals::NodeId, plans::BodyStaticPlan>,
    pub dependency_order: Vec<DefId>,
}
impl CheckedProgram {
    pub fn interface(&self, id: DefId) -> &Interface {
        &self.interfaces[&id]
    }
}

#[derive(Clone)]
struct Operation {
    basis: Ty,
    codomain: Option<Ty>,
    effect: crate::ir::Effect,
    meaning: Option<DefId>,
    access: [bool; 3],
}
impl Operation {
    fn output(&self) -> &Ty {
        self.codomain.as_ref().unwrap_or(&self.basis)
    }
}
#[derive(Clone, Copy)]
struct OperationMode {
    arrows: bool,
    ceiling: crate::ir::Effect,
}
impl OperationMode {
    const ENDO: Self = Self {
        arrows: false,
        ceiling: crate::ir::Effect::Unitary,
    };
    fn unitary(self) -> Self {
        Self {
            ceiling: crate::ir::Effect::Unitary,
            ..self
        }
    }
}
fn formal_effect(codomain: &Option<Ty>, access: &[bool; 3]) -> crate::ir::Effect {
    if codomain.is_some() && !access[1] && !access[2] {
        crate::ir::Effect::Isometry
    } else {
        crate::ir::Effect::Unitary
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Binding {
    identity: usize,
    ty: Ty,
}
#[derive(Clone, Copy)]
struct ClassicalMove {
    span: Span,
    field: bool,
}

struct Scope {
    helpers: StaticHelpers,
    nominals: NominalTypes,
    naturals: BTreeMap<BinderKey, Linear>,
    bases: BTreeMap<BinderKey, Ty>,
    operations: BTreeMap<BinderKey, Operation>,
    context: Context,
    values: BTreeMap<BinderKey, Binding>,
    // Quantum moves remove the live owner from values. Classical moves
    // retain the type and original move span through shadowing and joins.
    moved: BTreeSet<usize>,
    classical_moves: BTreeMap<usize, ClassicalMove>,
    next_binding: Rc<Cell<usize>>,
}
impl Scope {
    fn copy(&self, budget: &Budget, span: Span) -> Result<Self> {
        let mut copied = self.basis_scope(budget, span)?;
        budget.charge(span, self.moved.len() + self.classical_moves.len())?;
        copied.values = budget.values(span, &self.values)?;
        copied.moved = self.moved.clone();
        copied.classical_moves = self.classical_moves.clone();
        Ok(copied)
    }
    /// Coherent labels have a closed ordinary-value context. Retain static
    /// facts without cloning runtime values which cannot be observed there.
    fn basis_scope(&self, budget: &Budget, span: Span) -> Result<Self> {
        let mut naturals = BTreeMap::new();
        for (key, value) in &self.naturals {
            naturals.insert(
                budget.key(span, key)?,
                value.copy_budgeted(span, &mut |span, cells| {
                    budget.preparation_charge(span, cells)
                })?,
            );
        }
        let mut bases = BTreeMap::new();
        for (key, value) in &self.bases {
            bases.insert(budget.key(span, key)?, budget.copy_ty(span, value)?);
        }
        let mut operations = BTreeMap::new();
        for (key, value) in &self.operations {
            operations.insert(
                budget.key(span, key)?,
                Operation {
                    basis: budget.copy_ty(span, &value.basis)?,
                    codomain: value
                        .codomain
                        .as_ref()
                        .map(|ty| budget.copy_ty(span, ty))
                        .transpose()?,
                    effect: value.effect,
                    meaning: value.meaning,
                    access: value.access,
                },
            );
        }
        budget.charge(span, 1)?;
        Ok(Self {
            helpers: Rc::clone(&self.helpers),
            nominals: Arc::clone(&self.nominals),
            naturals,
            bases,
            operations,
            context: budget.copy_context(span, &self.context)?,
            values: BTreeMap::new(),
            moved: BTreeSet::new(),
            classical_moves: BTreeMap::new(),
            next_binding: Rc::clone(&self.next_binding),
        })
    }
}

struct Program<'a> {
    helpers: StaticHelpers,
    nominals: NominalTypes,
    nominal_uses: BTreeMap<TypeId, Vec<NominalUse>>,
    sources: BTreeMap<&'a str, &'a str>,
    modules: BTreeMap<&'a str, &'a ast::Module>,
    resolution: Resolution,
    indices: BTreeMap<DefId, Index<'a>>,
    interfaces: BTreeMap<DefId, Interface>,
    obligations: Vec<Obligation>,
    inline_coherent_bodies: BTreeSet<DefId>,
    mixed_access_bodies: BTreeSet<DefId>,
    quantum_word_ifs: Vec<(DefId, Span, u32)>,
    static_calls: BTreeMap<super::resolve::locals::UseSiteId, plans::StaticCallPlan>,
    body_statics: BTreeMap<super::resolve::locals::NodeId, plans::BodyStaticPlan>,
    unitary_regions: Vec<(DefId, Span, BodyEffects, &'static str)>,
    budget: Rc<Budget>,
}
impl<'a> Program<'a> {
    fn decl(&self, id: DefId) -> &'a ast::Decl {
        let d = self.resolution.declaration(id);
        &self.modules[d.name.0.as_str()].decls[d.ast_index]
    }
    fn module(&self, id: DefId) -> &str {
        &self.resolution.declaration(id).name.0
    }

    /// Check collection-local binding integrity before a consumer receives the
    /// pending ledger. This never discharges its physical or matrix evidence.
    fn validate_pending_bindings(&self, effects: &BTreeMap<DefId, FunctionEffect>) -> Result<()> {
        for obligation in &self.obligations {
            let span = obligation.span;
            self.budget.charge(span, 1)?;
            let failure = || {
                SourceError::new(
                    "source",
                    span,
                    "pending evidence binding does not match the current original source",
                )
            };
            let interface = self
                .interfaces
                .get(&obligation.definition)
                .ok_or_else(failure)?;
            let declaration = self.decl(obligation.definition);
            let index = self
                .indices
                .get(&obligation.definition)
                .ok_or_else(failure)?;
            let resolved = self.resolution.declaration(obligation.definition);
            let effect_context = EffectContext::Module(resolved.module);
            let visible_effect = |id| effect_at(&self.resolution, effects, effect_context, id);
            self.budget
                .charge(span, interface.module.len() + resolved.name.0.len() + 1)?;
            if interface.ast_index != resolved.ast_index
                || interface.module != resolved.name.0
                || interface.kind != declaration.kind
                || span.start > span.end
                || span.start < declaration.span.start
                || span.end > declaration.span.end
                || matches!(interface.kind, FnKind::Classical | FnKind::Meaning)
            {
                return Err(failure().in_module(&interface.module));
            }
            // Ordinal association uses the original identifiers and Index,
            // never a span/name search or a reconstructed lexical table.
            if interface.statics.len() != declaration.static_params.len() {
                return Err(failure().in_module(&interface.module));
            }
            for (formal, original) in interface.statics.iter().zip(&declaration.static_params) {
                self.budget.charge(
                    original.name.span,
                    formal.key.name.len() + original.name.text.len() + 1,
                )?;
                if &formal.key != index.table.key(index.binder(&original.name)) {
                    return Err(failure().in_module(&interface.module));
                }
            }
            let meaning = |id: DefId| -> Result<()> {
                self.budget.charge(span, 1)?;
                let target = self.interfaces.get(&id).ok_or_else(failure)?;
                if target.kind != FnKind::Meaning
                    || !matches!(
                        self.decl(id).body,
                        ast::FnBody::Meaning { .. }
                            | ast::FnBody::MeaningReference { .. }
                            | ast::FnBody::MeaningCompose { .. }
                            | ast::FnBody::MeaningTensor { .. }
                    )
                {
                    return Err(failure().in_module(&interface.module));
                }
                Ok(())
            };
            let provider = |id: DefId, ceiling: crate::ir::Effect| -> Result<()> {
                self.budget.charge(span, 1)?;
                let target = self.interfaces.get(&id).ok_or_else(failure)?;
                if matches!(target.kind, FnKind::Classical | FnKind::Meaning)
                    || target.params.len() != 1
                    || !target.params[0].is_quantum_owner()
                    || !target.result.is_quantum_owner()
                    || visible_effect(id).is_none_or(|effect| effect > ceiling)
                {
                    return Err(failure().in_module(&interface.module));
                }
                Ok(())
            };
            match &obligation.kind {
                ObligationKind::Provider {
                    provider: id,
                    ceiling,
                    meaning: required,
                } => {
                    provider(*id, *ceiling)?;
                    if let Some(id) = required {
                        meaning(*id)?;
                    }
                }
                ObligationKind::RuntimeGroupProvider { provider: id } => {
                    self.budget.charge(span, 1)?;
                    let target = self.interfaces.get(id).ok_or_else(failure)?;
                    let original = self.decl(*id);
                    let registered = self.resolution.declaration(*id);
                    self.budget
                        .charge(span, target.module.len() + registered.name.0.len() + 1)?;
                    if matches!(target.kind, FnKind::Classical | FnKind::Meaning)
                        || target.ast_index != registered.ast_index
                        || target.module != registered.name.0
                        || target.kind != original.kind
                        || target.params.len() != original.params.len()
                        || target.params.is_empty()
                        || visible_effect(*id) != Some(crate::ir::Effect::Unitary)
                        || !runtime_quantum_group(&target.result, span, &self.budget)?
                    {
                        return Err(failure().in_module(&interface.module));
                    }
                    for parameter in &target.params {
                        self.budget.charge(span, 1)?;
                        if !runtime_quantum_group(parameter, span, &self.budget)? {
                            return Err(failure().in_module(&interface.module));
                        }
                    }
                    // Actual substituted input-group/result/target equality
                    // was checked at the call. This verifies source binding,
                    // never transformation evidence or source preservation.
                }
                ObligationKind::MeaningEquality { required, supplied } => {
                    meaning(*required)?;
                    if let Some(id) = supplied {
                        meaning(*id)?;
                    }
                    // Distinct identities may denote equal matrices; neither
                    // identity equality nor this guard is evidence of that.
                }
                ObligationKind::FunctionEquality {
                    implementation,
                    specification,
                } => {
                    let actual = &self.interfaces[implementation];
                    let effect = visible_effect(*implementation);
                    if effect == Some(crate::ir::Effect::Observe) {
                        let expected = &self.interfaces[specification];
                        if matches!(actual.kind, FnKind::Classical | FnKind::Meaning)
                            || matches!(expected.kind, FnKind::Classical | FnKind::Meaning)
                            || !actual.statics.is_empty()
                            || !expected.statics.is_empty()
                            || actual.params.len() != 1
                            || expected.params.len() != 1
                            || !actual.params[0].is_quantum_owner()
                            || !expected.params[0].is_quantum_owner()
                            || visible_effect(*specification) != effect
                        {
                            return Err(SourceError::new("effect", span,
                                "observing contracts require two closed ordinary functions with checked Observe effects in the caller's module and the same complete interface")
                                .in_module(&interface.module));
                        }
                        // Actual substituted type equality was checked at the
                        // original call. Native instrument evidence is still
                        // required, even for unused/zero-count obligations.
                        continue;
                    }
                    if effect != Some(crate::ir::Effect::Unitary) {
                        return Err(SourceError::new("effect", span,
                            "function contracts require checked Unitary endomorphisms or two checked Observe functions in the caller's module")
                            .in_module(&interface.module));
                    }
                    provider(*implementation, crate::ir::Effect::Unitary)?;
                    let endomorphism = |id: DefId| -> Result<()> {
                        let target = &self.interfaces[&id];
                        if !target.params[0].equivalent_by_budgeted(
                            &target.result,
                            &mut |a, b| Ok(a == b),
                            &mut |cells| self.budget.charge(span, cells),
                        )? {
                            return Err(SourceError::new("type", span,
                                "pure function contracts require one Q<A> input and the same exact Q<A> output")
                                .in_module(&interface.module));
                        }
                        Ok(())
                    };
                    endomorphism(*implementation)?;
                    self.budget.charge(span, 1)?;
                    if !self.interfaces[implementation].statics.is_empty() {
                        return Err(failure().in_module(&interface.module));
                    }
                    if self.interfaces[specification].kind == FnKind::Meaning {
                        meaning(*specification)?;
                    } else {
                        provider(*specification, crate::ir::Effect::Unitary)?;
                        endomorphism(*specification)?;
                        self.budget.charge(span, 1)?;
                        if !self.interfaces[specification].statics.is_empty() {
                            return Err(failure().in_module(&interface.module));
                        }
                    }
                    // Both identities are bound, but their denotations still
                    // require independent exact semantic evidence.
                }
                ObligationKind::CertifiedClean { logical } => match logical {
                    OperationIdentity::Global(resolve::Target::Type(_)) => {
                        return Err(failure().in_module(&interface.module));
                    }
                    OperationIdentity::Global(resolve::Target::Declaration(id)) => {
                        provider(*id, crate::ir::Effect::Unitary)?
                    }
                    OperationIdentity::Global(resolve::Target::Primitive(id)) => {
                        self.budget.charge(span, id.spelling().len() + 1)?;
                        use primitive::Primitive::*;
                        if !matches!(id, H | GlobalPhaseEighth) {
                            return Err(failure().in_module(&interface.module));
                        }
                    }
                    OperationIdentity::Formal(key) => {
                        let mut found = false;
                        for formal in &interface.statics {
                            self.budget
                                .charge(span, formal.key.name.len() + key.name.len() + 1)?;
                            if &formal.key == key {
                                found = matches!(&formal.kind,StaticKind::Operation {access,..} if access[super::formals::access_index(ast::Access::Apply)]);
                                break;
                            }
                        }
                        if !found {
                            return Err(failure().in_module(&interface.module));
                        }
                    }
                },
                ObligationKind::Injectivity { .. }
                | ObligationKind::ControlSectors
                | ObligationKind::ProtectedClean
                | ObligationKind::WorkspaceRestoration
                | ObligationKind::TransformedMeaning => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn program_with<'a, R>(
    modules: BTreeMap<&'a str, &'a ast::Module>,
    limits: SourceLimits,
    finish: impl FnOnce(
        &Resolution,
        &BTreeMap<DefId, Interface>,
        &StaticHelpers,
        &BTreeMap<DefId, FunctionEffect>,
        &[DefId],
        &mut BTreeMap<DefId, Index<'a>>,
        &Budget,
    ) -> Result<R>,
) -> Result<(CheckedProgram, R)> {
    // AST-only unit tests cannot establish a nominal origin without original bytes.
    program_with_sources(
        modules,
        BTreeMap::new(),
        limits,
        |a, b, c, d, e, f, g, _| finish(a, b, c, d, e, f, g),
    )
}

fn prepare_program<'a>(
    modules: BTreeMap<&'a str, &'a ast::Module>,
    sources: BTreeMap<&'a str, &'a str>,
    limits: SourceLimits,
) -> Result<Program<'a>> {
    let budget = Rc::new(Budget {
        remaining: Cell::new(limits.work),
        limits,
    });
    nominal::validate_originals(&modules, &sources, &budget)?;
    let mut resolution = Resolution::new_budgeted(
        modules.iter().map(|(name, module)| (*name, *module)),
        |span, cells| budget.charge(span, cells),
    )?;
    for (name, module) in &modules {
        let owner = resolution.module(name).expect("registered source module");
        let imports = resolution.imports_budgeted(owner, module, |s, c| budget.charge(s, c))?;
        resolution.set_scope_budgeted(owner, imports, |s, c| budget.charge(s, c))?;
    }
    let mut program = Program {
        helpers: Rc::new(BTreeMap::new()),
        nominals: Arc::new(BTreeMap::new()),
        nominal_uses: BTreeMap::new(),
        sources,
        modules,
        resolution,
        indices: BTreeMap::new(),
        interfaces: BTreeMap::new(),
        obligations: Vec::new(),
        inline_coherent_bodies: BTreeSet::new(),
        mixed_access_bodies: BTreeSet::new(),
        quantum_word_ifs: Vec::new(),
        static_calls: BTreeMap::new(),
        body_statics: BTreeMap::new(),
        unitary_regions: Vec::new(),
        budget,
    };
    declarations::prepare(&mut program)?;
    Ok(program)
}

/// Read-only fixture data from type/interface preparation. No body judgment,
/// effect fact, IR program or accepted handle is manufactured by this helper.
#[cfg(test)]
pub(super) struct NominalMetadata {
    pub resolution: Resolution,
    pub types: NominalTypes,
    pub uses: BTreeMap<TypeId, Vec<NominalUse>>,
}
#[cfg(test)]
pub(super) fn nominal_metadata(
    modules: BTreeMap<&str, &ast::Module>,
    sources: BTreeMap<&str, &str>,
) -> Result<NominalMetadata> {
    let program = prepare_program(modules, sources, SourceLimits::finite())?;
    Ok(NominalMetadata {
        resolution: program.resolution,
        types: program.nominals,
        uses: program.nominal_uses,
    })
}

/// Concrete adapters retain this refusal until their actual nominal transport
/// is integrated. Complete original source preparation is a separate judgment.
pub(super) fn require_nominal_transport<'a>(
    modules: impl IntoIterator<Item = (&'a str, Span, &'a [ast::TypeDecl])>,
    mut charge: impl FnMut(Span, usize) -> Result<()>,
) -> Result<()> {
    for (name, span, types) in modules {
        charge(span, types.len() + 1)?;
        if let Some(declaration) = types.first() {
            return Err(SourceError::new(
                "unsupported",
                declaration.span,
                "finite type declarations require typed native transport before source execution",
            )
            .in_module(name));
        }
    }
    Ok(())
}

pub(super) fn program_with_sources<'a, R>(
    modules: BTreeMap<&'a str, &'a ast::Module>,
    sources: BTreeMap<&'a str, &'a str>,
    limits: SourceLimits,
    finish: impl FnOnce(
        &Resolution,
        &BTreeMap<DefId, Interface>,
        &StaticHelpers,
        &BTreeMap<DefId, FunctionEffect>,
        &[DefId],
        &mut BTreeMap<DefId, Index<'a>>,
        &Budget,
        &NominalTypes,
    ) -> Result<R>,
) -> Result<(CheckedProgram, R)> {
    let mut program = prepare_program(modules, sources, limits)?;
    let mut bodies = BTreeMap::new();
    let mut edges = BTreeMap::new();
    // Canonical DefId order deliberately does not choose declaration diagnostics.
    let mut order = Vec::new();
    for (name, module) in &program.modules {
        let owner = program
            .resolution
            .module(name)
            .expect("registered original module");
        program.budget.charge(module.span, module.decls.len())?;
        for decl in &module.decls {
            if decl.kind == FnKind::Static {
                continue;
            }
            order.push(
                program
                    .resolution
                    .local(owner, &decl.name.text)
                    .expect("registered original declaration"),
            );
        }
    }
    for id in &order {
        let (body, dependencies) =
            body::check(&mut program, *id).map_err(|e| e.in_module(program.module(*id)))?;
        program.budget.charge(program.decl(*id).span, 2)?;
        bodies.insert(*id, body);
        edges.insert(*id, dependencies);
    }
    if let Some((owner, span, _)) =
        resolve::cycle_budgeted(order.iter().copied(), &edges, false, |span, cells| {
            program.budget.charge(span, cells)
        })?
    {
        return Err(SourceError::new(
            "cycle",
            span,
            "recursive source dependency cycle is unsupported",
        )
        .in_module(program.module(owner)));
    }
    program.budget.charge(
        Span::default(),
        edges.len() + edges.values().map(Vec::len).sum::<usize>(),
    )?;
    let dependency_order = resolve::order_budgeted(
        edges
            .iter()
            .map(|(id, targets)| (*id, targets.iter().map(|(target, _)| *target).collect()))
            .collect(),
        |span, cells| program.budget.charge(span, cells),
    )?
    .map_err(|id| {
        SourceError::new(
            "cycle",
            program.decl(id).name.span,
            "recursive source dependency cycle is unsupported",
        )
        .in_module(program.module(id))
    })?;
    let mut effects = BTreeMap::new();
    // External contracts enter callers only after the callee's complete body
    // and independent bound checks. The checked decreasing self-edge is the
    // sole back edge; joining it adds nothing to the least local solution.
    for id in &dependency_order {
        let decl = program.decl(*id);
        if decl.kind == FnKind::Meaning {
            continue;
        }
        program.budget.charge(decl.span, 1)?;
        let (inferred, quantum, origin) = bodies[id]
            .inferred_from(*id, &program.resolution, &effects, |span, cells| {
                program.budget.charge(span, cells)
            })?
            .ok_or_else(|| {
                SourceError::new("effect", decl.span, "unresolved checked effect dependency")
                    .in_module(program.module(*id))
            })?;
        let fact = FunctionEffect::checked_declaration(decl.kind, decl.public, quantum, inferred)
            .map_err(|error| {
                let error = match error {
                    DeclarationEffectError::MissingPublicAnnotation => SourceError::new(
                        "effect",
                        decl.name.span,
                        format!(
                            "public quantum function `{}` requires an explicit `unitary`, `isometry` or `observe` effect annotation",
                            decl.name.text
                        ),
                    ),
                    DeclarationEffectError::ContradictoryBound => {
                        if let Some(callee) = origin.public_callee {
                            let required = super::effects::assertion(decl.kind)
                                .expect("failed source effect assertion");
                            let mut error = SourceError::new(
                                "effect",
                                origin.span,
                                format!(
                                    "`{}` is publicly `{inferred:?}`. This call requires `{required:?}`.",
                                    program.resolution.path(callee),
                                ),
                            );
                            error.related_declaration = Some(Box::new((
                                program.module(callee).to_owned(),
                                program.decl(callee).name.span,
                            )));
                            error
                        } else {
                            SourceError::new(
                                "effect",
                                origin.span,
                                super::effects::assertion_error(&decl.name.text, decl.kind, inferred),
                            )
                        }
                    }
                };
                error.in_module(program.module(*id))
            })?;
        program.budget.charge(decl.span, 1)?;
        effects.insert(*id, fact);
    }
    for id in &order {
        let context = EffectContext::Module(program.resolution.declaration(*id).module);
        if let Some((ceiling, span)) = bodies[id].first_violation_using(|callee| {
            effect_at(&program.resolution, &effects, context, callee)
        }) {
            let message = if ceiling == crate::ir::Effect::Unitary {
                super::effects::unitary_required(
                    "operation provider's checked effect in the caller's module must be Unitary",
                )
            } else {
                format!(
                    "operation provider's checked effect in the caller's module exceeds required {ceiling:?} ceiling"
                )
            };
            return Err(SourceError::new("effect", span, message).in_module(program.module(*id)));
        }
    }
    for (owner, span, region, description) in &program.unitary_regions {
        let context = EffectContext::Module(program.resolution.declaration(*owner).module);
        if region.inferred_using(|callee| effect_at(&program.resolution, &effects, context, callee))
            != Some(crate::ir::Effect::Unitary)
        {
            return Err(SourceError::new(
                "effect",
                *span,
                super::effects::unitary_required(description),
            )
            .in_module(program.module(*owner)));
        }
    }
    program.validate_pending_bindings(&effects)?;
    plans::validate_and_finish(&mut program, &effects)?;
    let output = finish(
        &program.resolution,
        &program.interfaces,
        &program.helpers,
        &effects,
        &dependency_order,
        &mut program.indices,
        &program.budget,
        &program.nominals,
    )?;
    program
        .budget
        .charge(Span::default(), program.indices.len() * 2)?;
    let lexical = program
        .indices
        .into_iter()
        .map(|(id, index)| (id, Arc::new(index.table)))
        .collect();
    Ok((
        CheckedProgram {
            resolution: program.resolution,
            nominals: program.nominals,
            nominal_uses: program.nominal_uses,
            interfaces: program.interfaces,
            effects,
            lexical,
            obligations: program.obligations,
            inline_coherent_bodies: program.inline_coherent_bodies,
            mixed_access_bodies: program.mixed_access_bodies,
            quantum_word_ifs: program.quantum_word_ifs,
            static_calls: program.static_calls,
            body_statics: program.body_statics,
            dependency_order,
        },
        output,
    ))
}

pub(super) fn close_type_budgeted(
    ty: &Ty,
    naturals: &BTreeMap<BinderKey, u32>,
    bases: &BTreeMap<BinderKey, Type<u32>>,
    span: Span,
    mut charge: impl FnMut(Span, usize) -> Result<()>,
) -> Result<Type<u32>> {
    let mut pending = Vec::new();
    charge(span, 1)?;
    pending.push((ty, 1usize));
    let mut cells = 0usize;
    while let Some((node, depth)) = pending.pop() {
        charge(span, 1)?;
        if depth > 64 {
            return Err(SourceError::new(
                "limit",
                span,
                "closed type exceeds depth 64",
            ));
        }
        let n = match &node.kind {
            Kind::Parameter(parameter) => {
                let replacement = parameter
                    .key
                    .as_ref()
                    .and_then(|key| bases.get(key))
                    .ok_or_else(|| {
                        SourceError::new(
                            "static",
                            span,
                            format!("missing Basis binding {}", parameter.name),
                        )
                    })?;
                let size =
                    type_size_budgeted(replacement, 4096, 65 - depth, true, span, &mut charge)?;
                charge(span, size.nodes)?;
                size.nodes
            }
            Kind::Tuple(fields) => {
                if fields.len() > 64 {
                    return Err(SourceError::new(
                        "limit",
                        span,
                        "closed tuple exceeds 64 fields",
                    ));
                }
                charge(span, fields.len())?;
                pending.extend(fields.iter().rev().map(|field| (field, depth + 1)));
                1
            }
            Kind::Nominal(nominal) => {
                charge(span, nominal.metadata_cells() + nominal.fields().len())?;
                pending.extend(nominal.fields().rev().map(|field| (field, depth + 1)));
                1
            }
            Kind::Q(child) => {
                charge(span, 1)?;
                pending.push((child, depth));
                0
            }
            _ => 1,
        };
        cells = cells
            .checked_add(n)
            .ok_or_else(|| SourceError::new("limit", span, "closed type cell count overflow"))?;
        if cells > 4096 {
            return Err(SourceError::new(
                "limit",
                span,
                "closed type exceeds 4096 expanded cells",
            ));
        }
    }
    charge(span, cells)?;
    ty.map_parts(
        &mut |linear| {
            let mut value = linear.constant;
            for (key, coefficient) in &linear.terms {
                charge(span, 1)?;
                let n = naturals.get(key).ok_or_else(|| {
                    SourceError::new(
                        "static",
                        span,
                        format!("missing natural binding {}", key.name),
                    )
                })?;
                value = value
                    .checked_add(coefficient.checked_mul(i128::from(*n)).ok_or_else(|| {
                        SourceError::new("limit", span, "closed size multiplication overflow")
                    })?)
                    .ok_or_else(|| {
                        SourceError::new("limit", span, "closed size addition overflow")
                    })?;
            }
            u32::try_from(value).map_err(|_| {
                SourceError::new("size", span, "closed size must fit a nonnegative u32")
            })
        },
        &mut |parameter| {
            parameter
                .key
                .as_ref()
                .and_then(|key| bases.get(key))
                .cloned()
                .ok_or_else(|| {
                    SourceError::new(
                        "static",
                        span,
                        format!("missing Basis binding {}", parameter.name),
                    )
                })
        },
    )
}
