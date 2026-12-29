//! Closed operation requests in uninstantiated Op-only bodies still need the
//! ordinary concrete gates. Unbound formals remain conditional; their closed
//! siblings and zero-count children do not inherit that deferral.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::*;
use crate::frontend::check::plans::{
    BodyStaticKind, BodyStaticOriginal, EvidenceSubject, ResolvedStatic, ResolvedStaticKind,
    StaticEnvironment, original_body_static,
};
use crate::frontend::resolve::locals::{OriginalNode, UseSiteId};
use operations::{Bindings, Operation, RequiredOperation};

mod controls;
#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct DormantSites {
    direct_recursion: bool,
    plain_forwarding: bool,
    obligations: Vec<usize>,
    body_statics: Vec<NodeId>,
    static_calls: Vec<UseSiteId>,
}

fn dormant_ordinals(
    count: usize,
    sites: Option<&DormantSites>,
) -> impl Iterator<Item = usize> + '_ {
    let unfiltered = if sites.is_none() { count } else { 0 };
    (0..unfiltered).chain(
        sites
            .into_iter()
            .flat_map(|sites| sites.obligations.iter().copied()),
    )
}

pub(super) fn charge_port_copy(
    ty: &Ty,
    copies: usize,
    charge: &mut impl FnMut(usize) -> Result<(), CompileError>,
) -> Result<(), CompileError> {
    // Finite types already obey the shared depth limit. Recurse without an
    // allocation, charging both the visit and each later copied cell first.
    charge(1 + copies)?;
    match &ty.kind {
        Kind::Q(inner) => charge_port_copy(inner, copies, charge)?,
        Kind::Tuple(fields) => {
            charge(fields.len().saturating_mul(copies))?;
            for field in fields {
                charge_port_copy(field, copies, charge)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn charge_source_type_copy(
    ty: &check::Ty,
    charge: &mut impl FnMut(usize) -> Result<(), CompileError>,
) -> Result<(), CompileError> {
    charge(2)?;
    match &ty.kind {
        Kind::Bits(size) => {
            charge(size.terms.len())?;
            for key in size.terms.keys() {
                charge(key.name.len() + 1)?;
            }
        }
        Kind::Parameter(parameter) => {
            charge(parameter.name.len() + 1)?;
            if let Some(key) = &parameter.key {
                charge(key.name.len() + 1)?;
            }
        }
        Kind::Q(child) => charge_source_type_copy(child, charge)?,
        Kind::Tuple(fields) => {
            charge(fields.len())?;
            for field in fields {
                charge_source_type_copy(field, charge)?;
            }
        }
        _ => {}
    }
    Ok(())
}

impl<'a> Compiler<'a> {
    fn dormant_error(
        &mut self,
        module: &str,
        span: Span,
        code: ErrorCode,
        message: &'static str,
    ) -> Result<CompileError, CompileError> {
        self.charge(module, span, message.len() + 1)?;
        Ok(self.error(module, span, code, message))
    }

    pub(super) fn dormant_module(
        &mut self,
        owner: Key,
        span: Span,
    ) -> Result<String, CompileError> {
        let name = &self.source.resolution.declaration(owner).name.0;
        let mut work = self.work;
        let charged = self.charge_at(&mut work, name, span, name.len() + 1);
        self.work = work;
        charged?;
        Ok(self.source.resolution.declaration(owner).name.0.clone())
    }

    fn original_operation(
        &mut self,
        owner: Key,
        module: &str,
        operation: &ResolvedStatic,
    ) -> Result<&'a StaticOp, CompileError> {
        let mut work = self.work;
        let original = match operation.node {
            Some(node) if node.definition() == owner => {
                self.locals().original_node_budgeted(node, |span, cells| {
                    self.charge_at(&mut work, module, span, cells)
                })
            }
            _ => Ok(None),
        };
        self.work = work;
        match original? {
            Some(OriginalNode::Operation(original)) if original.span == operation.span => {
                Ok(original)
            }
            _ => Err(self.dormant_error(
                module,
                operation.span,
                ErrorCode::TypeMismatch,
                "closed operation request lacks its original source association",
            )?),
        }
    }

    pub(super) fn dormant_operation_bindings(
        &mut self,
        module: &str,
        span: Span,
    ) -> Result<Bindings, CompileError> {
        let current = self.concrete_context.current.as_ref();
        let mut work = self.work;
        let result = (|| {
            let Some(current) = current else {
                return Ok(Bindings::new());
            };
            for (key, operation) in &current.operations {
                self.charge_copy_at(
                    &mut work,
                    module,
                    span,
                    operation.copy_work().plus(key.name.len() + 1),
                )?;
            }
            Ok(current.operations.clone())
        })();
        self.work = work;
        result
    }

    fn visit_dormant_owner<T>(
        &mut self,
        owner: Key,
        module: &str,
        span: Span,
        visit: impl FnOnce(&mut Self) -> Result<T, CompileError>,
    ) -> Result<T, CompileError> {
        if self.current_instance_owner() == Some(owner) {
            return visit(self);
        }
        let frame = self.enter_dormant_owner(owner, module, span)?;
        let result = visit(self);
        self.leave_instance(frame);
        result
    }

    fn dormant_region_active(
        &mut self,
        environment: &StaticEnvironment,
        module: &str,
        span: Span,
    ) -> Result<Option<bool>, CompileError> {
        use check::plans::StaticRegion;
        let mut complete = true;
        for region in &environment.regions {
            self.tick(module, span)?;
            match region {
                StaticRegion::Predicate {
                    left,
                    comparison,
                    right,
                    truth,
                    ..
                } => {
                    let left = self.evaluate_plan_natural_partial(left, environment)?;
                    let right = self.evaluate_plan_natural_partial(right, environment)?;
                    if let (Some(left), Some(right)) = (left, right) {
                        let actual = match comparison {
                            Compare::Eq => left == right,
                            Compare::Ne => left != right,
                            Compare::Lt => left < right,
                            Compare::Le => left <= right,
                            Compare::Gt => left > right,
                            Compare::Ge => left >= right,
                        };
                        if actual != *truth {
                            return Ok(Some(false));
                        }
                    } else {
                        complete = false;
                    }
                }
                StaticRegion::Fold { start, end, .. } => {
                    let start = self.evaluate_plan_natural_partial(start, environment)?;
                    let end = self.evaluate_plan_natural_partial(end, environment)?;
                    if let (Some(start), Some(end)) = (start, end) {
                        if start > end {
                            return Err(self.dormant_error(
                                module,
                                span,
                                ErrorCode::TypeMismatch,
                                "active original static fold has reversed bounds",
                            )?);
                        }
                        if start == end {
                            return Ok(Some(false));
                        }
                    } else {
                        complete = false;
                    }
                }
            }
        }
        Ok(complete.then_some(true))
    }

    fn visit_dormant_environment<T>(
        &mut self,
        environment: &StaticEnvironment,
        module: &str,
        span: Span,
        visit: impl FnOnce(&mut Self, bool) -> Result<T, CompileError>,
    ) -> Result<T, CompileError> {
        self.visit_dormant_owner(environment.owner, module, span, |compiler| {
            let inactive =
                compiler.dormant_region_active(environment, module, span)? == Some(false);
            if inactive {
                // Retain closed independent siblings while original formals in
                // an inactive region remain conditional. Never replay n-1 at
                // n=0 outside the premise under which its source was checked.
                let frame = compiler.enter_inactive_region(environment.owner, module, span)?;
                let result = visit(compiler, true);
                compiler.leave_instance(frame);
                result
            } else {
                visit(compiler, false)
            }
        })
    }

    fn closed_operation(
        &mut self,
        module: &str,
        value: &ResolvedStatic,
        environment: &StaticEnvironment,
        requested: [bool; 3],
        inside_formal_meaning: bool,
    ) -> Result<Option<Operation>, CompileError> {
        self.original_operation(environment.owner, module, value)?;
        let outer = self.dormant_operation_bindings(module, value.span)?;
        match self.evaluate_source_static(
            value,
            environment,
            check::plans::StaticCategory::Operation,
            requested,
            &outer,
            module,
            inside_formal_meaning,
        )? {
            instances::StaticValue::Operation(operation) => Ok(Some(operation)),
            instances::StaticValue::Deferred => Ok(None),
            _ => Err(self.dormant_error(
                module,
                value.span,
                ErrorCode::TypeMismatch,
                "dormant operation differs from its original static category",
            )?),
        }
    }

    fn dormant_operation_root(
        &mut self,
        module: &str,
        operation: &ResolvedStatic,
        environment: &StaticEnvironment,
        requested: [bool; 3],
        inactive: bool,
    ) -> Result<(), CompileError> {
        let original = self.original_operation(environment.owner, module, operation)?;
        let mut leaf = original;
        while let StaticOpKind::Repeat(_, child) = &leaf.kind {
            self.tick(module, leaf.span)?;
            leaf = child;
        }
        let name = match &leaf.kind {
            StaticOpKind::Name(name) | StaticOpKind::Specialize { name, .. } => Some(name),
            _ => None,
        };
        let direct = if let Some(name) = name {
            self.charge(module, name.span, 8)?;
            self.locals().try_reference_site(name).and_then(|site| {
                (site.definition() == environment.owner)
                    .then(|| (site, self.locals().usage(name).target))
            })
        } else {
            None
        };
        if let Some((site, ResolvedUse::Global(target))) = direct {
            // Direct runtime declaration/group transforms and legacy sealed
            // literal repetition are not opaque one-owner Op providers.
            // Their retained ordinary Nat counts still visit every child,
            // including under zero copies or an unresolved outer count.
            let mut value = operation;
            while let ResolvedStaticKind::Repeat {
                power,
                count,
                child,
            } = &value.kind
            {
                if let Some(count_value) = self.evaluate_plan_natural_partial(count, environment)? {
                    self.closed_repeat_count(count_value, *power, module, count.span)?;
                }
                value = child;
            }
            match target {
                Target::Declaration(target) => {
                    self.charge(module, operation.span, 12)?;
                    let Some(plan) = self.source.static_calls.get(&site) else {
                        return Err(self.dormant_error(
                            module,
                            operation.span,
                            ErrorCode::TypeMismatch,
                            "direct dormant transform lacks its original call plan",
                        )?);
                    };
                    if plan.owner != environment.owner
                        || plan.module != environment.module
                        || plan.target != target
                        || plan.callee.site != site
                        || plan.callee.target != ResolvedUse::Global(Target::Declaration(target))
                        || plan.callee.local.is_some()
                        || requested
                            .iter()
                            .zip(plan.access)
                            .any(|(requested, available)| *requested && !available)
                    {
                        return Err(self.dormant_error(module, operation.span, ErrorCode::TypeMismatch,
                            "direct dormant transform differs from its original call identity or access")?);
                    }
                    if let Some(instance) =
                        self.closed_call_instance(site, module, operation.span)?
                    {
                        if !inactive
                            || !self.instance_is_active(&instance, module, operation.span)?
                        {
                            let body = self.materialize_instance(instance, module, operation.span);
                            if matches!(&body, Err(error) if error.code == ErrorCode::Limit)
                                && self.has_direct_recursion(target)
                            {
                                self.record_expansion_site(module, operation.span);
                            }
                            body?;
                        }
                    }
                    return Ok(());
                }
                Target::Primitive(_) => return Ok(()),
                Target::Type(_) => {
                    return Err(self.dormant_error(
                        module,
                        operation.span,
                        ErrorCode::TypeMismatch,
                        "a type declaration is not an operation provider",
                    )?);
                }
            }
        }
        self.closed_operation(module, operation, environment, requested, false)
            .map(|_| ())
    }

    fn unbound_operation(
        &mut self,
        module: &str,
        name: &Ident,
        environment: &StaticEnvironment,
    ) -> Result<bool, CompileError> {
        self.tick(module, name.span)?;
        let ResolvedUse::Local(id) = self.locals().usage(name).target else {
            return Ok(false);
        };
        let binding = self.locals().info(id);
        self.charge(
            module,
            name.span,
            (binding.key.name.len() + 3).saturating_mul(environment.operations.len() + 1),
        )?;
        let binding = self.locals().info(id);
        if id.definition() == environment.owner
            && binding.kind == super::super::resolve::locals::BindingKind::StaticOperation
            && environment.operations.contains_key(&binding.key)
        {
            return Ok(self
                .concrete_context
                .current
                .as_ref()
                .is_none_or(|instance| !instance.operations.contains_key(&binding.key)));
        }
        Err(self.dormant_error(
            module,
            name.span,
            ErrorCode::TypeMismatch,
            "only an unbound original Op formal can defer an operation request",
        )?)
    }

    pub(super) fn check_dormant_operations(&mut self) -> Result<(), CompileError> {
        let previous = self.checking;
        let result = self.check_dormant_operations_inner(None);
        self.checking = previous;
        result
    }

    /// Closed function pairs remain semantic obligations in unused generic
    /// bodies and zero-count regions. Both source adapters use this same gate.
    pub(super) fn check_dormant_function_contracts(&mut self) -> Result<(), CompileError> {
        let previous = self.checking;
        let result = (|| {
            for ordinal in 0..self.source.obligations.len() {
                let obligation = &self.source.obligations[ordinal];
                let check::ObligationKind::FunctionEquality {
                    implementation,
                    specification,
                } = obligation.kind
                else {
                    continue;
                };
                let (definition, span) = (obligation.definition, obligation.span);
                self.checking = Some(definition);
                let _frame = self.work_frame(definition);
                let module = self
                    .source
                    .resolution
                    .declaration(definition)
                    .name
                    .0
                    .clone();
                if self.effect_in_module(&module, implementation)
                    == Some(crate::ir::Effect::Observe)
                {
                    self.instrument_contract_evidence(
                        &module,
                        span,
                        implementation,
                        specification,
                    )?;
                } else {
                    self.function_contract_evidence(&module, span, implementation, specification)?;
                }
            }
            Ok(())
        })();
        self.checking = previous;
        result
    }

    /// Every concrete owner revisits its original dead/zero source obligations
    /// before executable-body reuse. No placeholder actual or function handle
    /// stands in for a genuinely unbound original formal.
    pub(super) fn check_dormant_instance(
        &mut self,
        instance: Arc<instances::ClosedInstance>,
        module: &str,
        span: Span,
    ) -> Result<(), CompileError> {
        self.check_dormant_instance_with_replay(
            instance,
            module,
            span,
            false,
            instances::Expansion::Ordinary,
        )?;
        self.drain_decreasing_calls()
    }

    pub(super) fn check_dormant_instance_with_replay(
        &mut self,
        instance: Arc<instances::ClosedInstance>,
        module: &str,
        span: Span,
        replay_mixed_control: bool,
        expansion: instances::Expansion,
    ) -> Result<(), CompileError> {
        let owner = instance.definition;
        let frame = self.enter_instance_for(instance, module, span, expansion)?;
        let result = (|| {
            let sites = self.dormant_sites(owner, module, span)?;
            self.check_dormant_operations_inner(Some(&sites))?;
            self.check_dormant_controls_inner(Some(&sites), replay_mixed_control)
        })();
        self.leave_instance(frame);
        result
    }

    pub(super) fn drain_decreasing_calls(&mut self) -> Result<(), CompileError> {
        if self.concrete_context.iterating.is_some()
            || self.concrete_context.draining
            || self.concrete_context.pending_calls.is_empty()
        {
            return Ok(());
        }
        // Finish every independent closed-body check before returning to
        // the caller. Discovering another decreasing call adds work here
        // instead of recursively materializing another native root.
        self.concrete_context.draining = true;
        let result = (|| {
            while let Some((record, (instance, module, span))) =
                self.concrete_context.pending_calls.pop_first()
            {
                self.materialize_instance(instance, &module, span)?;
                self.concrete_context.checked_decreasing.insert(record);
            }
            Ok(())
        })();
        self.concrete_context.draining = false;
        result
    }

    fn dormant_static_span(
        &mut self,
        node: super::NodeId,
        module: &str,
        declaration_span: Span,
    ) -> Result<Span, CompileError> {
        let lookup_work = 1 + self.dormant_static_spans.len().max(1).ilog2() as usize;
        self.charge(module, declaration_span, lookup_work)?;
        if let Some(&span) = self.dormant_static_spans.get(&node) {
            return Ok(span);
        }
        let plan = &self.source.body_statics[&node];
        let mut work = self.work;
        let checked = (|| {
            let Some(original) = self.locals().original_node_budgeted(node, |at, cells| {
                self.charge_at(&mut work, module, at, cells)
            })?
            else {
                let message = "dormant static root lacks its original source association";
                self.charge_at(&mut work, module, declaration_span, message.len() + 1)?;
                return Err(self.error(module, declaration_span, ErrorCode::TypeMismatch, message));
            };
            let span = original.span();
            let source = match original {
                OriginalNode::Operation(original) => BodyStaticOriginal::Operation(original),
                OriginalNode::Natural(original) => BodyStaticOriginal::Natural(original),
                OriginalNode::Expression(original) => BodyStaticOriginal::Expression(original),
                _ => {
                    let message = "dormant static root has a different original syntax category";
                    self.charge_at(&mut work, module, span, message.len() + 1)?;
                    return Err(self.error(module, span, ErrorCode::TypeMismatch, message));
                }
            };
            original_body_static(
                &self.source,
                &self.locals(),
                plan.owner,
                plan.module,
                source,
                &mut |at, cells| self.charge_at(&mut work, module, at, cells),
                &|at, message| self.error(module, at, ErrorCode::TypeMismatch, message),
            )?;
            Ok(span)
        })();
        self.work = work;
        let span = checked?;
        self.charge(module, span, lookup_work + 1)?;
        // Original AST and plan tables stay fixed throughout this compilation.
        // Each concrete instance still evaluates the plan in its own bindings.
        self.dormant_static_spans.insert(node, span);
        Ok(span)
    }

    pub(super) fn has_direct_recursion(&self, owner: Key) -> bool {
        !self.force_typed_root
            && self.concrete_context.iterating != Some(owner)
            && self
                .dormant_sites_by_owner
                .as_ref()
                .and_then(|index| index.get(&owner))
                .is_some_and(|sites| sites.direct_recursion)
    }

    pub(super) fn plain_forwarding(&self, owner: Key) -> bool {
        self.dormant_sites_by_owner
            .as_ref()
            .and_then(|index| index.get(&owner))
            .is_some_and(|sites| sites.plain_forwarding)
    }

    // Choose the plain Raw producer before visiting a concrete body. A call
    // to a helper or any richer expression can require the full v5 supplies,
    // even inside a suspended self-call. Keep those on the general path.
    fn plain_recursive_body(
        &mut self,
        owner: Key,
        module: &str,
        span: Span,
    ) -> Result<bool, CompileError> {
        let interface = &self.source.interfaces[&owner];
        if !matches!(self.originals, Originals::Project(_))
            || interface.declares_access
            || interface.statics.len() != 2
            || !interface
                .statics
                .iter()
                .any(|formal| matches!(formal.kind, StaticKind::Operation { .. }))
        {
            return Ok(false);
        }
        self.charge(module, span, 3)?;
        let Some(nodes) = self.locals().original_nodes(owner) else {
            return Ok(false);
        };
        let uses = self.source.lexical[&owner].resolved_uses();
        let mut work = self.work;
        self.charge_at(
            &mut work,
            module,
            span,
            nodes.len().saturating_add(uses.len()),
        )?;
        let plain = nodes.iter().all(|node| match node {
            OriginalNode::Expression(expr) => matches!(
                expr.kind,
                ExprKind::StaticIf { .. } | ExprKind::Call { .. } | ExprKind::Name(_)
            ),
            _ => true,
        }) && uses.iter().all(|usage| {
            matches!(usage.target, ResolvedUse::Local(_))
                || usage.target == ResolvedUse::Global(Target::Declaration(owner))
        });
        self.work = work;
        Ok(plain)
    }

    fn dormant_sites(
        &mut self,
        owner: Key,
        module: &str,
        span: Span,
    ) -> Result<Arc<DormantSites>, CompileError> {
        if self.dormant_sites_by_owner.is_none() {
            let rows = self.source.obligations.len()
                + self.source.body_statics.len()
                + self.source.static_calls.len();
            let lookup = self.declarations.len().max(1).ilog2() as usize + 2;
            self.charge(module, span, rows.saturating_mul(lookup) + 1)?;
            let mut index: BTreeMap<Key, DormantSites> = BTreeMap::new();
            // Preserve source-table order within each owner. Only enumeration
            // is shared; the concrete environment still controls each check.
            for (ordinal, obligation) in self.source.obligations.iter().enumerate() {
                index
                    .entry(obligation.definition)
                    .or_default()
                    .obligations
                    .push(ordinal);
            }
            for (&node, plan) in &self.source.body_statics {
                index.entry(plan.owner).or_default().body_statics.push(node);
            }
            for (&site, plan) in &self.source.static_calls {
                let sites = index.entry(plan.owner).or_default();
                sites.static_calls.push(site);
                sites.direct_recursion |= plan.owner == plan.target;
            }
            for (&key, sites) in &mut index {
                if sites.direct_recursion {
                    sites.plain_forwarding = self.plain_recursive_body(key, module, span)?;
                }
            }
            self.dormant_sites_by_owner = Some(
                index
                    .into_iter()
                    .map(|(owner, sites)| (owner, Arc::new(sites)))
                    .collect(),
            );
        }
        let index = self.dormant_sites_by_owner.as_ref().unwrap();
        self.charge(module, span, index.len().max(1).ilog2() as usize + 2)?;
        Ok(self
            .dormant_sites_by_owner
            .as_ref()
            .unwrap()
            .get(&owner)
            .cloned()
            .unwrap_or_default())
    }

    fn check_dormant_operations_inner(
        &mut self,
        sites: Option<&DormantSites>,
    ) -> Result<(), CompileError> {
        let Some((&first, declaration)) = self.declarations.first_key_value() else {
            return Ok(());
        };
        let at = declaration.span;
        let root_module = self.dormant_module(first, at)?;
        for ordinal in dormant_ordinals(self.source.obligations.len(), sites) {
            self.tick(&root_module, at)?;
            let obligation = &self.source.obligations[ordinal];
            let check::ObligationKind::MeaningEquality { required, .. } = obligation.kind else {
                continue;
            };
            let EvidenceSubject::Operation { .. } = &obligation.plan.subject else {
                continue;
            };
            let (owner, span) = (obligation.definition, obligation.span);
            let module = self.dormant_module(owner, span)?;
            self.charge(&module, span, 2)?;
            let obligation = &self.source.obligations[ordinal];
            let EvidenceSubject::Operation { operation, .. } = &obligation.plan.subject else {
                unreachable!()
            };
            let operation = Arc::clone(operation);
            let environment = Arc::clone(&obligation.plan.environment);
            self.visit_dormant_environment(&environment, &module, span, |compiler, _inactive| {
                let Some(actual) = compiler.closed_operation(
                    &module,
                    &operation,
                    &environment,
                    [false; 3],
                    true,
                )?
                else {
                    return Ok(());
                };
                let meaning = &compiler.meanings[&required];
                let mut work = compiler.work;
                let charged = (|| {
                    let mut charge = |cells| compiler.charge_at(&mut work, &module, span, cells);
                    charge_port_copy(&meaning.basis, 1, &mut charge)?;
                    charge_port_copy(&meaning.codomain, 1, &mut charge)?;
                    charge(meaning.matrix.entries().len() + 1)
                })();
                compiler.work = work;
                charged?;
                let meaning = &compiler.meanings[&required];
                let requirement = RequiredOperation {
                    basis: meaning.basis.clone(),
                    codomain: meaning.codomain.clone(),
                    access: [false; 3],
                    meaning: Some(meaning.matrix.clone()),
                };
                compiler.validate_required_operation(&requirement, &actual, &module, operation.span)
            })?;
        }
        // Standalone original body statics do not require an incidental call
        // or Meaning obligation. Visit their closed siblings even when an
        // initializer is unused or a fold executes zero times.
        let all_sites;
        let sites = match sites {
            Some(sites) => sites,
            None => {
                self.charge(
                    &root_module,
                    at,
                    self.source.body_statics.len() + self.source.static_calls.len() + 2,
                )?;
                all_sites = DormantSites {
                    body_statics: self.source.body_statics.keys().copied().collect(),
                    static_calls: self.source.static_calls.keys().copied().collect(),
                    ..DormantSites::default()
                };
                &all_sites
            }
        };
        for &node in &sites.body_statics {
            self.tick(&root_module, at)?;
            let plan = &self.source.body_statics[&node];
            if matches!(plan.kind, BodyStaticKind::PrimitiveCall { .. }) {
                continue;
            }
            let owner = plan.owner;
            let declaration_span = self.declarations[&owner].span;
            let module = self.dormant_module(owner, declaration_span)?;
            let span = self.dormant_static_span(node, &module, declaration_span)?;
            self.charge(&module, span, 6)?;
            let plan = &self.source.body_statics[&node];
            let (naturals, operation, range) = match &plan.kind {
                BodyStaticKind::Binding { value, .. } | BodyStaticKind::Natural { value } => {
                    (vec![Arc::clone(value)], None, false)
                }
                BodyStaticKind::Predicate { left, right, .. } => {
                    (vec![Arc::clone(left), Arc::clone(right)], None, false)
                }
                BodyStaticKind::Fold { start, end, .. } => {
                    (vec![Arc::clone(start), Arc::clone(end)], None, true)
                }
                BodyStaticKind::Operation {
                    operation,
                    requested,
                    ..
                } => (Vec::new(), Some((Arc::clone(operation), *requested)), false),
                BodyStaticKind::PrimitiveCall { .. } => {
                    unreachable!("primitive operands retain separate natural roots")
                }
            };
            let environment = Arc::clone(&plan.environment);
            self.visit_dormant_environment(&environment, &module, span, |compiler, inactive| {
                let mut start = None;
                for (ordinal, natural) in naturals.iter().enumerate() {
                    let value = compiler.evaluate_plan_natural_partial(natural, &environment)?;
                    if ordinal == 0 {
                        start = value;
                    } else if range
                        && matches!((start,value),(Some(start),Some(end)) if start > end)
                    {
                        return Err(compiler.dormant_error(
                            &module,
                            span,
                            ErrorCode::TypeMismatch,
                            "original static fold has reversed closed bounds",
                        )?);
                    }
                }
                if let Some((operation, requested)) = &operation {
                    compiler.dormant_operation_root(
                        &module,
                        operation,
                        &environment,
                        *requested,
                        inactive,
                    )?;
                }
                Ok(())
            })?;
        }
        for &site in &sites.static_calls {
            self.tick(&root_module, at)?;
            let plan = &self.source.static_calls[&site];
            if plan.arguments.is_empty() {
                continue;
            }
            let (owner, span) = (plan.owner, self.declarations[&plan.owner].span);
            let module = self.dormant_module(owner, span)?;
            self.charge(&module, span, 1)?;
            let environment = Arc::clone(&self.source.static_calls[&site].environment);
            self.visit_dormant_environment(&environment, &module, span, |compiler, inactive| {
                if let Some(instance) = compiler.closed_call_instance(site, &module, span)? {
                    if let Some(record) = instance
                        .record
                        .filter(|_| !inactive && !compiler.checked_static_calls.is_empty())
                    {
                        let offset = compiler.source.lexical[&owner].usage(site).span.start;
                        compiler.charge(
                            &module,
                            span,
                            (module.len() + 3)
                                .saturating_mul(compiler.checked_static_calls.len() + 1),
                        )?;
                        if compiler
                            .checked_static_calls
                            .get(&(module.clone(), offset))
                            .is_some_and(|records| records.contains(&record))
                        {
                            // The active invocation checked the callee's dormant
                            // obligations and the original body was accepted in
                            // this exact context by Lean.
                            return Ok(());
                        }
                    }
                    // Active direct Nat recursion is already proved decreasing.
                    // Each complete identity still needs its own native body.
                    if !inactive
                        && !compiler.force_typed_root
                        && !compiler.concrete_context.finite_transform
                        && instance.definition == owner
                        && (instance.operations.is_empty()
                            || compiler.plain_forwarding(owner)
                                && instance.forwarded_provider().is_some())
                        && compiler.decreases(owner, &instance.interface.naturals)
                    {
                        if let Some(record) = instance.record {
                            compiler.charge(
                                &module,
                                span,
                                2 + compiler.instances.len().max(1).ilog2() as usize,
                            )?;
                            if !compiler
                                .concrete_context
                                .checked_decreasing
                                .contains(&record)
                                && !compiler
                                    .concrete_context
                                    .pending_calls
                                    .contains_key(&record)
                            {
                                compiler.charge(&module, span, module.len() + 2)?;
                                compiler
                                    .concrete_context
                                    .pending_calls
                                    .insert(record, (instance, module.clone(), span));
                            }
                            return Ok(());
                        }
                    }
                    // All actuals and their formal contracts were checked by
                    // the binder. An inactive edge back to this exact active
                    // instance cannot execute; its selected body is already
                    // being checked. Independent closed callees still recurse.
                    if !inactive || !compiler.instance_is_active(&instance, &module, span)? {
                        // A closed Op callee is checked here as finite body
                        // evidence. Its original typed call and all supplies
                        // are independently checked by the enclosing v5 root.
                        let selected = compiler.force_typed_root;
                        compiler.force_typed_root &= instance.operations.is_empty();
                        let target = instance.definition;
                        let body = compiler.materialize_instance(instance, &module, span);
                        compiler.force_typed_root = selected;
                        if matches!(&body, Err(error) if error.code == ErrorCode::Limit)
                            && compiler.has_direct_recursion(target)
                        {
                            let usage = compiler.source.lexical[&owner].usage(site).span;
                            compiler.record_expansion_site(&module, usage);
                        }
                        body?;
                    }
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Check all original categories/siblings and formal access demands before
    /// deferral; only a complete substitution can obtain an actual instance.
    fn closed_call_instance(
        &mut self,
        site: UseSiteId,
        module: &str,
        at: Span,
    ) -> Result<Option<Arc<instances::ClosedInstance>>, CompileError> {
        self.tick(module, at)?;
        let plan = &self.source.static_calls[&site];
        let (owner, target, node) = (plan.owner, plan.target, plan.node);
        let mut work = self.work;
        let arguments = (|| {
            self.charge_at(
                &mut work,
                module,
                at,
                plan.arguments.len().saturating_mul(2) + 16,
            )?;
            if self
                .source
                .resolution
                .try_declaration(owner)
                .is_none_or(|declaration| {
                    declaration.module != plan.module || declaration.name.0 != module
                })
                || plan.environment.owner != owner
                || plan.environment.module != plan.module
                || self
                    .source
                    .lexical
                    .get(&owner)
                    .is_none_or(|table| !self.locals().original_table_is(owner, table))
                || self
                    .source
                    .lexical
                    .get(&owner)
                    .and_then(|table| table.try_usage(site))
                    .is_none_or(|usage| {
                        usage.target != ResolvedUse::Global(Target::Declaration(target))
                    })
                || plan.source_effect != self.effect_in_module(module, target)
            {
                let message = "dormant call differs from its original collection and source effect";
                self.charge_at(&mut work, module, at, message.len() + 1)?;
                return Err(self.error(module, at, ErrorCode::TypeMismatch, message));
            }
            let expression = self.locals().original_node_budgeted(node, |span, cells| {
                self.charge_at(&mut work, module, span, cells)
            })?;
            let Some(OriginalNode::Expression(expression)) = expression else {
                let message = "dormant call lacks its original expression association";
                self.charge_at(&mut work, module, at, message.len() + 1)?;
                return Err(self.error(module, at, ErrorCode::TypeMismatch, message));
            };
            let runtime = matches!(expression.kind, ExprKind::Call { .. });
            for actual in &plan.arguments {
                self.charge_at(
                    &mut work,
                    module,
                    actual.value.span,
                    actual.formal.name.len() + 2,
                )?;
            }
            Ok((
                plan.arguments.clone(),
                Arc::clone(&plan.environment),
                runtime,
            ))
        })();
        self.work = work;
        let (arguments, environment, runtime) = arguments?;
        let outer = self.dormant_operation_bindings(module, at)?;
        if runtime {
            self.bind_runtime_source_instance_partial(
                target,
                &arguments,
                &environment,
                &outer,
                module,
                at,
            )
        } else {
            self.bind_source_instance_partial(target, &arguments, &environment, &outer, module, at)
        }
    }
}
