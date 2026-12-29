//! Original body type, owner, capability and dependency judgments.
use super::super::ast::*;
use super::super::ordinary::{self, Boolean, OperandFailure};
use super::super::pattern::{self, BindingContext};
use super::super::resolve::Target;
use super::super::resolve::locals::{BindingKind, ResolvedUse};
use super::super::types::Stage;
use super::*;
use crate::frontend::diagnostic::{ControlFlowBoundary, QuantumOwnershipBoundary};
use crate::ir::Effect;

// These explanations are attached only after an existing rejection. They do
// not select a physical operation, inspect arguments or change acceptance.
const RUST_AFFINE_OWNERSHIP: &str =
    "Rust's ordinary ownership is affine. An owned value may be left unused.";

fn can_return_statement(implicit: bool, fold: bool, index: usize, count: usize) -> bool {
    implicit && !fold && count != 0 && index == count - 1
}

fn disposal_error(
    span: Span,
    message: impl std::fmt::Display,
    boundary: QuantumOwnershipBoundary,
) -> SourceError {
    SourceError::new(
        "ownership",
        span,
        format!(
            "{message}. In Qleisli, implicit quantum destruction is forbidden. {RUST_AFFINE_OWNERSHIP} Qleisli ownership is linear for values containing live `Q<T>`. Scope exit leaves that obligation open. Account for the value according to its resource contract. Measurement, discard, reset and checked clean discharge are distinct. Reset returns a fresh quantum owner."
        ),
    )
    .with_ownership_boundary(boundary)
}

fn unresolved_function_error(name: &Ident) -> SourceError {
    let mut message = format!("unresolved function {}", name.text);
    let explanation = match name.text.as_str() {
        "phase_eighth" => {
            "; use language primitive global_phase_eighth without an import for the exact global scalar; import std::gate::t for the derived relative phase gate."
        }
        "drop" | "forget" => {
            return SourceError::new(
                "name",
                name.span,
                format!(
                    "{message}. In Qleisli, there is no built-in Rust drop or forget operation. {RUST_AFFINE_OWNERSHIP} Ordinary Bit/Unit may be unused or matched by _. If a value contains live Q<T>, Qleisli's linear ownership requires returning it or explicitly consuming it as permitted by its resource contract. Scope exit leaves that obligation open. Measurement, discard, reset and checked clean discharge have distinct meanings. Reset returns a fresh owner."
                ),
            )
            .with_ownership_boundary(QuantumOwnershipBoundary::UnresolvedDisposal);
        }
        "clone" | "copy" => {
            "; there is no built-in Rust Clone/Copy operation. Ordinary data such as Bit/Unit is reusable; if a value contains live Q<T>, reusing a description or a basis label does not duplicate that owner."
        }
        "default" => {
            "; there is no built-in Rust Default operation. Ordinary Bit/Unit can be constructed explicitly; quantum preparation is explicit and cannot be inferred from Default. This includes Q<Unit> and products containing quantum owners; zero physical width does not grant Default."
        }
        "hash" => {
            "; there is no built-in ordinary hash operation. Ordinary values may use explicitly defined classical functions. If a value contains live Q<T>, it has no ordinary Eq/Ord/Hash, including nested and zero-width owners. Owner/provenance identity and wire identity are not quantum-state equality. Coherent basis comparison needs an explicit reversible operation; quantum-state testing or tomography needs its own protocol with declared effects. A resolved function named hash retains its ordinary type, ownership and effect checks."
        }
        _ => "",
    };
    message.push_str(explanation);
    SourceError::new("name", name.span, message)
}

mod aggregate;
mod classical;
mod matching;
mod operations;
mod places;
mod quantum_matching;
mod special;
use classical::ClassicalPlace;

struct PatternBinding<'a, 'ast> {
    scope: &'a mut Scope,
    index: &'a Index<'ast>,
    budget: &'a Budget,
}
impl BindingContext<Pattern> for PatternBinding<'_, '_> {
    type Value = Ty;
    type Error = SourceError;
    fn linear(&self, value: &Ty) -> bool {
        value.linear()
    }
    fn matches_shape(&self, value: &Ty, arity: usize) -> bool {
        value.pattern_fields(arity).is_some()
    }
    fn consume_fields(&mut self, value: Ty) -> Vec<Ty> {
        match value.kind {
            Kind::Tuple(fields) => fields,
            _ => unreachable!("checked product pattern"),
        }
    }
    fn bind_name(&mut self, name: &Ident, span: Span, value: Ty) -> Result<()> {
        bind_name(name, value, self.index, self.scope, self.budget, span)
    }
    fn wildcard_error(&self, span: Span) -> SourceError {
        disposal_error(
            span,
            "wildcard would discard quantum ownership",
            QuantumOwnershipBoundary::ImplicitDisposal,
        )
    }
    fn duplicate_error(&self, span: Span) -> SourceError {
        SourceError::new("binding", span, "duplicate name in binding pattern")
    }
    fn shape_error(&self, span: Span, arity: usize, value: &Ty) -> SourceError {
        let help = if value
            .quantum_basis()
            .and_then(Ty::tuple_fields)
            .is_some_and(|fields| fields.len() == 2)
        {
            "; help: a quantum register is one owner; call `split` to obtain its immediate product fields, then split any nested register separately"
        } else {
            ""
        };
        SourceError::new(
            "type",
            span,
            if arity == 0 {
                format!(
                    "empty pattern requires ordinary Unit, found `{}`",
                    value.display(Stage::Runtime)
                )
            } else {
                format!(
                    "tuple pattern requires a tuple value with the same immediate arity: expected a tuple of {arity} immediate fields, found `{}`{help}",
                    value.display(Stage::Runtime)
                )
            },
        )
    }
}
pub(super) fn bind(
    pattern: &Pattern,
    value: Ty,
    index: &Index<'_>,
    scope: &mut Scope,
    budget: &Budget,
) -> Result<()> {
    budget.ty(pattern.span, &value)?;
    pattern_work(pattern, budget)?;
    pattern::bind(
        pattern,
        value,
        &mut BTreeSet::new(),
        &mut PatternBinding {
            scope,
            index,
            budget,
        },
    )
}
pub(super) fn pattern_work(pattern: &Pattern, budget: &Budget) -> Result<()> {
    budget.charge(pattern.span, 1)?;
    let mut pending = vec![(pattern, 1usize)];
    while let Some((node, depth)) = pending.pop() {
        budget.charge(node.span, 2)?;
        if depth > 64 {
            return Err(SourceError::new(
                "limit",
                node.span,
                "binding pattern exceeds depth 64",
            ));
        }
        if let PatternKind::Tuple(fields) = &node.kind {
            if fields.len() > 64 {
                return Err(SourceError::new(
                    "limit",
                    node.span,
                    "binding tuple exceeds 64 fields",
                ));
            }
            budget.charge(node.span, fields.len())?;
            pending.extend(fields.iter().rev().map(|field| (field, depth + 1)));
        } else if let PatternKind::Name(name) = &node.kind {
            budget.charge(name.span, name.text.len() + 1)?;
        }
    }
    Ok(())
}
fn bind_name(
    name: &Ident,
    value: Ty,
    index: &Index<'_>,
    scope: &mut Scope,
    budget: &Budget,
    span: Span,
) -> Result<()> {
    let info = index.table.binder(index.binder(name));
    if let Some(key) = info.shadowed.map(|id| index.table.key(id)) {
        if matches!(
            info.kind,
            super::super::resolve::locals::BindingKind::Runtime
        ) && (scope.naturals.contains_key(key)
            || scope.bases.contains_key(key)
            || scope.operations.contains_key(key))
        {
            return Err(SourceError::new(
                "shadow",
                span,
                format!("binding {} shadows a static parameter/index", name.text),
            ));
        }
        if scope
            .values
            .get(key)
            .is_some_and(|binding| binding.ty.linear())
        {
            return Err(disposal_error(
                span,
                format!("binding `{}` would drop a live quantum owner", name.text),
                QuantumOwnershipBoundary::ImplicitDisposal,
            ));
        }
    }
    let size = budget.ty(span, &value)?;
    if let Some(limit) = budget.limits.retained_scope_cells {
        let mut cells = 0usize;
        for (key, retained) in &scope.values {
            budget.charge(span, 1)?;
            if info.shadowed.map(|id| index.table.key(id)) != Some(key) {
                cells = cells
                    .checked_add(budget.ty(span, &retained.ty)?)
                    .ok_or_else(|| SourceError::new("limit", span, "scope type count overflow"))?;
            }
        }
        crate::frontend::work::shared("retained_scope", "type_cells", limit, cells, size);
        if cells.checked_add(size).is_none_or(|n| n > limit) {
            return Err(SourceError::new(
                "limit",
                span,
                "scope exceeds 16384 retained type cells",
            ));
        }
    }
    budget.charge(span, 2)?;
    let identity = scope.next_binding.get();
    scope.next_binding.set(
        identity
            .checked_add(1)
            .ok_or_else(|| SourceError::new("limit", span, "binding identity exhausted"))?,
    );
    if let Some(previous) = info.shadowed {
        scope.values.remove(index.table.key(previous));
    }
    scope.values.insert(
        budget.key(span, &info.key)?,
        Binding {
            identity,
            ty: value,
        },
    );
    Ok(())
}

pub(super) fn check(p: &mut Program<'_>, id: DefId) -> Result<(BodyEffects, Vec<(DefId, Span)>)> {
    let declaration = p.decl(id);
    let interface = &p.interfaces[&id];
    let mut quantum_interface = false;
    for ty in interface.params.iter().chain([&interface.result]) {
        p.budget.ty(declaration.span, ty)?;
        quantum_interface |= ty.linear();
    }
    p.budget.charge(declaration.span, interface.statics.len())?;
    quantum_interface |= interface
        .statics
        .iter()
        .any(|formal| matches!(formal.kind, StaticKind::Operation { .. }));
    let mut scope = declarations::scope(interface, &p.helpers, &p.budget, declaration.span)?;
    scope.nominals = Arc::clone(&p.nominals);
    let index = &p.indices[&id];
    let mut accessed = Vec::new();
    for (parameter, ty) in declaration.params.iter().zip(&interface.params) {
        bind(
            &parameter.pattern,
            p.budget.copy_ty(parameter.span, ty)?,
            index,
            &mut scope,
            &p.budget,
        )?;
        if let Some((_, marker)) = parameter.access {
            let PatternKind::Name(name) = &parameter.pattern.kind else {
                unreachable!("access parameter has one named owner");
            };
            let key = index.table.key(index.binder(name));
            let identity = scope
                .values
                .get(key)
                .expect("checked access owner binding")
                .identity;
            p.budget.charge(marker, 2)?;
            accessed.push((p.budget.key(marker, key)?, identity, marker));
        }
    }
    let expected = p
        .budget
        .copy_ty(declaration.return_type.span, &interface.result)?;
    let meaning_domain = if declaration.kind == FnKind::Meaning {
        Some(
            p.budget
                .copy_ty(declaration.span, interface.meaning_input())?,
        )
    } else {
        None
    };
    let mut checker = Checker {
        program: p,
        definition: id,
        effects: BodyEffects::new(declaration.span),
        edges: Vec::new(),
        depth: 0,
        current_node: None,
        natural_plans: BTreeMap::new(),
        plan_regions: Vec::new(),
    };
    if quantum_interface {
        checker.effects.mark_quantum();
    }
    if let Some((_, _, marker)) = accessed.first() {
        checker.effects.require_unitary(id, *marker);
    }
    for formal in &checker.program.interfaces[&id].statics {
        checker.program.budget.charge(declaration.span, 1)?;
        if let StaticKind::Operation {
            meaning: Some(meaning),
            ..
        } = formal.kind
        {
            checker.edges.push((meaning, declaration.span));
        }
    }
    match &declaration.body {
        FnBody::Natural(_) => {
            unreachable!("static helpers were checked before runtime declarations")
        }
        FnBody::Basis(body) => {
            let found = checker.basis_expr(body, &mut scope)?;
            normalize::expect(
                &found,
                &expected,
                &scope.context,
                body.span,
                &checker.program.budget,
            )?;
        }
        FnBody::Meaning {
            permutation,
            function,
        } => {
            normalize::expect(
                meaning_domain.as_ref().expect("Meaning domain"),
                &expected,
                &scope.context,
                declaration.span,
                &checker.program.budget,
            )?;
            checker.meaning(*permutation, function, &expected, &scope)?;
        }
        FnBody::MeaningReference { function } => checker.meaning_reference(
            function,
            meaning_domain.as_ref().expect("Meaning domain"),
            &expected,
            &scope,
        )?,
        FnBody::MeaningCompose { first, second } => checker.meaning_binary(
            first,
            second,
            false,
            meaning_domain.as_ref().expect("Meaning domain"),
            &expected,
            &scope,
        )?,
        FnBody::MeaningTensor { left, right } => checker.meaning_binary(
            left,
            right,
            true,
            meaning_domain.as_ref().expect("Meaning domain"),
            &expected,
            &scope,
        )?,
        FnBody::Quantum(body) => {
            checker.block(body, &mut scope, Some(&expected))?;
            for (key, identity, marker) in accessed {
                checker.tick(marker)?;
                if scope
                    .values
                    .remove(&key)
                    .is_none_or(|binding| binding.identity != identity)
                {
                    return Err(SourceError::new(
                        "ownership",
                        marker,
                        format!(
                            "declared access must return the original owner `{}` at scope exit",
                            key.name
                        ),
                    ));
                }
            }
            if let Some(key) = checker.live_owner(&scope, body.span)? {
                return Err(disposal_error(
                    checker.index().table.binder(key.id).span,
                    format!(
                        "quantum ownership `{}` was not returned or explicitly consumed",
                        key.name
                    ),
                    QuantumOwnershipBoundary::ImplicitDisposal,
                ));
            }
        }
    }
    Ok((checker.effects, checker.edges))
}

struct Checker<'p, 'ast> {
    program: &'p mut Program<'ast>,
    definition: DefId,
    effects: BodyEffects,
    edges: Vec<(DefId, Span)>,
    depth: usize,
    current_node: Option<super::super::resolve::locals::NodeId>,
    natural_plans: BTreeMap<BinderKey, plans::NaturalBindingPlan>,
    plan_regions: Vec<plans::StaticRegion>,
}
impl Checker<'_, '_> {
    fn index(&self) -> &Index<'_> {
        &self.program.indices[&self.definition]
    }
    fn tick(&self, span: Span) -> Result<()> {
        self.program.budget.charge(span, 1)
    }
    fn closure_error(
        &self,
        closure: &UnsupportedClosure,
        scope: &Scope,
        span: Span,
    ) -> Result<SourceError> {
        // Ranges select diagnostic candidates only. Actual lexical identities
        // and current checked owner types decide capture, never a name/annotation.
        // This expression is refused even when no candidate is a live owner.
        for usage in self.index().table.resolved_uses() {
            self.tick(usage.span)?;
            if usage.span.start < closure.body.span.start || usage.span.end > closure.body.span.end
            {
                continue;
            }
            let ResolvedUse::Local(id) = usage.target else {
                continue;
            };
            let key = self.index().table.key(id);
            if let Some(binding) = scope.values.get(key) {
                self.program.budget.ty(usage.span, &binding.ty)?;
                if binding.ty.linear() {
                    return Ok(SourceError::new(
                        "ownership",
                        usage.span,
                        format!(
                            "unrestricted closure cannot capture live quantum ownership in `{}`; pass owners explicitly to a first-order function. Runtime closure values are unsupported; no linear or one-shot callable type is provided",
                            key.name
                        ),
                    ));
                }
            } else if self.index().table.binder(id).span.end <= span.start
                && self.index().table.binder(id).kind == BindingKind::Runtime
            {
                return Ok(SourceError::new(
                    "ownership",
                    usage.span,
                    format!("quantum ownership `{}` has already been consumed", key.name),
                ));
            }
        }
        Ok(SourceError::new(
            "unsupported",
            span,
            "runtime closure values are unsupported; use a declared first-order function or a bounded static operation description",
        ))
    }
    fn live_owner<'s>(&self, scope: &'s Scope, span: Span) -> Result<Option<&'s BinderKey>> {
        let mut first: Option<&BinderKey> = None;
        for (key, binding) in &scope.values {
            self.program.budget.charge(span, 2)?;
            let mut pending = vec![&binding.ty];
            let mut linear = false;
            while let Some(ty) = pending.pop() {
                self.tick(span)?;
                match &ty.kind {
                    Kind::Q(_) => {
                        linear = true;
                        break;
                    }
                    Kind::Tuple(fields) => {
                        self.program.budget.charge(span, fields.len())?;
                        pending.extend(fields);
                    }
                    _ => {}
                }
            }
            if linear && first.is_none_or(|previous| key.id < previous.id) {
                first = Some(key);
            }
        }
        Ok(first)
    }
    fn local(&self, name: &Ident) -> Option<&BinderKey> {
        match self.index().table.usage(self.index().usage(name)).target {
            ResolvedUse::Local(id) => Some(self.index().table.key(id)),
            _ => None,
        }
    }
    fn resolve(&self, name: &Ident) -> Result<Target> {
        match self.index().table.usage(self.index().usage(name)).target {
            ResolvedUse::Global(Target::Declaration(id))
                if self.program.decl(id).kind == FnKind::Static =>
            {
                Err(SourceError::new(
                    "static",
                    name.span,
                    "a Nat helper is available only in static natural expressions",
                ))
            }
            ResolvedUse::Global(target) => Ok(target),
            ResolvedUse::Local(_) => Err(SourceError::new(
                "type",
                name.span,
                "a local value is not callable",
            )),
            ResolvedUse::Unresolved => Err(unresolved_function_error(name)),
        }
    }
    fn edge(&mut self, id: DefId, span: Span) -> Result<()> {
        self.tick(span)?;
        self.edges.push((id, span));
        Ok(())
    }
    fn capture(&self) -> plans::Capture<'_, '_> {
        plans::Capture {
            index: self.index(),
            helpers: &self.program.helpers,
            budget: &self.program.budget,
            nominals: &self.program.nominals,
        }
    }
    fn plan_environment(&self, scope: &Scope, span: Span) -> Result<Arc<plans::StaticEnvironment>> {
        plans::environment(
            self.definition,
            self.program.resolution.declaration(self.definition).module,
            scope,
            &self.natural_plans,
            &self.plan_regions,
            span,
            &self.program.budget,
        )
    }
    fn record_body_static(
        &mut self,
        node: super::super::resolve::locals::NodeId,
        environment: Arc<plans::StaticEnvironment>,
        kind: plans::BodyStaticKind,
        span: Span,
    ) -> Result<()> {
        self.program.budget.charge(span, 4)?;
        if self.program.body_statics.contains_key(&node) {
            return Err(SourceError::new(
                "source",
                span,
                "duplicate original body static plan",
            ));
        }
        self.program.body_statics.insert(
            node,
            plans::BodyStaticPlan {
                owner: self.definition,
                module: self.program.resolution.declaration(self.definition).module,
                node,
                environment,
                kind,
            },
        );
        Ok(())
    }
    fn retain_expression_statics(&mut self, expression: &Expr, scope: &Scope) -> Result<()> {
        let roots = plans::expression_natural_roots(expression, &self.program.budget)?;
        let operations = plans::expression_operations(expression, |span, count| {
            self.program.budget.charge(span, count)
        })?;
        let primitive = match &expression.kind {
            ExprKind::Call {
                callee,
                static_args,
                ..
            }
            | ExprKind::AccessCall {
                callee,
                static_args,
                ..
            } if !static_args.is_empty() => {
                self.program.budget.charge(expression.span, 3)?;
                matches!(
                    self.index().table.usage(self.index().usage(callee)).target,
                    ResolvedUse::Global(Target::Primitive(_))
                )
                .then_some((callee, static_args))
            }
            _ => None,
        };
        if roots.is_empty() && primitive.is_none() && operations.is_empty() {
            return Ok(());
        }
        let environment = self.plan_environment(scope, expression.span)?;
        for source in roots {
            self.program.budget.charge(source.span, 2)?;
            let value = Arc::new(self.capture().natural(source)?);
            self.record_body_static(
                value.node,
                Arc::clone(&environment),
                plans::BodyStaticKind::Natural { value },
                source.span,
            )?;
        }
        for (source, requested) in operations {
            self.program.budget.charge(source.span, 5)?;
            let node = self.index().node_id_static_op(source);
            let expression_node = self.original_node(expression.span)?;
            let operation = Arc::new(self.capture().operation(source)?);
            self.record_body_static(
                node,
                Arc::clone(&environment),
                plans::BodyStaticKind::Operation {
                    operation,
                    expression: expression_node,
                    requested,
                },
                source.span,
            )?;
        }
        if let Some((callee, static_args)) = primitive {
            self.program
                .budget
                .charge(expression.span, static_args.len() + 2)?;
            let arguments = static_args
                .iter()
                .map(|argument| self.capture().operation(argument).map(Arc::new))
                .collect::<Result<Vec<_>>>()?;
            let callee = self.capture().reference(callee)?;
            self.record_body_static(
                self.original_node(expression.span)?,
                environment,
                plans::BodyStaticKind::PrimitiveCall { callee, arguments },
                expression.span,
            )?;
        }
        Ok(())
    }
    fn original_node(&self, span: Span) -> Result<super::super::resolve::locals::NodeId> {
        self.current_node.ok_or_else(|| {
            SourceError::new(
                "source",
                span,
                "evidence lacks its original expression occurrence",
            )
        })
    }
    fn record_static_call(
        &mut self,
        name: &Ident,
        arguments: &[StaticOp],
        scope: &Scope,
        parameters: &[Ty],
        result: &Ty,
        access: [bool; 3],
    ) -> Result<super::super::resolve::locals::UseSiteId> {
        let callee = self.capture().reference(name)?;
        let ResolvedUse::Global(Target::Declaration(target)) = callee.target else {
            return Err(SourceError::new(
                "source",
                name.span,
                "static call plan lacks its original declaration",
            ));
        };
        let interface = &self.program.interfaces[&target];
        if arguments.len() != interface.statics.len() {
            return Err(SourceError::new(
                "source",
                name.span,
                "static call plan argument arity differs",
            ));
        }
        self.program
            .budget
            .charge(name.span, 4 + arguments.len() + parameters.len())?;
        let mut actuals = Vec::with_capacity(arguments.len());
        for (formal, value) in interface.statics.iter().zip(arguments) {
            let category = match formal.kind {
                StaticKind::Basis => plans::StaticCategory::Basis,
                StaticKind::Natural => plans::StaticCategory::Natural,
                StaticKind::Operation { .. } => plans::StaticCategory::Operation,
            };
            self.program.budget.charge(value.span, 2)?;
            actuals.push(plans::StaticActual {
                formal: self.program.budget.key(value.span, &formal.key)?,
                category,
                value: Arc::new(self.capture().operation(value)?),
            });
        }
        let plan = plans::StaticCallPlan {
            owner: self.definition,
            module: self.program.resolution.declaration(self.definition).module,
            node: self.original_node(name.span)?,
            callee,
            target,
            arguments: actuals,
            parameters: parameters
                .iter()
                .map(|ty| self.program.budget.copy_ty(name.span, ty))
                .collect::<Result<_>>()?,
            result: self.program.budget.copy_ty(name.span, result)?,
            access,
            source_effect: None,
            environment: self.plan_environment(scope, name.span)?,
        };
        let site = plan.callee.site;
        if self.program.static_calls.contains_key(&site) {
            return Err(SourceError::new(
                "source",
                name.span,
                "duplicate original static call plan occurrence",
            ));
        }
        self.program.static_calls.insert(site, plan);
        Ok(site)
    }
    fn obligation(&mut self, span: Span, kind: ObligationKind, scope: &Scope) -> Result<()> {
        self.obligation_subject(span, kind, scope, plans::EvidenceSubject::Expression)
    }
    fn obligation_subject(
        &mut self,
        span: Span,
        kind: ObligationKind,
        scope: &Scope,
        subject: plans::EvidenceSubject,
    ) -> Result<()> {
        self.record_obligation(span, kind, scope, subject, Vec::new())
    }
    fn control_obligation(
        &mut self,
        span: Span,
        scope: &Scope,
        selected: Option<&[Ty]>,
    ) -> Result<()> {
        let node = self.original_node(span)?;
        let Some(super::super::resolve::locals::OriginalNode::Expression(original)) =
            self.index().original_node(node)
        else {
            return Err(SourceError::new(
                "source",
                span,
                "control action lacks its original expression",
            ));
        };
        let owners = self.capture().runtime_owners(original, scope, selected)?;
        self.record_obligation(
            span,
            ObligationKind::ControlSectors,
            scope,
            plans::EvidenceSubject::Expression,
            owners,
        )
    }
    fn record_obligation(
        &mut self,
        span: Span,
        kind: ObligationKind,
        scope: &Scope,
        subject: plans::EvidenceSubject,
        runtime_owners: Vec<plans::RuntimeOwnerPlan>,
    ) -> Result<()> {
        self.tick(span)?;
        self.program.budget.charge(span, 4)?;
        let node = self.original_node(span)?;
        let plan = plans::EvidencePlan {
            node,
            environment: self.plan_environment(scope, span)?,
            subject,
            runtime_owners,
        };
        self.program.obligations.push(Obligation {
            id: plans::ObligationId {
                definition: self.definition,
                ordinal: self.program.obligations.len(),
            },
            definition: self.definition,
            span,
            kind,
            plan,
        });
        Ok(())
    }
    fn statement_result(
        &self,
        ty: &Ty,
        expr: Span,
        statement: Span,
        scope: &Scope,
        tail: Option<&Ty>,
    ) -> Result<()> {
        let discarded = |span| {
            disposal_error(
                span,
                "expression statement would discard quantum ownership",
                QuantumOwnershipBoundary::ImplicitDisposal,
            )
        };
        // An omitted result is Unit. Compare the already checked statement
        // only where that Unit would fail, without evaluating the RHS twice.
        if let Some(expected) = tail.filter(|t| !matches!(t.kind, Kind::Unit)) {
            if normalize::equivalent(ty, expected, &scope.context, expr, &self.program.budget)? {
                let end = statement.end;
                let semi = Span::new(end.saturating_sub(1), end);
                let mut error = if ty.linear() {
                    discarded(semi)
                } else {
                    normalize::type_shape_mismatch(&Ty::unit(), expected, semi)
                };
                if !error.message.ends_with('.') {
                    error.message.push('.');
                }
                error
                    .message
                    .push_str(" Remove this semicolon to return the value.");
                return Err(error);
            }
        }
        if ty.linear() {
            return Err(discarded(expr));
        }
        Ok(())
    }

    fn block(&mut self, block: &Block, scope: &mut Scope, expected: Option<&Ty>) -> Result<Ty> {
        self.block_with_tail(block, scope, expected, false)
    }

    fn block_with_tail(
        &mut self,
        block: &Block,
        scope: &mut Scope,
        expected: Option<&Ty>,
        fold: bool,
    ) -> Result<Ty> {
        self.tick(block.span)?;
        self.program.budget.charge(block.span, scope.values.len())?;
        let initial = self.program.budget.values(block.span, &scope.values)?;
        let outer: BTreeSet<_> = initial.values().map(|b| b.identity).collect();
        let first_local = scope.next_binding.get();
        let mut local_naturals = Vec::new();
        for (ordinal, statement) in block.statements.iter().enumerate() {
            self.tick(statement.span)?;
            match &statement.kind {
                StmtKind::StaticLet { name, value } => {
                    let info = self.index().table.binder(self.index().binder(name));
                    if info.shadowed.is_some() {
                        return Err(SourceError::new(
                            "shadow",
                            name.span,
                            "static binding cannot shadow a visible lexical binding",
                        ));
                    }
                    let normalized =
                        normalize::natural(value, self.index(), scope, None, &self.program.budget)?;
                    // Preserve the original source diagnostic before retaining
                    // a plan whose helper/reference invariants assume it passed.
                    self.program.budget.charge(name.span, 3)?;
                    let original = Arc::new(self.capture().natural(value)?);
                    let key = self.program.budget.key(name.span, &info.key)?;
                    let environment = self.plan_environment(scope, value.span)?;
                    self.program.budget.charge(name.span, 2)?;
                    self.record_body_static(
                        original.node,
                        environment,
                        plans::BodyStaticKind::Binding {
                            key: self.program.budget.key(name.span, &key)?,
                            value: Arc::clone(&original),
                        },
                        value.span,
                    )?;
                    self.program.budget.charge(name.span, key.name.len() + 2)?;
                    scope.naturals.insert(key.clone(), normalized);
                    self.natural_plans.insert(
                        self.program.budget.key(name.span, &key)?,
                        plans::NaturalBindingPlan::Initializer(original),
                    );
                    local_naturals.push(key);
                }
                StmtKind::Let { pattern, value } => {
                    let ty = self.expr(value, scope, None)?;
                    bind(pattern, ty, self.index(), scope, &self.program.budget).map_err(|mut error| {
                        if error.code == "type" && error.span == pattern.span
                            && matches!(&pattern.kind, PatternKind::Tuple(fields) if fields.len() > 2)
                            && matches!(&value.kind, ExprKind::Call { callee, .. }
                                if matches!(self.resolve(callee), Ok(Target::Primitive(primitive::Primitive::Split))))
                        {
                            error.message.push_str(". `split` returns a pair. For `join(join(a, b), c)`, write `let (ab, c) = split(q); let (a, b) = split(ab);`");
                        }
                        error
                    })?;
                }
                StmtKind::MutableLet { marker, value, .. } => {
                    let ty = self.expr(value, scope, None)?;
                    return Err(if ty.linear() {
                        SourceError::new(
                            "ownership",
                            *marker,
                            "'mut' does not grant quantum access; live quantum-containing bindings are not assignable. Use explicit consuming let rebinding or an excl/ctrl call with its required coherent-access contract",
                        )
                    } else {
                        SourceError::new(
                            "unsupported",
                            *marker,
                            "ordinary mutable bindings are unsupported in this profile; use immutable let bindings",
                        )
                    });
                }
                StmtKind::Assign { target, .. } => {
                    let key = self.local(target).ok_or_else(|| SourceError::new(
                        "name", target.span, "assignment requires a lexical binding; place assignment is unsupported"))?;
                    // Inspect the original destination before its RHS. Even
                    // q = h(q) is forbidden replacement, not linear rebinding.
                    // No RHS is executed, owner moved, or replacement emitted.
                    return Err(match scope.values.get(key) {
                        Some(binding) if binding.ty.linear() => SourceError::new(
                            "ownership",
                            target.span,
                            "assignment would replace a live quantum owner; Qleisli does not assign to quantum-containing places or exchange live bindings. Consume the owner explicitly and introduce the result with 'let'. For two Bit owners, std::gate::swap applies physical SWAP; std::structure::permute_axes explicitly reorders a pair's axes. Neither exchanges bindings",
                        ),
                        Some(_) => SourceError::new(
                            "unsupported",
                            target.span,
                            "ordinary place assignment is unsupported in this profile; use a new let binding",
                        ),
                        None if matches!(
                            self.index().table.binder(key.id).kind,
                            BindingKind::StaticNatural
                                | BindingKind::StaticBasis
                                | BindingKind::StaticOperation
                                | BindingKind::FoldIndex
                        ) =>
                        {
                            SourceError::new(
                                "unsupported",
                                target.span,
                                "static place assignment is unsupported; use a distinct static binding",
                            )
                        }
                        None => SourceError::new(
                            "ownership",
                            target.span,
                            "assignment cannot refill a consumed quantum binding; introduce the result with 'let'",
                        ),
                    });
                }
                StmtKind::Expr(expr) => {
                    let ty = self.expr(expr, scope, None)?;
                    let tail = expected.filter(|_| {
                        can_return_statement(
                            block.implicit_result,
                            fold,
                            ordinal,
                            block.statements.len(),
                        )
                    });
                    self.statement_result(&ty, expr.span, statement.span, scope, tail)?;
                }
            }
        }
        let result = self.expr(&block.result, scope, expected)?;
        for key in local_naturals {
            scope.naturals.remove(&key);
        }
        for (key, binding) in &scope.values {
            if !outer.contains(&binding.identity) && binding.ty.linear() {
                return Err(disposal_error(
                    self.index().table.binder(key.id).span,
                    format!(
                        "local quantum ownership `{}` escapes neither through the result nor an explicit discard",
                        key.name
                    ),
                    QuantumOwnershipBoundary::ImplicitDisposal,
                ));
            }
        }
        self.program.budget.charge(block.span, initial.len())?;
        scope.values = initial
            .into_iter()
            .filter(|(_, b)| !scope.moved.contains(&b.identity))
            .collect();
        scope.classical_moves.split_off(&first_local);
        Ok(result)
    }
    #[inline]
    fn expr(&mut self, expr: &Expr, scope: &mut Scope, expected: Option<&Ty>) -> Result<Ty> {
        self.expr_with_diagnostic_boundary(expr, scope, expected, None)
    }

    fn expr_with_diagnostic_boundary(
        &mut self,
        expr: &Expr,
        scope: &mut Scope,
        expected: Option<&Ty>,
        boundary: Option<ControlFlowBoundary>,
    ) -> Result<Ty> {
        let mut place = None;
        let ty = self.projectable_expr(expr, scope, expected, boundary, &mut place)?;
        self.by_value(
            scope,
            place,
            ty,
            matches!(expr.kind, ExprKind::Field { .. }),
        )
    }

    fn projectable_expr(
        &mut self,
        expr: &Expr,
        scope: &mut Scope,
        expected: Option<&Ty>,
        boundary: Option<ControlFlowBoundary>,
        place: &mut Option<ClassicalPlace>,
    ) -> Result<Ty> {
        if self.depth >= 64 {
            return Err(SourceError::new(
                "limit",
                expr.span,
                "source expression exceeds depth 64",
            ));
        }
        self.depth += 1;
        let node = self.index().node_id_expr(expr);
        let previous_node = self.current_node.replace(node);
        let result = self.expr_inner(expr, scope, expected, boundary, place);
        let result = result.and_then(|ty| {
            self.retain_expression_statics(expr, scope)?;
            Ok(ty)
        });
        self.current_node = previous_node;
        self.depth -= 1;
        result
    }
    fn expr_inner(
        &mut self,
        expr: &Expr,
        scope: &mut Scope,
        expected: Option<&Ty>,
        boundary: Option<ControlFlowBoundary>,
        place: &mut Option<ClassicalPlace>,
    ) -> Result<Ty> {
        let span = expr.span;
        self.tick(span)?;
        let result = match &expr.kind {
            ExprKind::Match(selection) => {
                let scrutinee = self.expr(&selection.scrutinee, scope, None)?;
                self.match_arms(
                    &scrutinee,
                    &selection.arms,
                    scope,
                    expected,
                    span,
                    |checker, body, scope, expected| checker.block(body, scope, expected),
                )?
            }
            ExprKind::Variant(value) => self.variant_value(value)?,
            ExprKind::Record(record) => {
                self.record_value(record, scope, |checker, value, scope, expected| {
                    checker.expr(value, scope, Some(expected))
                })?
            }
            ExprKind::Field { receiver, field } => {
                let ty = self.projectable_expr(receiver, scope, None, None, place)?;
                self.field_value(&ty, field)?
            }
            ExprKind::UnsupportedClosure(closure) => {
                return Err(self.closure_error(closure, scope, span)?);
            }
            ExprKind::Unit => Ty::unit(),
            ExprKind::Bit(bit) => self.boolean(Boolean::Constant(*bit), &[], scope, span)?,
            ExprKind::Not(a) => self.boolean(Boolean::Not, &[a.as_ref()], scope, span)?,
            ExprKind::And(a, b) => {
                self.boolean(Boolean::And, &[a.as_ref(), b.as_ref()], scope, span)?
            }
            ExprKind::Xor(a, b) => {
                self.boolean(Boolean::Xor, &[a.as_ref(), b.as_ref()], scope, span)?
            }
            ExprKind::Name(name) => {
                let key = self.local(name).ok_or_else(|| {
                    SourceError::new("name", span, format!("unknown value `{}`", name.text))
                })?;
                if matches!(
                    self.index().table.binder(key.id).kind,
                    BindingKind::StaticNatural
                        | BindingKind::StaticBasis
                        | BindingKind::StaticOperation
                        | BindingKind::FoldIndex
                ) {
                    return Err(SourceError::new(
                        "type",
                        name.span,
                        format!("static name `{}` is not a runtime value", name.text),
                    ));
                }
                let binding = scope.values.get(key).ok_or_else(|| {
                    SourceError::new(
                        "ownership",
                        span,
                        format!(
                            "quantum ownership `{}` has already been consumed",
                            name.text
                        ),
                    )
                })?;
                let ty = self.program.budget.copy_ty(span, &binding.ty)?;
                let identity = binding.identity;
                if ty.linear() {
                    scope.values.remove(key);
                    scope.moved.insert(identity);
                } else {
                    *place = Some(self.classical_place(scope, binding, name)?);
                }
                ty
            }
            ExprKind::Tuple(fields) => {
                if fields.len() > 64 {
                    return Err(SourceError::new(
                        "limit",
                        span,
                        "source tuple exceeds 64 fields",
                    ));
                }
                self.program.budget.charge(span, fields.len() + 1)?;
                let ts = expected
                    .and_then(Ty::tuple_fields)
                    .filter(|ts| ts.len() == fields.len());
                let mut result = Vec::new();
                let mut cells = 1usize;
                for (i, field) in fields.iter().enumerate() {
                    let ty = self.expr(field, scope, ts.map(|ts| &ts[i]))?;
                    cells = cells
                        .checked_add(self.program.budget.ty(field.span, &ty)?)
                        .ok_or_else(|| {
                            SourceError::new("limit", span, "tuple cell count overflow")
                        })?;
                    if cells > 4096 {
                        return Err(SourceError::new(
                            "limit",
                            span,
                            "inferred tuple exceeds 4096 cells",
                        ));
                    }
                    result.push(ty);
                }
                Ty::tuple(result)
            }
            ExprKind::Call {
                callee,
                static_args,
                args,
            } => self.call(
                callee,
                static_args,
                RuntimeArguments::Values(args),
                scope,
                span,
            )?,
            ExprKind::AccessCall {
                callee,
                static_args,
                args,
            } => self.exclusive_call(callee, static_args, args, scope, span)?,
            ExprKind::ApplyStatic { operation, input } => {
                let repetition = named_literal_repetition(operation);
                if let Some((_, count, count_span)) = repetition {
                    if !(0..=4096).contains(&count) {
                        return Err(SourceError::new(
                            "limit",
                            count_span,
                            "static repetition exceeds the 4096-count limit",
                        ));
                    }
                }
                let target = self.expr(input, scope, None)?;
                let sealed_target = repetition.filter(|(function, _, _)| {
                    matches!(
                        self.index()
                            .table
                            .usage(self.index().usage(function))
                            .target,
                        ResolvedUse::Global(Target::Primitive(_))
                    )
                });
                if let Some((function, _, _)) = sealed_target {
                    let basis = target.quantum_basis().ok_or_else(|| {
                        SourceError::new("type", input.span, "repetition requires one Q<A> owner")
                    })?;
                    let op = self.target_operation(function, basis, input.span, scope)?;
                    access(&op, Access::Apply, span)?;
                } else {
                    self.transformed_operation(
                        operation,
                        &target,
                        scope,
                        Access::Apply,
                        input.span,
                        span,
                    )?;
                }
                self.obligation(span, ObligationKind::TransformedMeaning, scope)?;
                target
            }
            ExprKind::Adjoint { operation, input } => {
                let target = self.expr(input, scope, None)?;
                let result = self.transformed_operation(
                    operation,
                    &target,
                    scope,
                    Access::Adjoint,
                    input.span,
                    span,
                )?;
                self.obligation(span, ObligationKind::TransformedMeaning, scope)?;
                result
            }
            ExprKind::Controlled { operation, args } => {
                if args.len() != 2 {
                    return Err(SourceError::new(
                        "arity",
                        span,
                        if args.len() > 2 && matches!(operation.kind, StaticOpKind::Controlled(_)) {
                            "controlled application takes control and target. Group the second control with the target, as in `controlled(controlled(z))(a, join(b, c))`."
                        } else {
                            "controlled application takes control and target"
                        },
                    ));
                }
                let control = Ty::quantum(Ty::bit());
                self.expr(&args[0], scope, Some(&control))?;
                let target = self.expr(&args[1], scope, None)?;
                self.transformed_operation(
                    operation,
                    &target,
                    scope,
                    Access::Controlled,
                    args[1].span,
                    span,
                )?;
                self.obligation(span, ObligationKind::TransformedMeaning, scope)?;
                Ty::pair(control, target)
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr_with_diagnostic_boundary(
                    condition,
                    scope,
                    Some(&Ty::bit()),
                    Some(ControlFlowBoundary::IfCondition),
                )?;
                let result =
                    self.branches(None, then_branch, else_branch, scope, expected, span)?;
                // Remember the checked result, including an if nested inside an
                // observing function. Static branches and classical ifs never
                // supply this diagnostic. Keep symbolic widths unguessed.
                if let Some(Kind::Bits(width)) = result.quantum_basis().map(|ty| &ty.kind) {
                    if width.terms.is_empty() {
                        if let Ok(bits) = u32::try_from(width.constant) {
                            self.program
                                .quantum_word_ifs
                                .push((self.definition, span, bits));
                        }
                    }
                }
                result
            }
            ExprKind::StaticIf {
                predicate,
                then_branch,
                else_branch,
            } => self.branches(
                Some(predicate),
                then_branch,
                else_branch,
                scope,
                expected,
                span,
            )?,
            ExprKind::StaticFold {
                quantum,
                index,
                start,
                end,
                carry,
                initial,
                body,
            } => self.fold(
                *quantum, index, start, end, carry, initial, body, scope, expected, span,
            )?,
            ExprKind::QuantumMatch(selection) => self.qmatch(selection, scope, span)?,
            ExprKind::QuantumIf {
                control,
                target,
                zero,
                one,
            } => self.qif(control, target, zero, one, scope, span)?,
            ExprKind::RepeatStatic {
                count: _,
                function,
                input,
            } => {
                let target = self.expr(input, scope, None)?;
                let basis = target.quantum_basis().ok_or_else(|| {
                    SourceError::new("type", input.span, "repetition requires one Q<A> owner")
                })?;
                let op = self.target_operation(function, basis, input.span, scope)?;
                access(&op, Access::Apply, span)?;
                self.obligation(span, ObligationKind::TransformedMeaning, scope)?;
                target
            }
            ExprKind::ApplyContract {
                implementation,
                specification,
                input,
            } => self.apply_contract(implementation, specification, input, scope, span)?,
            ExprKind::Workspace(workspace) => self.workspace(workspace, scope, span)?,
            ExprKind::CoherentLift {
                binder,
                input,
                basis,
            } => self.coherent(binder, input, basis, scope, span)?,
            ExprKind::WithComputed {
                source,
                function,
                static_args,
                binder,
                body,
            } => self.computed(
                source,
                function,
                static_args,
                None,
                None,
                binder,
                body,
                scope,
                span,
            )?,
            ExprKind::CertifiedComputed {
                source,
                function,
                static_args,
                logical,
                data_binder,
                ancilla_binder,
                body,
            } => self.computed(
                source,
                function,
                static_args,
                Some(logical),
                Some(data_binder),
                ancilla_binder,
                body,
                scope,
                span,
            )?,
        };
        self.program.budget.ty(span, &result)?;
        if result.linear() {
            self.effects.mark_quantum();
        }
        let Some(expected) = expected else {
            return Ok(result);
        };
        if normalize::equivalent(
            &result,
            expected,
            &scope.context,
            span,
            &self.program.budget,
        )? {
            return Ok(result);
        }
        // Only the failed comparison of this expression's result can
        // identify a selector boundary. Inner failures already returned.
        let mut error = normalize::type_shape_mismatch(&result, expected, span);
        match boundary {
            Some(ControlFlowBoundary::IfCondition) if result.is_quantum_owner() => {
                error
                    .message
                    .push_str(". Ordinary `if` branches on an ordinary `Bit`.");
                if result
                    .quantum_basis()
                    .is_some_and(|basis| matches!(basis.kind, Kind::Bit))
                {
                    error.message.push_str(
                        " For coherent control of a separate target, consider `qif(control, target) { 0 => first, 1 => second }` with checked controlled arms. It preserves coherence between control sectors.",
                    );
                } else {
                    error.message.push_str(
                        " Coherent `qif` requires a `Q<Bit>` control and a separate target with checked controlled arms. `qmatch` supports additional selector bases.",
                    );
                }
                error = error.with_control_flow_boundary(ControlFlowBoundary::IfCondition);
            }
            Some(ControlFlowBoundary::QifControl) => {
                error.message.push_str(
                    ". Coherent `qif` requires a live `Q<Bit>` control and checked controlled arms.",
                );
                if matches!(result.kind, Kind::Bit) {
                    error
                        .message
                        .push_str(" To branch on an ordinary `Bit`, use ordinary `if`.");
                }
                error = error.with_control_flow_boundary(ControlFlowBoundary::QifControl);
            }
            _ => {}
        }
        Err(error)
    }
    fn boolean(
        &mut self,
        op: Boolean,
        args: &[&Expr],
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        self.program.budget.charge(span, op.arity() + 1)?;
        ordinary::evaluate(
            op,
            args.iter().copied(),
            &mut (&mut *self, &mut *scope),
            |(checker, scope), expr| {
                let ty = checker.expr(expr, scope, None)?;
                checker.program.budget.ty(expr.span, &ty)?;
                Ok(ty)
            },
            Clone::clone,
            |_, failure| match failure {
                OperandFailure::Arity { expected, actual } => SourceError::new(
                    "arity",
                    span,
                    format!("Boolean operation requires {expected} operands, found {actual}"),
                ),
                OperandFailure::Type(ty) => SourceError::new(
                    "type",
                    span,
                    format!(
                        "{} requires ordinary Bit operands: expected `Bit`, found `{}`",
                        op.operator(),
                        ty.display(Stage::Runtime)
                    ),
                ),
            },
        )?;
        Ok(op.result_type())
    }
    fn branches(
        &mut self,
        predicate: Option<&Predicate>,
        yes: &Block,
        no: &Block,
        scope: &mut Scope,
        expected: Option<&Ty>,
        span: Span,
    ) -> Result<Ty> {
        let mut a = scope.copy(&self.program.budget, span)?;
        let mut b = scope.copy(&self.program.budget, span)?;
        if let Some(predicate) = predicate {
            a.context =
                normalize::predicate(predicate, self.index(), scope, true, &self.program.budget)?;
            b.context =
                normalize::predicate(predicate, self.index(), scope, false, &self.program.budget)?;
        }
        let region = if let Some(predicate) = predicate {
            self.program.budget.charge(span, 4)?;
            Some((
                self.original_node(span)?,
                Arc::new(self.capture().natural(&predicate.left)?),
                predicate.comparison,
                Arc::new(self.capture().natural(&predicate.right)?),
            ))
        } else {
            None
        };
        if let Some((node, left, comparison, right)) = &region {
            let environment = self.plan_environment(scope, span)?;
            self.program.budget.charge(span, 2)?;
            self.record_body_static(
                *node,
                environment,
                plans::BodyStaticKind::Predicate {
                    left: Arc::clone(left),
                    comparison: *comparison,
                    right: Arc::clone(right),
                },
                span,
            )?;
        }
        if let Some((node, left, comparison, right)) = &region {
            self.program.budget.charge(span, 4)?;
            self.plan_regions.push(plans::StaticRegion::Predicate {
                node: *node,
                left: Arc::clone(left),
                comparison: *comparison,
                right: Arc::clone(right),
                truth: true,
            });
        }
        let a_result = self.block(yes, &mut a, expected);
        if region.is_some() {
            self.plan_regions.pop();
        }
        let a_ty = a_result?;
        if let Some((node, left, comparison, right)) = &region {
            self.program.budget.charge(span, 4)?;
            self.plan_regions.push(plans::StaticRegion::Predicate {
                node: *node,
                left: Arc::clone(left),
                comparison: *comparison,
                right: Arc::clone(right),
                truth: false,
            });
        }
        let b_result = self.block(no, &mut b, expected);
        if region.is_some() {
            self.plan_regions.pop();
        }
        let b_ty = b_result?;
        if !self.same_frame(&a.values, &b.values, span)? {
            return Err(SourceError::new(
                "ownership",
                span,
                "branches must consume the same owners and preserve outer binding types",
            ));
        }
        self.join_classical_moves(&mut a, b, span)?;
        self.program.budget.charge(span, a.moved.len())?;
        scope.values = a.values;
        scope.moved.extend(a.moved);
        scope.classical_moves = a.classical_moves;
        if let Some(t) = expected {
            self.program.budget.copy_ty(span, t)
        } else {
            normalize::expect(&b_ty, &a_ty, &scope.context, span, &self.program.budget)?;
            Ok(a_ty)
        }
    }
    fn same_frame(
        &self,
        a: &BTreeMap<BinderKey, Binding>,
        b: &BTreeMap<BinderKey, Binding>,
        span: Span,
    ) -> Result<bool> {
        self.tick(span)?;
        if a.len() != b.len() {
            return Ok(false);
        }
        for ((a_key, a_value), (b_key, b_value)) in a.iter().zip(b) {
            self.program
                .budget
                .charge(span, a_key.name.len() + b_key.name.len() + 1)?;
            if a_key != b_key || a_value.identity != b_value.identity {
                return Ok(false);
            }
            let same = a_value.ty.equivalent_by_budgeted(
                &b_value.ty,
                &mut |a, b| {
                    self.program
                        .budget
                        .charge(span, a.terms.len() + b.terms.len() + 1)?;
                    for key in a.terms.keys().chain(b.terms.keys()) {
                        self.program.budget.charge(span, key.name.len())?;
                    }
                    Ok::<_, SourceError>(a == b)
                },
                &mut |cells| self.program.budget.charge(span, cells),
            )?;
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
    #[allow(clippy::too_many_arguments)]
    fn fold(
        &mut self,
        quantum: bool,
        index: &Ident,
        start: &Natural,
        end: &Natural,
        carry: &Pattern,
        initial: &Expr,
        body: &Block,
        scope: &mut Scope,
        expected: Option<&Ty>,
        span: Span,
    ) -> Result<Ty> {
        let info = self.index().table.binder(self.index().binder(index));
        if info.shadowed.is_some() {
            return Err(SourceError::new(
                "name",
                index.span,
                "static fold index shadows an existing name",
            ));
        }
        let key = self.program.budget.key(index.span, &info.key)?;
        let source_start = start;
        let source_end = end;
        let start = normalize::natural(start, self.index(), scope, None, &self.program.budget)?;
        let end = normalize::natural(end, self.index(), scope, None, &self.program.budget)?;
        if !scope.context.proves_le_budgeted(
            &start,
            &end,
            span,
            "static fold requires start <= end",
            &mut |span, cells| self.program.budget.preparation_charge(span, cells),
        )? {
            return Err(SourceError::new(
                "size",
                span,
                "static fold requires start <= end",
            ));
        }
        let carry_ty = self.expr(initial, scope, expected)?;
        if quantum != carry_ty.linear() {
            let (boundary, message) = if quantum {
                (
                    ControlFlowBoundary::QforCarry,
                    "qfor carry must contain a quantum owner, so use for static for ordinary values. The form is `for static i in 0..count carry value = input { yield value; }`.",
                )
            } else {
                (
                    ControlFlowBoundary::ForCarry,
                    "for static cannot thread quantum owners, so use qfor static with explicit carry and yield. The form is `qfor static i in 0..count carry owner = input { yield owner; }`.",
                )
            };
            return Err(
                SourceError::new("type", span, message).with_control_flow_boundary(boundary)
            );
        }
        let mut inner = scope.copy(&self.program.budget, span)?;
        inner.values.retain(|_, binding| !binding.ty.linear());
        let i = Linear::variable_budgeted(&key, span, &mut |span, cells| {
            self.program.budget.preparation_charge(span, cells)
        })?;
        let mut charge = |span, cells| self.program.budget.preparation_charge(span, cells);
        let one = Linear::constant_budgeted(1, span, &mut charge)?;
        let bounds = [
            start.sub_budgeted(&i, span, &mut charge)?,
            i.add_budgeted(&one, span, &mut charge)?
                .sub_budgeted(&end, span, &mut charge)?,
            i.scale_budgeted(-1, span, &mut charge)?,
        ];
        inner.context = inner
            .context
            .push_budgeted(&bounds, span, &mut |span, cells| {
                self.program.budget.preparation_charge(span, cells)
            })?;
        self.program.budget.charge(span, 2)?;
        let original_start = Arc::new(self.capture().natural(source_start)?);
        let original_end = Arc::new(self.capture().natural(source_end)?);
        let environment = self.plan_environment(scope, span)?;
        self.program.budget.charge(span, 4)?;
        let carry_type = Arc::new(self.program.budget.copy_ty(span, &carry_ty)?);
        self.record_body_static(
            self.original_node(span)?,
            environment,
            plans::BodyStaticKind::Fold {
                index: self.program.budget.key(span, &key)?,
                start: Arc::clone(&original_start),
                end: Arc::clone(&original_end),
                carry_type,
            },
            span,
        )?;
        self.program.budget.charge(index.span, 1)?;
        self.program.budget.charge(span, 6 + key.name.len())?;
        inner.naturals.insert(key.clone(), i);
        self.natural_plans.insert(
            self.program.budget.key(span, &key)?,
            plans::NaturalBindingPlan::FoldIndex {
                start: Arc::clone(&original_start),
                end: Arc::clone(&original_end),
            },
        );
        let first_local = inner.next_binding.get();
        bind(
            carry,
            self.program.budget.copy_ty(span, &carry_ty)?,
            self.index(),
            &mut inner,
            &self.program.budget,
        )?;
        self.program.budget.charge(span, 4)?;
        self.plan_regions.push(plans::StaticRegion::Fold {
            node: self.original_node(span)?,
            index: self.program.budget.key(span, &key)?,
            start: original_start,
            end: original_end,
        });
        let checked_body = self.block_with_tail(body, &mut inner, Some(&carry_ty), true);
        self.plan_regions.pop();
        checked_body?;
        if inner.values.values().any(|b| b.ty.linear()) {
            return Err(SourceError::new(
                "ownership",
                span,
                "fold body leaves a carry owner unconsumed",
            ));
        }
        inner.classical_moves.split_off(&first_local);
        self.fold_classical_moves(scope, inner, &start, &end, span)?;
        Ok(carry_ty)
    }
}
fn access(op: &Operation, kind: Access, span: Span) -> Result<()> {
    access_mask(&op.access, kind, span)
}
fn access_mask(mask: &[bool; 3], kind: Access, span: Span) -> Result<()> {
    if mask[super::super::formals::access_index(kind)] {
        Ok(())
    } else {
        Err(SourceError::new(
            "access",
            span,
            format!(
                "missing {} operation access",
                super::super::formals::access_name(kind)
            ),
        ))
    }
}
