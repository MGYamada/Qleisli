//! Ordinary finite meanings and isolated quantum evidence obligations.
use super::*;

impl Checker<'_, '_> {
    pub(super) fn basis_expr(&mut self, expr: &BasisExpr, scope: &mut Scope) -> Result<Ty> {
        let mut place = None;
        let ty = self.projectable_basis_expr(expr, scope, &mut place)?;
        self.by_value(
            scope,
            place,
            ty,
            matches!(expr.kind, BasisExprKind::Field { .. }),
        )
    }
    fn projectable_basis_expr(
        &mut self,
        expr: &BasisExpr,
        scope: &mut Scope,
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
        let result = self.basis_inner(expr, scope, place);
        self.depth -= 1;
        result
    }
    fn basis_inner(
        &mut self,
        expr: &BasisExpr,
        scope: &mut Scope,
        place: &mut Option<ClassicalPlace>,
    ) -> Result<Ty> {
        self.tick(expr.span)?;
        let result = match &expr.kind {
            BasisExprKind::Match(selection) => {
                let scrutinee = self.basis_expr(&selection.scrutinee, scope)?;
                self.match_arms(
                    &scrutinee,
                    &selection.arms,
                    scope,
                    None,
                    expr.span,
                    |checker, body, scope, _| checker.basis_expr(body, scope),
                )?
            }
            BasisExprKind::Variant(value) => self.variant_value(value)?,
            BasisExprKind::Record(record) => {
                self.record_value(record, scope, |checker, value, scope, _| {
                    checker.basis_expr(value, scope)
                })?
            }
            BasisExprKind::Field { receiver, field } => {
                let ty = self.projectable_basis_expr(receiver, scope, place)?;
                self.field_value(&ty, field)?
            }
            BasisExprKind::BitIndex {
                receiver,
                index,
                index_span,
            } => {
                let ty = self.basis_expr(receiver, scope)?;
                let Kind::Bits(width) = &ty.kind else {
                    return Err(SourceError::new(
                        "type",
                        receiver.span,
                        "ordinary bit indexing requires Bits<n>",
                    ));
                };
                let span = *index_span;
                let budget = &self.program.budget;
                let mut charge = |span, cells| budget.preparation_charge(span, cells);
                let lower = Linear::constant_budgeted(i128::from(*index) + 1, span, &mut charge)?;
                let message = "ordinary bit index requires k < n";
                if !scope
                    .context
                    .proves_le_budgeted(&lower, width, span, message, &mut charge)?
                {
                    return Err(SourceError::new("size", span, message));
                }
                Ty::bit()
            }
            BasisExprKind::Name(name) => {
                let key = self
                    .local(name)
                    .ok_or_else(|| SourceError::new("name", name.span, "unbound basis value"))?;
                let value = scope
                    .values
                    .get(key)
                    .ok_or_else(|| SourceError::new("name", name.span, "unbound basis value"))?;
                if value.ty.linear() {
                    return Err(SourceError::new(
                        "type",
                        name.span,
                        "basis expression requires an ordinary value",
                    ));
                }
                *place = Some(self.classical_place(scope, value, name)?);
                self.program.budget.copy_ty(name.span, &value.ty)?
            }
            BasisExprKind::Unit => Ty::unit(),
            BasisExprKind::Bit(_) => Ty::bit(),
            BasisExprKind::Tuple(fields) => {
                if fields.len() > 64 {
                    return Err(SourceError::new(
                        "limit",
                        expr.span,
                        "basis tuple exceeds 64 fields",
                    ));
                }
                self.program.budget.charge(expr.span, fields.len() + 1)?;
                let mut result = Vec::new();
                let mut cells = 1usize;
                for field in fields {
                    let value = self.basis_expr(field, scope)?;
                    cells = cells
                        .checked_add(self.program.budget.ty(field.span, &value)?)
                        .ok_or_else(|| {
                            SourceError::new("limit", expr.span, "basis tuple cell count overflow")
                        })?;
                    if cells > 4096 {
                        return Err(SourceError::new(
                            "limit",
                            expr.span,
                            "basis tuple exceeds 4096 cells",
                        ));
                    }
                    result.push(value);
                }
                Ty::tuple(result)
            }
            BasisExprKind::Call { callee, args } => {
                if self.local(callee).is_some() {
                    return Err(SourceError::new(
                        "type",
                        callee.span,
                        "a basis value is not callable",
                    ));
                }
                let (params, result) = match self.resolve(callee)? {
                    Target::Declaration(id) if self.program.decl(id).kind == FnKind::Classical => {
                        let (params, result, _) =
                            self.specialize(id, &[], scope, callee.span, false)?;
                        (params, result)
                    }
                    Target::Primitive(id) => {
                        self.program
                            .budget
                            .charge(callee.span, id.spelling().len() + 1)?;
                        let primitive = id;
                        if primitive == primitive::Primitive::PrependBit {
                            return Err(SourceError::new(
                                "type",
                                callee.span,
                                crate::frontend::diagnostic::PREPEND_BIT_IN_LABEL,
                            ));
                        }
                        // This existing total ordinary constructor introduces no
                        // quantum owner. Other sealed calls retain their normal
                        // quantum/static obligations outside the basis grammar.
                        if primitive != primitive::Primitive::EmptyBits {
                            return Err(SourceError::new(
                                "type",
                                callee.span,
                                "basis expression requires a classical function",
                            ));
                        }
                        primitive.fixed(&[], &scope.context, callee.span, &self.program.budget)?
                    }
                    _ => {
                        return Err(SourceError::new(
                            "type",
                            callee.span,
                            "basis expression requires a classical function",
                        ));
                    }
                };
                if params.len() != args.len() {
                    return Err(SourceError::new(
                        "arity",
                        callee.span,
                        "classical function argument arity mismatch",
                    ));
                }
                for (arg, expected) in args.iter().zip(&params) {
                    let actual = self.basis_expr(arg, scope)?;
                    normalize::expect(
                        &actual,
                        expected,
                        &scope.context,
                        arg.span,
                        &self.program.budget,
                    )?;
                }
                result
            }
            BasisExprKind::Not(a) => {
                let actual = self.basis_expr(a, scope)?;
                normalize::expect(
                    &actual,
                    &Ty::bit(),
                    &scope.context,
                    a.span,
                    &self.program.budget,
                )?;
                Ty::bit()
            }
            BasisExprKind::And(a, b) | BasisExprKind::Xor(a, b) => {
                let a_ty = self.basis_expr(a, scope)?;
                normalize::expect(
                    &a_ty,
                    &Ty::bit(),
                    &scope.context,
                    a.span,
                    &self.program.budget,
                )?;
                let b_ty = self.basis_expr(b, scope)?;
                normalize::expect(
                    &b_ty,
                    &Ty::bit(),
                    &scope.context,
                    b.span,
                    &self.program.budget,
                )?;
                Ty::bit()
            }
        };
        self.program.budget.ty(expr.span, &result)?;
        Ok(result)
    }
    pub(super) fn meaning_reference(
        &mut self,
        function: &Ident,
        domain: &Ty,
        codomain: &Ty,
        scope: &Scope,
    ) -> Result<()> {
        let Target::Declaration(id) = self.resolve(function)? else {
            return Err(SourceError::new(
                "type",
                function.span,
                "reference requires a closed ordinary pure function with the declared ports",
            ));
        };
        if matches!(
            self.program.decl(id).kind,
            FnKind::Static | FnKind::Classical | FnKind::Meaning
        ) {
            return Err(SourceError::new(
                "type",
                function.span,
                "reference requires a closed ordinary pure function with the declared ports",
            ));
        }
        let interface = &self.program.interfaces[&id];
        if !interface.statics.is_empty() || interface.params.len() != 1 {
            return Err(SourceError::new(
                "type",
                function.span,
                "reference requires a closed ordinary pure function with one Q<A> input",
            ));
        }
        let expected = Ty::quantum(self.program.budget.copy_ty(function.span, domain)?);
        self.program.budget.ty(function.span, &expected)?;
        normalize::expect(
            &interface.params[0],
            &expected,
            &scope.context,
            function.span,
            &self.program.budget,
        )?;
        normalize::expect(
            &interface.result,
            &Ty::quantum(self.program.budget.copy_ty(function.span, codomain)?),
            &scope.context,
            function.span,
            &self.program.budget,
        )?;
        // Formation owns no live quantum state and grants no operation access.
        // The dependency edge still participates in all-declaration cycle checks.
        self.effects.require_effect(
            id,
            if domain == codomain {
                Effect::Unitary
            } else {
                Effect::Isometry
            },
            function.span,
        );
        self.edge(id, function.span)
    }
    pub(super) fn meaning_binary(
        &mut self,
        first: &Ident,
        second: &Ident,
        tensor: bool,
        domain: &Ty,
        codomain: &Ty,
        scope: &Scope,
    ) -> Result<()> {
        let left =
            super::super::declarations::meaning_identity(self.program, self.definition, first)?;
        let right =
            super::super::declarations::meaning_identity(self.program, self.definition, second)?;
        self.program.budget.charge(first.span, 2)?;
        self.edges.push((left, first.span));
        self.edges.push((right, second.span));
        let a = &self.program.interfaces[&left];
        let b = &self.program.interfaces[&right];
        if tensor {
            for (left, right, target) in [
                (a.meaning_input(), b.meaning_input(), domain),
                (&a.result, &b.result, codomain),
            ] {
                let product = Ty::pair(
                    self.program.budget.copy_ty(first.span, left)?,
                    self.program.budget.copy_ty(second.span, right)?,
                );
                self.program.budget.ty(first.span, &product)?;
                normalize::expect(
                    &product,
                    target,
                    &scope.context,
                    first.span,
                    &self.program.budget,
                )?;
            }
            Ok(())
        } else {
            normalize::expect(
                a.meaning_input(),
                domain,
                &scope.context,
                first.span,
                &self.program.budget,
            )?;
            normalize::expect(
                &a.result,
                b.meaning_input(),
                &scope.context,
                second.span,
                &self.program.budget,
            )?;
            normalize::expect(
                &b.result,
                codomain,
                &scope.context,
                second.span,
                &self.program.budget,
            )
        }
    }
    pub(super) fn meaning(
        &mut self,
        permutation: bool,
        function: &Ident,
        basis: &Ty,
        scope: &Scope,
    ) -> Result<()> {
        let Target::Declaration(id) = self.resolve(function)? else {
            return Err(SourceError::new(
                "type",
                function.span,
                "meaning requires a classical function",
            ));
        };
        if self.program.decl(id).kind != FnKind::Classical {
            return Err(SourceError::new(
                "type",
                function.span,
                "meaning requires a classical function",
            ));
        }
        let (params, result, _) = self.specialize(id, &[], scope, function.span, false)?;
        if params.len() != 1 {
            return Err(SourceError::new(
                "type",
                function.span,
                "meaning requires exactly one basis argument",
            ));
        }
        normalize::expect(
            &params[0],
            basis,
            &scope.context,
            function.span,
            &self.program.budget,
        )?;
        let output = if permutation {
            self.program.budget.copy_ty(function.span, basis)?
        } else {
            Ty::pair(Ty::bit(), Ty::pair(Ty::bit(), Ty::bit()))
        };
        normalize::expect(
            &result,
            &output,
            &scope.context,
            function.span,
            &self.program.budget,
        )
    }
    /// Direct transform/qif targets retain the existing sealed unary rule.
    /// Static Op arguments still require ordinary providers or actual formals.
    pub(super) fn target_operation(
        &mut self,
        name: &Ident,
        basis: &Ty,
        operand_span: Span,
        scope: &Scope,
    ) -> Result<Operation> {
        let check = |checker: &Self, expected: &Ty, expected_first| {
            let (left, right) = if expected_first {
                (expected, basis)
            } else {
                (basis, expected)
            };
            normalize::expect_static_operand(
                normalize::equivalent(
                    left,
                    right,
                    &scope.context,
                    name.span,
                    &checker.program.budget,
                ),
                basis,
                expected,
                operand_span,
                true,
            )
        };
        if self
            .local(name)
            .and_then(|key| scope.operations.get(key))
            .is_some()
        {
            let op = self.named_operation(name, &[], scope, false)?;
            check(self, &op.basis, true)?;
            return Ok(op);
        }
        if self.local(name).is_some() {
            return Err(SourceError::new(
                "type",
                name.span,
                "static operation requires a function name, not a local value",
            ));
        }
        if let Target::Primitive(id) = self.resolve(name)? {
            self.program
                .budget
                .charge(name.span, id.spelling().len() + 1)?;
            let primitive = id;
            use primitive::Primitive::*;
            if !matches!(primitive, H | GlobalPhaseEighth) {
                return Err(SourceError::new(
                    "effect",
                    name.span,
                    "static operation requires a unary unitary language primitive",
                ));
            }
            if primitive != GlobalPhaseEighth {
                check(self, &Ty::bit(), false)?;
            }
            return Ok(Operation {
                basis: self.program.budget.copy_ty(name.span, basis)?,
                codomain: None,
                effect: Effect::Unitary,
                meaning: None,
                access: [true; 3],
            });
        }
        let op = self.named_operation(name, &[], scope, false)?;
        check(self, &op.basis, true)?;
        Ok(op)
    }
    pub(super) fn qif(
        &mut self,
        control: &Expr,
        target: &Expr,
        zero: &CoherentArm,
        one: &CoherentArm,
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        let control_ty = Ty::quantum(Ty::bit());
        self.expr_with_diagnostic_boundary(
            control,
            scope,
            Some(&control_ty),
            Some(ControlFlowBoundary::QifControl),
        )?;
        let target_ty = self.expr(target, scope, None)?;
        let basis = target_ty.quantum_basis().ok_or_else(|| {
            SourceError::new("type", target.span, "qif target requires one Q<A> owner")
        })?;
        for arm in [zero, one] {
            self.coherent_arm(arm, target, basis, scope)?;
        }
        self.obligation(span, ObligationKind::TransformedMeaning, scope)?;
        Ok(Ty::pair(control_ty, target_ty))
    }
    pub(super) fn coherent(
        &mut self,
        binder: &Pattern,
        input: &Expr,
        basis: &BasisExpr,
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        let input_ty = self.expr(input, scope, None)?;
        let input_basis = input_ty.quantum_basis().ok_or_else(|| {
            SourceError::new("type", input.span, "coherent lift requires one Q<A> owner")
        })?;
        let mut inner = scope.basis_scope(&self.program.budget, span)?;
        bind(
            binder,
            self.program.budget.copy_ty(span, input_basis)?,
            self.index(),
            &mut inner,
            &self.program.budget,
        )?;
        let output = self.basis_expr(basis, &mut inner)?;
        // Width equality is a source effect fact, never injectivity evidence.
        let equal = if normalize::equivalent(
            input_basis,
            &output,
            &scope.context,
            span,
            &self.program.budget,
        )? {
            true
        } else {
            match (
                self.basis_width(input_basis, span)?,
                self.basis_width(&output, span)?,
            ) {
                (Some(a), Some(b)) => {
                    scope.context.proves_le_budgeted(
                        &a,
                        &b,
                        span,
                        "coherent lift cannot shrink its domain",
                        &mut |span, cells| self.program.budget.preparation_charge(span, cells),
                    )? && scope.context.proves_le_budgeted(
                        &b,
                        &a,
                        span,
                        "while checking coherent lift width",
                        &mut |span, cells| self.program.budget.preparation_charge(span, cells),
                    )?
                }
                _ => false,
            }
        };
        if !equal {
            self.effects.add(Effect::Isometry, span);
        }
        fn typed_port(ty: &Ty) -> bool {
            match &ty.kind {
                Kind::Nominal(_) | Kind::Parameter(_) => true,
                Kind::Tuple(fields) => fields.iter().any(typed_port),
                _ => false,
            }
        }
        self.program.budget.ty(span, input_basis)?;
        self.program.budget.ty(span, &output)?;
        self.obligation(
            span,
            ObligationKind::Injectivity {
                typed_ports: typed_port(input_basis) || typed_port(&output),
            },
            scope,
        )?;
        Ok(Ty::quantum(output))
    }
    fn basis_width(&self, ty: &Ty, span: Span) -> Result<Option<Linear>> {
        self.tick(span)?;
        let mut charge = |span, cells| self.program.budget.preparation_charge(span, cells);
        Ok(match &ty.kind {
            Kind::Unit => Some(Linear::constant_budgeted(0, span, &mut charge)?),
            Kind::Bit => Some(Linear::constant_budgeted(1, span, &mut charge)?),
            Kind::Bits(n) => Some(n.copy_budgeted(span, &mut charge)?),
            Kind::Tuple(fields) => {
                let mut total = Linear::constant_budgeted(0, span, &mut charge)?;
                for field in fields {
                    let Some(n) = self.basis_width(field, span)? else {
                        return Ok(None);
                    };
                    total = total.add_budgeted(&n, span, &mut charge)?;
                }
                Some(total)
            }
            Kind::Parameter(_) | Kind::Nominal(_) => None,
            Kind::Q(_) => {
                return Err(SourceError::new(
                    "type",
                    span,
                    "basis width cannot contain quantum owners",
                ));
            }
        })
    }
    pub(super) fn apply_contract(
        &mut self,
        implementation: &Ident,
        specification: &Ident,
        input: &Expr,
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        // Preserve the actual function-contract route's input-first order.
        let ty = self.expr(input, scope, None)?;
        let basis = ty.quantum_basis().ok_or_else(|| {
            SourceError::new("type", input.span, "apply_contract requires one Q<A> owner")
        })?;
        let (implementation_id, result) = self.contract_function(implementation, basis, scope)?;
        self.effects.call(implementation_id, implementation.span);
        let specification_target = self.resolve(specification)?;
        let specification_id = match specification_target {
            Target::Declaration(meaning) if self.program.decl(meaning).kind == FnKind::Meaning => {
                normalize::expect(
                    &result,
                    &ty,
                    &scope.context,
                    implementation.span,
                    &self.program.budget,
                )?;
                self.effects
                    .require_unitary(implementation_id, implementation.span);
                self.edge(meaning, specification.span)?;
                normalize::expect(
                    basis,
                    self.program.interfaces[&meaning].meaning_input(),
                    &scope.context,
                    specification.span,
                    &self.program.budget,
                )?;
                normalize::expect(
                    basis,
                    &self.program.interfaces[&meaning].result,
                    &scope.context,
                    specification.span,
                    &self.program.budget,
                )?;
                meaning
            }
            _ => {
                let (id, specified) = self.contract_function(specification, basis, scope)?;
                normalize::expect(
                    &specified,
                    &result,
                    &scope.context,
                    specification.span,
                    &self.program.budget,
                )?;
                id
            }
        };
        self.program.budget.charge(span, 2)?;
        let subject = plans::EvidenceSubject::FunctionPair {
            implementation: self.capture().reference(implementation)?,
            specification: self.capture().reference(specification)?,
        };
        self.obligation_subject(
            span,
            ObligationKind::FunctionEquality {
                implementation: implementation_id,
                specification: specification_id,
            },
            scope,
            subject,
        )?;
        Ok(result)
    }
    fn contract_function(
        &mut self,
        name: &Ident,
        basis: &Ty,
        scope: &Scope,
    ) -> Result<(DefId, Ty)> {
        if self.local(name).is_some() {
            return Err(SourceError::new(
                "type",
                name.span,
                "apply_contract requires function names, not local values",
            ));
        }
        let Target::Declaration(id) = self.resolve(name)? else {
            return Err(SourceError::new(
                "type",
                name.span,
                "apply_contract requires ordinary functions with inferred Unitary body effects",
            ));
        };
        if matches!(
            self.program.decl(id).kind,
            FnKind::Classical | FnKind::Meaning
        ) {
            return Err(SourceError::new(
                "type",
                name.span,
                "apply_contract requires ordinary functions with inferred Unitary body effects",
            ));
        }
        if !self.program.interfaces[&id].statics.is_empty() {
            return Err(SourceError::new(
                "arity",
                name.span,
                "contract functions must be closed",
            ));
        }
        self.edge(id, name.span)?;
        let (parameters, result, _) = self.specialize(id, &[], scope, name.span, false)?;
        let [parameter] = parameters.as_slice() else {
            return Err(SourceError::new(
                "type",
                name.span,
                "contract functions require one Q<A> argument",
            ));
        };
        let input = parameter.quantum_basis().ok_or_else(|| {
            SourceError::new(
                "type",
                name.span,
                "contract functions require one Q<A> argument",
            )
        })?;
        normalize::expect(
            input,
            basis,
            &scope.context,
            name.span,
            &self.program.budget,
        )?;
        Ok((id, result))
    }
    pub(super) fn workspace(
        &mut self,
        workspace: &WorkspaceScope,
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        let data = self.expr(&workspace.data, scope, None)?;
        let basis = data.quantum_basis().ok_or_else(|| {
            SourceError::new(
                "type",
                workspace.data.span,
                "workspace data requires one Q<A> owner",
            )
        })?;
        let scratch = Ty::quantum(Ty::bit());
        if let Some(dirty) = &workspace.dirty {
            self.expr(dirty, scope, Some(&scratch))?;
        }
        let logical =
            self.target_operation(&workspace.logical, basis, workspace.logical.span, scope)?;
        access(&logical, Access::Apply, workspace.logical.span)?;
        normalize::expect(
            logical.output(),
            basis,
            &scope.context,
            workspace.logical.span,
            &self.program.budget,
        )?;
        if logical.effect != Effect::Unitary {
            return Err(SourceError::new(
                "effect",
                workspace.logical.span,
                "workspace logical operation must be unitary",
            ));
        }
        let mut inner = scope.copy(&self.program.budget, span)?;
        inner.values.clear();
        for (binder, ty) in [
            (
                &workspace.data_binder,
                self.program.budget.copy_ty(span, &data)?,
            ),
            (
                &workspace.scratch_binder,
                self.program.budget.copy_ty(span, &scratch)?,
            ),
        ] {
            bind_name(
                binder,
                ty,
                self.index(),
                &mut inner,
                &self.program.budget,
                binder.span,
            )?;
        }
        let expected = Ty::pair(self.program.budget.copy_ty(span, &data)?, scratch);
        let body = &workspace.body;
        let surrounding = std::mem::replace(&mut self.effects, BodyEffects::new(body.span));
        let checked = self.block(body, &mut inner, Some(&expected));
        let region = std::mem::replace(&mut self.effects, surrounding);
        checked?;
        if let Some(key) = self.live_owner(&inner, body.span)? {
            let (boundary, contract) = if workspace.dirty.is_some() {
                (
                    QuantumOwnershipBoundary::DirtyWorkspaceReturn,
                    "Return the data and scratch owners in that order and restore the scratch's original state and correlations",
                )
            } else {
                (
                    QuantumOwnershipBoundary::CleanWorkspaceReturn,
                    "Return the data and scratch owners in that order and restore the scratch to its required fixed zero state, separate from the rest of the system",
                )
            };
            return Err(disposal_error(
                self.index().table.binder(key.id).span,
                format!(
                    "workspace owner `{}` must be returned. {contract}",
                    key.name
                ),
                boundary,
            ));
        }
        self.program
            .budget
            .charge(body.span, region.storage_cells() + 1)?;
        self.effects.merge(&region);
        let description = if workspace.dirty.is_some() {
            "dirty workspace body must be unitary"
        } else {
            "clean workspace body must be unitary"
        };
        self.program
            .unitary_regions
            .push((self.definition, body.span, region, description));
        self.obligation(span, ObligationKind::WorkspaceRestoration, scope)?;
        Ok(if workspace.dirty.is_some() {
            expected
        } else {
            data
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn computed(
        &mut self,
        source: &Expr,
        function: &Ident,
        static_args: &[StaticOp],
        logical: Option<&Ident>,
        data: Option<&Ident>,
        ancilla: &Ident,
        body: &Block,
        scope: &mut Scope,
        span: Span,
    ) -> Result<Ty> {
        let source_ty = self.expr(source, scope, None)?;
        let basis = source_ty.quantum_basis().ok_or_else(|| {
            SourceError::new(
                "type",
                source.span,
                "with_computed source requires one Q<A> owner",
            )
        })?;
        if self.local(function).is_some() {
            return Err(SourceError::new(
                "type",
                function.span,
                "with_computed requires a classical function name",
            ));
        }
        let Target::Declaration(predicate) = self.resolve(function)? else {
            return Err(SourceError::new(
                "type",
                function.span,
                "predicate must be a classical function",
            ));
        };
        if self.program.decl(predicate).kind != FnKind::Classical {
            return Err(SourceError::new(
                "type",
                function.span,
                "predicate must be a classical function",
            ));
        }
        let (params, result, available) =
            self.specialize(predicate, static_args, scope, function.span, false)?;
        if !static_args.is_empty() {
            self.record_static_call(function, static_args, scope, &params, &result, available)?;
        }
        if params.len() != 1 {
            return Err(SourceError::new(
                "arity",
                function.span,
                format!(
                    "with_computed predicate requires exactly one explicit basis parameter; found {} parameters",
                    params.len()
                ),
            ));
        }
        let predicate_mismatch = |mut error: SourceError| {
            if error.code == "type" {
                error.message = format!(
                    "with_computed predicate type mismatch: expected `{} -> Bit`, found `{} -> {}`",
                    basis.display(Stage::Basis),
                    params[0].display(Stage::Basis),
                    result.display(Stage::Basis)
                );
            }
            error
        };
        normalize::expect(
            &params[0],
            basis,
            &scope.context,
            function.span,
            &self.program.budget,
        )
        .map_err(predicate_mismatch)?;
        normalize::expect(
            &result,
            &Ty::bit(),
            &scope.context,
            function.span,
            &self.program.budget,
        )
        .map_err(predicate_mismatch)?;
        let mut inner = scope.copy(&self.program.budget, span)?;
        let ancilla_ty = Ty::quantum(Ty::bit());
        let expected = if let (Some(logical), Some(data)) = (logical, data) {
            if data.text == ancilla.text {
                return Err(SourceError::new(
                    "ownership",
                    ancilla.span,
                    "certified data and auxiliary binders must be distinct",
                ));
            }
            let operation = self.target_operation(logical, basis, logical.span, scope)?;
            access(&operation, Access::Apply, logical.span)?;
            let identity = match self.index().table.usage(self.index().usage(logical)).target {
                ResolvedUse::Global(target) => OperationIdentity::Global(target),
                ResolvedUse::Local(id) => OperationIdentity::Formal(
                    self.program
                        .budget
                        .key(logical.span, self.index().table.key(id))?,
                ),
                ResolvedUse::Unresolved => {
                    return Err(SourceError::new(
                        "name",
                        logical.span,
                        "unresolved logical operation",
                    ));
                }
            };
            self.program.budget.charge(span, 3)?;
            let subject = plans::EvidenceSubject::Operation {
                operation: Arc::new(self.capture().named(logical, &[])?),
                required: Some(plans::operation_contract(
                    &operation,
                    span,
                    &self.program.budget,
                )?),
                actual: Some(Box::new(plans::operation_contract(
                    &operation,
                    span,
                    &self.program.budget,
                )?)),
            };
            self.obligation_subject(
                span,
                ObligationKind::CertifiedClean { logical: identity },
                scope,
                subject,
            )?;
            inner.values.clear();
            bind_name(
                data,
                self.program.budget.copy_ty(span, &source_ty)?,
                self.index(),
                &mut inner,
                &self.program.budget,
                data.span,
            )?;
            Ty::pair(self.program.budget.copy_ty(span, &source_ty)?, ancilla_ty)
        } else {
            inner.values.retain(|_, value| !value.ty.linear());
            self.obligation(span, ObligationKind::ProtectedClean, scope)?;
            ancilla_ty
        };
        bind_name(
            ancilla,
            Ty::quantum(Ty::bit()),
            self.index(),
            &mut inner,
            &self.program.budget,
            ancilla.span,
        )?;
        let surrounding = std::mem::replace(&mut self.effects, BodyEffects::new(body.span));
        let checked = self.block(body, &mut inner, None);
        let region = std::mem::replace(&mut self.effects, surrounding);
        let found = match checked {
            Ok(found) => found,
            Err(error) => {
                return Err(self.computed_capture_error(
                    error,
                    scope,
                    logical.is_some() && data.is_some(),
                )?);
            }
        };
        if let Some(key) = self.live_owner(&inner, body.span)? {
            let contract = if data.is_some() {
                "The body must return the data and computed auxiliary owners in that order for checked cleanup"
            } else {
                "The body must return the computed auxiliary owner for checked cleanup"
            };
            return Err(disposal_error(
                self.index().table.binder(key.id).span,
                format!(
                    "quantum ownership `{}` was not returned or explicitly consumed. {contract}",
                    key.name
                ),
                QuantumOwnershipBoundary::ComputedWorkspaceReturn,
            ));
        }
        normalize::expect(
            &found,
            &expected,
            &inner.context,
            body.result.span,
            &self.program.budget,
        )?;
        self.program
            .budget
            .charge(body.span, region.storage_cells() + 1)?;
        self.effects.merge(&region);
        self.program.unitary_regions.push((
            self.definition,
            body.span,
            region,
            "with_computed body must be unitary",
        ));
        // A two-argument body can move a classical capture. The closed
        // three-argument form leaves the copied outer state unchanged.
        scope.classical_moves = inner.classical_moves;
        // Exact returned-register identity and clean release remain obligations
        // for the actual circuit/evidence consumer, not type/name evidence.
        Ok(source_ty)
    }

    /// Explain a rejected use only; successful body checking performs no extra
    /// traversal, cloning, metadata allocation or work-budget charge.
    fn computed_capture_error(
        &self,
        mut error: SourceError,
        scope: &Scope,
        all: bool,
    ) -> Result<SourceError> {
        if error.code != "ownership" {
            return Ok(error);
        }
        let Some(id) = self
            .index()
            .table
            .local_use_at_span(error.span, || self.tick(error.span))?
        else {
            return Ok(error);
        };
        let key = self.index().table.key(id);
        let Some(binding) = scope.values.get(key) else {
            return Ok(error);
        };
        // The surrounding scope is already after source evaluation. A spent
        // source/outer owner is absent; shadowed body locals have a distinct ID.
        self.program.budget.ty(error.span, &binding.ty)?;
        let quantum = binding.ty.linear();
        if all || quantum {
            let repair = if quantum {
                "include it in the source data with `join` and access it through the data binder of three-argument `with_computed`, or restructure the body"
            } else {
                "use a closed classical expression or restructure the body"
            };
            error.message = format!(
                "with_computed body cannot capture outer binding `{}`; {repair}",
                key.name
            );
        }
        Ok(error)
    }
}
