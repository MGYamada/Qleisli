//! Bounded ordinary-label evaluation of projected original checked occurrences.
//! Tables are untrusted proposals. Runtime owners and outer values never enter
//! the label environment; all calls retain their original declaration identity.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;

struct Label {
    ty: SourceType,
    value: u16,
}

type Labels = BTreeMap<BinderKey, Label>;

impl Builder<'_> {
    // Keep these temporaries out of every recursive expression frame in debug
    // builds. The enclosing expression already entered the shared depth guard;
    // this dispatch helper changes neither its accounting nor evaluation order.
    pub(super) fn coherent_lift(
        &mut self,
        expression: &Expr,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        let ExprKind::CoherentLift {
            input,
            pattern,
            body,
        } = &expression.kind
        else {
            unreachable!("coherent-lift expression dispatch")
        };
        let span = expression.span;
        let value = self.expr(input, scope, frame, depth)?;
        let input_basis = value.ty.quantum_basis().ok_or_else(|| {
            error(
                "type",
                span,
                "coherent lift requires one whole quantum owner",
            )
        })?;
        let (output_basis, table) =
            self.basis_table(input_basis, pattern, body, &frame.lexical, span)?;
        let input_width = self.basis_width(input_basis, span)?;
        let output_width = self.basis_width(&output_basis, span)?;
        let input_cells = self.basis_cells(&value.ty, span)?;
        let output_cells = self.basis_cells(&output_basis, span)?;
        self.charge_cells(4 + input_cells + output_cells, span)?;
        let input_type = value.ty.clone();
        self.step(
            StepKind::LiftBasis(Arc::new(table)),
            vec![input_type],
            SourceType::quantum(output_basis),
            if input_width == output_width {
                Effect::Unitary
            } else {
                Effect::Isometry
            },
            vec![value],
            frame,
            span,
            0,
        )
    }

    pub(super) fn basis_cells(&mut self, ty: &SourceType, span: Span) -> Result<usize> {
        crate::frontend::check::type_size_budgeted(
            ty,
            4096,
            64,
            false,
            span,
            &mut |span, amount| {
                self.charge_cells(amount, span)
                    .map_err(crate::frontend::check::SourceError::from)
            },
        )
        .map(|size| size.nodes)
        .map_err(Error::from)
    }

    pub(super) fn basis_width(&mut self, ty: &SourceType, span: Span) -> Result<u32> {
        self.basis_cells(ty, span)?;
        // Both borrowed walks charge every visit/stack entry before allocation;
        // the width walk uses no recursive Rust calls outside the frame guard.
        self.charge_cells(1, span)?;
        let mut pending = vec![ty];
        let mut width = 0u32;
        while let Some(ty) = pending.pop() {
            self.charge_cells(1, span)?;
            let added = match &ty.kind {
                TypeKind::Unit => 0,
                TypeKind::Bit => 1,
                TypeKind::Bits(width) => *width,
                TypeKind::Tuple(fields) => {
                    self.charge_cells(fields.len(), span)?;
                    pending.extend(fields.iter().rev());
                    0
                }
                _ => {
                    return Err(error(
                        "type",
                        span,
                        "coherent label requires an exact ordinary basis",
                    ));
                }
            };
            width = width
                .checked_add(added)
                .ok_or_else(|| error("limit", span, "basis width overflow"))?;
            if width > 8 {
                return Err(error(
                    "limit",
                    span,
                    "coherent basis evaluation requires at most eight bits",
                ));
            }
        }
        Ok(width)
    }
    fn basis_tick(&mut self, span: Span, depth: usize) -> Result<()> {
        let overflow = || error("limit", span, "basis work accounting overflow");
        crate::frontend::work::peak("basis_row", "steps", MAX_STEPS, self.basis_work, 1);
        crate::frontend::work::charge(
            "basis_evaluation",
            "steps",
            MAX_BASIS_STEPS,
            self.basis_total,
            1,
        );
        self.basis_work = self.basis_work.checked_add(1).ok_or_else(overflow)?;
        self.basis_total = self.basis_total.checked_add(1).ok_or_else(overflow)?;
        if depth > MAX_DEPTH {
            return Err(error(
                "limit",
                span,
                "basis evaluation exceeds nesting depth 16",
            ));
        }
        if self.basis_work > MAX_STEPS {
            return Err(error(
                "limit",
                span,
                "basis evaluation exceeds 10000 steps for one table row",
            ));
        }
        if self.basis_total > MAX_BASIS_STEPS {
            return Err(error(
                "limit",
                span,
                "basis evaluation exceeds 1000000 steps across all tables of the selected entry",
            ));
        }
        self.charge_cells(1, span)
    }

    fn label_pattern(
        &mut self,
        pattern: &Pattern,
        ty: &SourceType,
        value: u16,
        labels: &mut Labels,
        depth: usize,
    ) -> Result<()> {
        let span = match pattern {
            Pattern::Name(_, span) | Pattern::Wildcard(span) | Pattern::Tuple(_, span) => *span,
        };
        self.enter(span)?;
        let result = self.label_pattern_inner(pattern, ty, value, labels, depth);
        self.active_frames -= 1;
        result
    }

    fn label_pattern_inner(
        &mut self,
        pattern: &Pattern,
        ty: &SourceType,
        value: u16,
        labels: &mut Labels,
        depth: usize,
    ) -> Result<()> {
        let span = match pattern {
            Pattern::Name(_, span) | Pattern::Wildcard(span) | Pattern::Tuple(_, span) => *span,
        };
        self.basis_tick(span, depth)?;
        self.basis_width(ty, span)?;
        match pattern {
            Pattern::Name(name, _) => {
                let cells = self.basis_cells(ty, span)?;
                self.charge_cells(2 + name.key.name.len() + cells, span)?;
                if labels
                    .insert(
                        name.key.clone(),
                        Label {
                            ty: ty.clone(),
                            value,
                        },
                    )
                    .is_some()
                {
                    return Err(error("ownership", span, "duplicate original basis binder"));
                }
            }
            Pattern::Wildcard(_) => {}
            Pattern::Tuple(patterns, _) => {
                let fields = ty.pattern_fields(patterns.len()).ok_or_else(|| {
                    error(
                        "type",
                        span,
                        "basis pattern differs from its exact Unit/product tree",
                    )
                })?;
                let mut offset = 0;
                for (pattern, field) in patterns.iter().zip(fields) {
                    let bits = self.basis_width(field, span)?;
                    let label = (value >> offset) & ((1u16 << bits) - 1);
                    self.label_pattern(pattern, field, label, labels, depth + 1)?;
                    offset += bits;
                }
            }
        }
        Ok(())
    }

    fn label_expression(
        &mut self,
        expression: &Expr,
        labels: &Labels,
        lexical: &Arc<Table>,
        depth: usize,
    ) -> Result<Label> {
        self.enter(expression.span)?;
        let result = self.label_expression_inner(expression, labels, lexical, depth);
        self.active_frames -= 1;
        result
    }

    fn label_expression_inner(
        &mut self,
        expression: &Expr,
        labels: &Labels,
        lexical: &Arc<Table>,
        depth: usize,
    ) -> Result<Label> {
        let span = expression.span;
        self.basis_tick(span, depth)?;
        let result = match &expression.kind {
            ExprKind::Unit => Label {
                ty: SourceType::unit(),
                value: 0,
            },
            ExprKind::Name(reference) => {
                let label = reference.get(labels).ok_or_else(|| {
                    error(
                        "name",
                        span,
                        "basis value is outside its original isolated scope",
                    )
                })?;
                let cells = self.basis_cells(&label.ty, span)?;
                self.charge_cells(cells, span)?;
                Label {
                    ty: label.ty.clone(),
                    value: label.value,
                }
            }
            ExprKind::Tuple(fields) => {
                self.charge_cells(1 + fields.len(), span)?;
                let mut types = Vec::with_capacity(fields.len());
                let mut offset = 0;
                let mut value = 0;
                let mut nodes = 1usize;
                for field in fields {
                    let label = self.label_expression(field, labels, lexical, depth + 1)?;
                    let bits = self.basis_width(&label.ty, field.span)?;
                    nodes = nodes.saturating_add(self.basis_cells(&label.ty, span)?);
                    if offset + bits > 8 || nodes > 4096 {
                        return Err(error(
                            "limit",
                            span,
                            "coherent product exceeds basis capacity",
                        ));
                    }
                    value |= label.value << offset;
                    offset += bits;
                    types.push(label.ty);
                }
                Label {
                    ty: SourceType::tuple(types),
                    value,
                }
            }
            ExprKind::Boolean(operation, operands) => {
                if operands.len() != operation.arity() {
                    return Err(error("type", span, "basis Boolean operand arity differs"));
                }
                self.charge_cells(operands.len(), span)?;
                let mut values = Vec::with_capacity(operands.len());
                for operand in operands {
                    let label = self.label_expression(operand, labels, lexical, depth + 1)?;
                    if label.ty != SourceType::bit() {
                        return Err(error(
                            "type",
                            operand.span,
                            "basis Boolean operand is not exact Bit",
                        ));
                    }
                    values.push(label.value);
                }
                let value = match operation {
                    Boolean::Constant(value) => u16::from(*value),
                    Boolean::Not => values[0] ^ 1,
                    Boolean::And => values[0] & values[1],
                    Boolean::Xor => values[0] ^ values[1],
                };
                Label {
                    ty: SourceType::bit(),
                    value,
                }
            }
            ExprKind::Call(reference, statics, arguments) => {
                if !statics.is_empty() {
                    return Err(error(
                        "unsupported",
                        span,
                        "basis calls do not infer static arguments",
                    ));
                }
                match reference.target(lexical) {
                    ResolvedUse::Global(Target::Primitive(id)) => {
                        // Compare the original canonical primitive identity;
                        // no path String is allocated or source name re-resolved.
                        if id != crate::frontend::resolve::PrimitiveId::EmptyBits
                            || !arguments.is_empty()
                        {
                            return Err(error(
                                "unsupported",
                                span,
                                "basis constructor is outside the admitted ordinary profile",
                            ));
                        }
                        Label {
                            ty: SourceType::bits(0),
                            value: 0,
                        }
                    }
                    ResolvedUse::Global(Target::Declaration(id)) => {
                        let interface = self.program.checked.interface(id);
                        if interface.kind != crate::frontend::ast::FnKind::Classical {
                            return Err(error(
                                "type",
                                span,
                                "basis call requires an original classical declaration",
                            ));
                        }
                        crate::frontend::work::charge(
                            "selected_calls",
                            "calls",
                            MAX_CALLS,
                            self.calls,
                            1,
                        );
                        self.calls = self.calls.checked_add(1).ok_or_else(|| {
                            error("limit", span, "basis call accounting overflow")
                        })?;
                        if self.calls > MAX_CALLS {
                            return Err(error(
                                "limit",
                                span,
                                "basis calls exceed 1024 combined calls",
                            ));
                        }
                        self.charge_cells(1, span)?;
                        let (_, function) = self.program.definition(id)?;
                        let function = Arc::clone(function);
                        let program = self.program;
                        let closed = super::super::bindings::closed_interface_budgeted(
                            program,
                            id,
                            &BTreeMap::new(),
                            &BTreeMap::new(),
                            "basis classical call",
                            span,
                            |span, cells| self.charge_cells(cells, span),
                        )?;
                        if arguments.len() != closed.parameters.len()
                            || function.arguments.len() != arguments.len()
                            || !function.body.statements.is_empty()
                        {
                            return Err(error(
                                "type",
                                span,
                                "basis call differs from its complete checked interface",
                            ));
                        }
                        self.charge_cells(arguments.len(), span)?;
                        let mut actual = Vec::with_capacity(arguments.len());
                        for (argument, ty) in arguments.iter().zip(&closed.parameters) {
                            let label =
                                self.label_expression(argument, labels, lexical, depth + 1)?;
                            if label.ty != *ty {
                                return Err(error(
                                    "type",
                                    argument.span,
                                    "basis argument differs from its exact type tree",
                                ));
                            }
                            actual.push(label);
                        }
                        let mut inner = Labels::new();
                        for ((pattern, _), label) in function.arguments.iter().zip(actual) {
                            self.label_pattern(
                                pattern,
                                &label.ty,
                                label.value,
                                &mut inner,
                                depth + 1,
                            )?;
                        }
                        let label = self.label_expression(
                            &function.body.result,
                            &inner,
                            &function.lexical,
                            depth + 1,
                        )?;
                        if label.ty != closed.result {
                            return Err(error(
                                "type",
                                span,
                                "basis result differs from its exact declared tree",
                            ));
                        }
                        label
                    }
                    _ => {
                        return Err(error(
                            "name",
                            span,
                            "basis callee is not its original global definition",
                        ));
                    }
                }
            }
            _ => {
                return Err(error(
                    "unsupported",
                    span,
                    "basis evaluation requires a checked total ordinary body",
                ));
            }
        };
        let bits = self.basis_width(&result.ty, span)?;
        if usize::from(result.value) >= (1usize << bits) {
            return Err(error(
                "type",
                span,
                "basis label is outside its exact result tree",
            ));
        }
        Ok(result)
    }

    pub(super) fn basis_table(
        &mut self,
        input: &SourceType,
        pattern: &Pattern,
        body: &Expr,
        lexical: &Arc<Table>,
        span: Span,
    ) -> Result<(SourceType, Vec<u16>)> {
        let input_width = self.basis_width(input, span)?;
        let count = 1usize << input_width;
        // Both table slots and the complete bounded output seen-set are charged
        // before their allocation, including the one-label zero-width domain.
        self.charge_cells(count + 256, span)?;
        let mut table = Vec::with_capacity(count);
        let mut seen = vec![false; 256];
        let mut result_type = None;
        for label in 0..count {
            // A row has its own step allowance. Its labels, closed interfaces
            // and type walks are dropped before the next row, so their cells
            // and calls count toward the proposal only while the row is evaluated.
            self.basis_work = 0;
            let retained = self.cells;
            let expanded = self.calls;
            let mut labels = Labels::new();
            let value = u16::try_from(label)
                .map_err(|_| error("limit", span, "basis label conversion overflow"))?;
            self.label_pattern(pattern, input, value, &mut labels, 0)?;
            let output = self.label_expression(body, &labels, lexical, 0)?;
            let output_width = self.basis_width(&output.ty, span)?;
            // The table keeps one copy of its result tree.
            let kept = if result_type.is_none() {
                self.basis_cells(&output.ty, span)?
            } else {
                0
            };
            self.cells = retained;
            self.calls = expanded;
            self.charge_cells(kept, span)?;
            if output_width < input_width {
                return Err(error(
                    "type",
                    span,
                    "coherent basis lift cannot shrink its domain",
                ));
            }
            if result_type.as_ref().is_some_and(|ty| *ty != output.ty) {
                return Err(error(
                    "type",
                    span,
                    "coherent basis output varies its exact tree",
                ));
            }
            if seen[usize::from(output.value)] {
                return Err(error(
                    "ownership",
                    span,
                    "coherent basis lift is not injective",
                ));
            }
            seen[usize::from(output.value)] = true;
            if result_type.is_none() {
                result_type = Some(output.ty);
            }
            table.push(output.value);
        }
        Ok((
            result_type.expect("finite basis has at least one label"),
            table,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn builder(program: &ParsedProgram) -> Builder<'_> {
        Builder {
            program,
            phase_limit: 8,
            definitions: vec![],
            cache: BTreeMap::new(),
            active: BTreeSet::new(),
            calls: 0,
            folds: 0,
            steps: 0,
            cells: 0,
            active_frames: 0,
            active_call: None,
            basis_work: 0,
            basis_total: 0,
        }
    }

    fn table(
        builder: &mut Builder<'_>,
        path: &str,
        input: &SourceType,
    ) -> Result<(SourceType, Vec<u16>)> {
        let program = builder.program;
        let id = program.checked.resolution.qualified(path).unwrap();
        let (_, function) = program.definition(id).unwrap();
        let ExprKind::CoherentLift { pattern, body, .. } = &function.body.result.kind else {
            panic!("original projected lift");
        };
        builder.basis_table(input, pattern, body, &function.lexical, function.span)
    }

    #[test]
    fn coherent_table_precharges_storage_and_combined_label_work() {
        let program = ParsedProgram::parse(
            crate::edition::Edition::E2026,
            BTreeMap::from([(
                "main".into(),
                "pub unitary fn f(q:Q<Bit>)->Q<Bit>{basis q as x {not x}}".into(),
            )]),
        )
        .unwrap();
        for (cells, total, frames) in [
            (MAX_CELLS - 256, 0, 0),
            (0, MAX_BASIS_STEPS, 0),
            (0, 0, 63),
            (0, 0, 64),
        ] {
            let mut builder = builder(&program);
            builder.cells = cells;
            builder.basis_total = total;
            builder.active_frames = frames;
            let error = table(&mut builder, "main::f", &SourceType::bit()).unwrap_err();
            assert_eq!(error.code(), "limit");
            assert_eq!(
                builder.active_frames, frames,
                "basis failure restores the suspended caller depth"
            );
        }
    }

    // Different five-bit maps once shared one 10000-step allowance, and the
    // calls and type walks of their 32 rows stayed charged to the proposal (#1286).
    #[test]
    fn each_table_row_has_its_own_steps_and_releases_its_evaluation_cells() {
        let word = "(Bit,(Bit,(Bit,(Bit,Bit))))";
        let z = "(a,(b,(c,(d,e))))";
        let source = format!(
            "classical fn choose(f:Bit,y:Bit,n:Bit)->Bit{{n xor (f and (y xor n))}}
            classical fn pick(f:Bit,{z}:{word},(v,(w,(x,(y,t)))):{word})->{word}{{
                (choose(f,a,v),(choose(f,b,w),(choose(f,c,x),(choose(f,d,y),choose(f,e,t)))))}}
            classical fn top({z}:{word})->Bit{{d and e}}
            classical fn low({z}:{word})->{word}{{(b,(a,(c,(d,e))))}}
            classical fn mid({z}:{word})->{word}{{(a,(c,(b,(d,e))))}}
            classical fn high({z}:{word})->{word}{{(a,(b,(c,(e,d))))}}
            classical fn first({z}:{word})->{word}{{pick(top({z}),low({z}),{z})}}
            classical fn second({z}:{word})->{word}{{pick(top({z}),mid({z}),{z})}}
            classical fn third({z}:{word})->{word}{{pick(top({z}),{z},high({z}))}}
            classical fn fourth({z}:{word})->{word}{{pick(top({z}),{z},mid({z}))}}
            pub unitary fn f(q:Q<{word}>)->Q<{word}>{{basis q as z {{first(z)}}}}
            pub unitary fn g(q:Q<{word}>)->Q<{word}>{{basis q as z {{second(z)}}}}
            pub unitary fn h(q:Q<{word}>)->Q<{word}>{{basis q as z {{third(z)}}}}
            pub unitary fn k(q:Q<{word}>)->Q<{word}>{{basis q as z {{fourth(z)}}}}"
        );
        let program = ParsedProgram::parse(
            crate::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source)]),
        )
        .unwrap();
        let bit = SourceType::bit;
        let input = [bit(), bit(), bit()]
            .into_iter()
            .fold(SourceType::tuple(vec![bit(), bit()]), |rest, first| {
                SourceType::tuple(vec![first, rest])
            });
        // The first field of a product is the low bit of its label.
        let exchange = |label: u16, i: u16, j: u16| {
            let differs = ((label >> i) ^ (label >> j)) & 1;
            label ^ ((differs << i) | (differs << j))
        };
        let top = |label: u16| label >> 3 == 0b11;
        let maps: [(&str, &dyn Fn(u16) -> u16); 4] = [
            ("main::f", &|l| if top(l) { exchange(l, 0, 1) } else { l }),
            ("main::g", &|l| if top(l) { exchange(l, 1, 2) } else { l }),
            ("main::h", &|l| if top(l) { l } else { exchange(l, 3, 4) }),
            ("main::k", &|l| if top(l) { l } else { exchange(l, 1, 2) }),
        ];
        let mut builder = builder(&program);
        for (path, map) in maps {
            let before = builder.cells;
            let (output, rows) = table(&mut builder, path, &input).unwrap();
            assert_eq!(output, input);
            assert_eq!(rows, (0..32).map(map).collect::<Vec<_>>(), "{path}");
            // The table, its seen-set and one result tree stay charged.
            assert!(builder.cells - before < 32 + 256 + 64, "{path}");
            assert!(builder.basis_work <= MAX_STEPS);
            // Nine calls evaluate one row. The four tables make 1152 of them.
            assert_eq!(builder.calls, 0, "{path}");
        }
        assert!(builder.basis_total > MAX_STEPS, "{}", builder.basis_total);

        // One row still stops at the existing step bound.
        builder.basis_work = MAX_STEPS;
        let id = program.checked.resolution.qualified("main::f").unwrap();
        let (_, function) = program.definition(id).unwrap();
        let ExprKind::CoherentLift { body, .. } = &function.body.result.kind else {
            panic!("original projected lift");
        };
        let Err(error) = builder.label_expression(body, &Labels::new(), &function.lexical, 0)
        else {
            panic!("a row past its step allowance");
        };
        assert_eq!(error.code(), "limit");
        assert!(error.message().contains("for one table row"));
    }
}
