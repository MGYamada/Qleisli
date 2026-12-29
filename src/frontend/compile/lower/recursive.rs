//! Iterative expansion of checked decreasing calls in ordinary project bodies.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;

impl Compiler<'_> {
    pub(in crate::frontend::compile) fn record_expansion_site(&mut self, module: &str, span: Span) {
        let Originals::Project(project) = self.originals else {
            return;
        };
        let caller = &project.modules[module];
        if caller.origin != crate::frontend::project::ModuleOrigin::Local {
            return;
        }
        if let Some((line, column)) = coordinates(&caller.source, span) {
            self.concrete_context.expansion_site = Some(Box::new(SourceLocation {
                path: caller.path.clone(),
                span,
                line,
                column,
            }));
        }
    }
}

// Each step points into the original checked AST. A suspended call retains the
// same lexical scope, closed substitutions, effect checks and source positions
// as an ordinary call. Raw owners, fresh IDs and work belong to the whole walk.
struct Suspended<'a> {
    caller: Caller,
    instance: super::super::instances::Frame,
    bindings: super::super::operations::Bindings,
    env: Env,
    check: ReturnCheck,
    site: CallSite<'a>,
    callee: &'a Ident,
    start: usize,
    static_record: Option<usize>,
}

enum Step<'a> {
    Block(&'a Block),
    Statement(&'a Block, usize),
    Bind(&'a Stmt),
    Close(&'a Block, Env),
    Expr(&'a Expr),
    FinishExpr(&'a Expr, usize),
    FinishStatic(Span, (usize, (usize, usize, usize))),
    Field(&'a Ident),
    Condition(Span, &'a Block, &'a Block),
    Arguments(&'a Expr, Vec<Value>),
    Fold(
        Box<statics::Fold<'a>>,
        Option<(Env, super::super::instances::NaturalFrame)>,
    ),
    Resume(Box<Suspended<'a>>),
}

impl Lowerer<'_, '_> {
    pub(super) fn recursive_block(
        &mut self,
        key: Key,
        module: &str,
        body: &Block,
        env: &mut Env,
    ) -> Result<(Value, Option<usize>), CompileError> {
        let depth = self.depth;
        let mut pending = vec![Step::Block(body)];
        let parent = self.compiler.concrete_context.iterating.replace(key);
        let result = self.walk_calls(key, module, body, env, &mut pending);
        // A refusal can occur before a callee's return check. Restore every
        // suspended instance; the ordinary outer call restores its own effects.
        while let Some(step) = pending.pop() {
            match step {
                Step::Resume(saved) => {
                    self.restore_caller(saved.caller);
                    self.bindings = saved.bindings;
                    *env = saved.env;
                    self.compiler.leave_instance(saved.instance);
                }
                Step::Fold(_, Some((outer, index))) => {
                    self.compiler.restore_natural_binding(index);
                    *env = outer;
                }
                _ => {}
            }
        }
        self.compiler.concrete_context.iterating = parent;
        self.depth = depth;
        result
    }

    fn finish_operands(
        &mut self,
        module: &str,
        expr: &Expr,
        values: Vec<Value>,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        use crate::frontend::ordinary::Boolean;
        let operation = match &expr.kind {
            ExprKind::Not(_) => Boolean::Not,
            ExprKind::And(..) => Boolean::And,
            ExprKind::Xor(..) => Boolean::Xor,
            ExprKind::Tuple(_) => return Ok(Value::tuple(values)),
            ExprKind::Record(record) => {
                let mut values = values.into_iter();
                return self.record_value(module, expr.span, record, env, |_, _, _, _| {
                    Ok(values.next().expect("field in original source order"))
                });
            }
            _ => unreachable!("non-call operand list"),
        };
        self.boolean(
            module,
            expr.span,
            operation,
            values.into_iter(),
            env,
            |_, value, _| Ok(value),
        )
    }

    fn walk_calls<'a>(
        &mut self,
        key: Key,
        module: &'a str,
        body: &'a Block,
        env: &mut Env,
        pending: &mut Vec<Step<'a>>,
    ) -> Result<(Value, Option<usize>), CompileError> {
        // Track the first register insertion in a selected static arm.
        // A suspended caller's static region does not enclose its callee.
        let mut static_put = None;
        let mut result: Option<Value> = None;
        while !pending.is_empty() {
            // A failed charge must leave a pending Resume available to unwind.
            self.compiler.tick(module, body.span)?;
            match pending.pop().expect("pending expansion step") {
                Step::Block(block) => {
                    self.enter_block();
                    self.compiler
                        .charge(module, block.span, env_size(env).saturating_mul(2))?;
                    pending.push(Step::Close(block, env.clone()));
                    pending.push(Step::Statement(block, 0));
                }
                Step::Statement(block, index) => {
                    let Some(stmt) = block.statements.get(index) else {
                        pending.push(Step::Expr(&block.result));
                        continue;
                    };
                    self.compiler.tick(module, stmt.span)?;
                    pending.push(Step::Statement(block, index + 1));
                    match &stmt.kind {
                        StmtKind::StaticLet { name, value } => {
                            self.static_binding(module, name, value)?
                        }
                        StmtKind::Let { value, .. } | StmtKind::Expr(value) => {
                            pending.push(Step::Bind(stmt));
                            pending.push(Step::Expr(value));
                        }
                        StmtKind::MutableLet { .. } | StmtKind::Assign { .. } => {
                            return Err(self.error(
                                module,
                                stmt.span,
                                ErrorCode::Unsupported,
                                "mutable bindings and place assignment cannot be lowered",
                            ));
                        }
                    }
                }
                Step::Bind(stmt) => {
                    let value = result.take().expect("value of statement");
                    if let StmtKind::Let { pattern, .. } = &stmt.kind {
                        self.bind(module, pattern, value, env, &mut BTreeSet::new())?;
                    } else if value.owns_quantum() {
                        return Err(self.error(
                            module,
                            stmt.span,
                            ErrorCode::Ownership,
                            "expression statement would discard quantum ownership",
                        ));
                    }
                }
                Step::Close(block, entry) => {
                    *env = self.close_block(module, block, entry, env)?;
                    self.leave_block(true);
                }
                Step::Expr(expr) => {
                    let start = self.begin_expr(module, expr)?;
                    pending.push(Step::FinishExpr(expr, start));
                    match &expr.kind {
                        ExprKind::StaticFold { .. } => {
                            self.prefer_runtime_root();
                            let fold = self.plan_fold(module, expr)?;
                            let initial = fold.initial;
                            pending.push(Step::Fold(Box::new(fold), None));
                            pending.push(Step::Expr(initial));
                        }
                        ExprKind::StaticIf { .. } => {
                            let selected = self.select_static_branch(module, expr)?;
                            if let Some(checkpoint) = self.static_checkpoint() {
                                pending.push(Step::FinishStatic(expr.span, checkpoint));
                            }
                            pending.push(Step::Block(selected));
                        }
                        ExprKind::Field { receiver, field } => {
                            pending.push(Step::Field(field));
                            pending.push(Step::Expr(receiver));
                        }
                        ExprKind::If {
                            condition,
                            then_branch,
                            else_branch,
                        } => {
                            pending.push(Step::Condition(expr.span, then_branch, else_branch));
                            pending.push(Step::Expr(condition));
                        }
                        ExprKind::Tuple(_)
                        | ExprKind::Call { .. }
                        | ExprKind::Not(_)
                        | ExprKind::And(..)
                        | ExprKind::Xor(..)
                        | ExprKind::Record(_) => {
                            pending.push(Step::Arguments(expr, vec![]));
                        }
                        // Other forms retain their normal expression-depth and
                        // specialized lowering guards, including runtime branches.
                        _ => result = Some(self.expr_inner(module, expr, env)?),
                    }
                }
                Step::FinishExpr(expr, start) => {
                    self.depth -= 1;
                    let value = result.take().expect("expression result");
                    result = Some(self.finish_expr(module, expr, start, value)?);
                }
                Step::Field(field) => {
                    let value = result.take().expect("record receiver");
                    result = Some(self.record_field(module, field, value)?);
                }
                Step::Condition(span, then_branch, else_branch) => {
                    let value = result.take().expect("runtime condition");
                    let Value::Classical(condition) = value else {
                        return Err(self.error(
                            module,
                            span,
                            ErrorCode::TypeMismatch,
                            format!(
                                "if requires a Bit condition: expected `Bit`, found `{}`",
                                value.ty().runtime()
                            ),
                        ));
                    };
                    result = Some(self.branch(
                        module,
                        span,
                        condition,
                        then_branch,
                        else_branch,
                        env,
                    )?);
                }
                Step::FinishStatic(span, checkpoint) => {
                    self.finish_static_branch(module, span, Some(checkpoint))?;
                }
                Step::Fold(mut fold, iteration) => {
                    let value = result.take().expect("fold initializer or iteration result");
                    if let Some((outer, index)) = iteration {
                        self.compiler.restore_natural_binding(index);
                        let local = std::mem::replace(env, outer);
                        self.finish_iteration(module, &fold, &local, &value)?;
                    } else {
                        self.seed_fold(module, &mut fold, &value)?;
                    }
                    if let Some(current) = fold.range.next() {
                        let (local, index) =
                            self.enter_iteration(module, &fold, current, env, value)?;
                        let body = fold.body;
                        pending.push(Step::Fold(
                            fold,
                            Some((std::mem::replace(env, local), index)),
                        ));
                        pending.push(Step::Block(body));
                    } else {
                        self.finish_fold(module, &fold)?;
                        result = Some(value);
                    }
                }
                Step::Arguments(expr, mut values) => {
                    if let Some(arg) = result.take() {
                        values.push(arg);
                    }
                    let index = values.len();
                    let next = match &expr.kind {
                        ExprKind::Call { args, .. } | ExprKind::Tuple(args) => args.get(index),
                        ExprKind::Not(input) => (index == 0).then_some(input.as_ref()),
                        ExprKind::And(a, b) | ExprKind::Xor(a, b) => {
                            [a.as_ref(), b.as_ref()].get(index).copied()
                        }
                        ExprKind::Record(record) => {
                            record.fields.get(index).map(|field| &field.value)
                        }
                        _ => unreachable!("argument list"),
                    };
                    if let Some(arg) = next {
                        pending.push(Step::Arguments(expr, values));
                        pending.push(Step::Expr(arg));
                        continue;
                    }
                    let ExprKind::Call {
                        callee,
                        static_args,
                        args,
                    } = &expr.kind
                    else {
                        result = Some(self.finish_operands(module, expr, values, env)?);
                        continue;
                    };
                    let target = if static_args.is_empty() || self.bound_operation(callee).is_some()
                    {
                        None
                    } else {
                        Some(self.compiler.resolve(module, callee)?)
                    };
                    if !matches!(target, Some(Callee::User(target)) if target == key) {
                        if static_put.is_none()
                            && matches!(target, Some(Callee::Primitive(PrimitiveId::PutBit)))
                            && pending
                                .iter()
                                .rev()
                                .take_while(|step| !matches!(step, Step::Resume(_)))
                                .any(|step| matches!(step, Step::FinishStatic(..)))
                        {
                            static_put = Some(self.raw.operations.len());
                        }
                        result = Some(self.runtime_call(
                            module,
                            callee,
                            static_args,
                            env,
                            expr,
                            Some(values),
                        )?);
                        continue;
                    }
                    // The common judgment proved a strict Nat decrease for
                    // this edge. Rebind and check the exact original call site
                    // before starting a fresh expression-depth counter.
                    self.static_name(module, callee, env)?;
                    let args = RuntimeArguments::Values(args);
                    let instance =
                        self.runtime_instance(module, expr, callee, static_args, args, key)?;
                    if !self.compiler.decreases(key, &instance.interface.naturals) {
                        return Err(self.error(module, expr.span, ErrorCode::RecursiveCall,
                            "recursive specialization must decrease a natural argument without increasing another"));
                    }
                    let site = CallSite {
                        module,
                        span: expr.span,
                        args: CallArguments::Runtime(args),
                    };
                    let static_record = instance.record.filter(|_| {
                        self.compiler.source.interfaces[&key].declares_access
                            || !instance.operations.is_empty()
                    });
                    let start = self.raw.operations.len();
                    self.source_context = None;
                    let replay = self.uses_qmatch_v5()
                        && self.nominal_qmatch.is_some()
                        && !self.compiler.in_inactive_region();
                    let (instance, bindings) = self.enter_call_instance(
                        &key,
                        Some(site),
                        instance,
                        replay,
                        Expansion::Suspended,
                    )?;
                    let caller = self.suspend_caller(1);
                    let prepared = (|| {
                        self.nominal_qmatch =
                            quantum_match::nominal::Frame::start(self, key, &values)?;
                        self.prepare_user(&key, values, Some(site))
                    })();
                    let (next, check) = match prepared {
                        Ok(ok) => ok,
                        Err(error) => {
                            self.restore_caller(caller);
                            self.bindings = bindings;
                            self.compiler.leave_instance(instance);
                            return Err(error);
                        }
                    };
                    pending.push(Step::Resume(Box::new(Suspended {
                        caller,
                        instance,
                        bindings,
                        env: std::mem::replace(env, next),
                        check,
                        site,
                        callee,
                        start,
                        static_record,
                    })));
                    pending.push(Step::Block(body));
                }
                Step::Resume(saved) => {
                    let local = std::mem::replace(env, saved.env);
                    let value = result.take().expect("callee result");
                    let effect = self.effect;
                    let checked = self
                        .finish_user(&key, Some(saved.site), local, saved.check, Ok(value))
                        .and_then(|value| {
                            if let Some(frame) = self.nominal_qmatch.take() {
                                frame.check_recursive_body(
                                    self,
                                    module,
                                    saved.site.span,
                                    &value,
                                    effect,
                                )?;
                                self.nominal_qmatch = Some(frame);
                            }
                            self.finish_source_context(&value)?;
                            Ok(value)
                        });
                    self.restore_caller(saved.caller);
                    self.bindings = saved.bindings;
                    self.compiler.leave_instance(saved.instance);
                    result = Some(checked?);
                    let context = self.source_context.take();
                    quantum_match::nominal::record_named(
                        self,
                        module,
                        saved.callee,
                        saved.start,
                        context,
                        saved.static_record,
                    )?;
                }
            }
        }
        Ok((result.expect("recursive block result"), static_put))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recursive_root_offsets_only_its_first_operation_index() {
        let source = |start| OperationSource {
            site: OperationSite {
                module: "main".into(),
                span: Span::new(start, start + 1),
                instance: None,
            },
            library_call: None,
            circuit: None,
            recursive_put: None,
            parked_call: None,
        };
        let sources = OperationSources::from([
            (vec![1], source(10)),
            (vec![5], source(20)),
            (vec![5, 1, 2], source(30)),
        ]);
        let find = |pointer| operation_source(&sources, pointer, 4).map(|s| s.site.span.start);
        assert_eq!(find("/operations/1"), Some(20));
        assert_eq!(find("/operations/1/else_ops/2/input"), Some(30));
        assert_eq!(find("/operations/1/then_ops/2"), Some(20));
        assert_eq!(find("/quantum_inputs/1"), None);
        assert_eq!(find(&format!("/operations/{}", usize::MAX)), None);
    }
}
