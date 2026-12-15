//! Execute original closed static branches and explicit carry folds.
//! The common judgment still checks every arm and zero-count body. This
//! untrusted emitter selects operations, never replaces their native gates.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::quantum_match::nominal::{self, StaticRegion};
use super::*;
use crate::frontend::check::plans::{
    BodyStaticKind, BodyStaticOriginal, BodyStaticPlan, original_body_static,
};

fn plan_error(
    compiler: &Compiler<'_>,
    work: &mut usize,
    module: &str,
    span: Span,
    message: &'static str,
) -> Result<CompileError, CompileError> {
    compiler.charge_at(work, module, span, message.len() + 1)?;
    Ok(compiler.error(module, span, ErrorCode::TypeMismatch, message))
}

fn folded_binding(binding: &Binding) -> Binding {
    if binding.as_ref().is_some_and(Value::owns_quantum) {
        binding.hidden()
    } else {
        binding.clone()
    }
}

fn pattern_storage(pattern: &Pattern) -> usize {
    match &pattern.kind {
        PatternKind::Name(name) => name.text.len().saturating_mul(4).saturating_add(8),
        PatternKind::Wildcard => 1,
        PatternKind::Tuple(fields) => fields.iter().fold(fields.len() + 1, |size, field| {
            size.saturating_add(pattern_storage(field))
        }),
    }
}

pub(super) struct Fold<'a> {
    pub initial: &'a Expr,
    pub body: &'a Block,
    pub range: std::ops::Range<u32>,
    span: Span,
    quantum: bool,
    index: BinderKey,
    index_span: Span,
    carry: &'a Pattern,
    expected: Ty,
    checkpoint: Option<(usize, (usize, usize, usize))>,
}

impl Lowerer<'_, '_> {
    pub(super) fn static_refusal(
        &mut self,
        module: &str,
        span: Span,
        code: ErrorCode,
        message: &'static str,
    ) -> Result<CompileError, CompileError> {
        self.compiler.charge(module, span, message.len() + 1)?;
        Ok(self.error(module, span, code, message))
    }

    /// Copy only charged immutable handles/keys out of the exact original plan.
    /// A current diagnostic owner or an equal-looking AST is not its identity.
    pub(super) fn static_plan<T>(
        &mut self,
        module: &str,
        original: BodyStaticOriginal<'_>,
        capture: impl FnOnce(&Compiler<'_>, &mut usize, &BodyStaticPlan) -> Result<T, CompileError>,
    ) -> Result<T, CompileError> {
        let span = match original {
            BodyStaticOriginal::Expression(value) => value.span,
            BodyStaticOriginal::Natural(value) => value.span,
            BodyStaticOriginal::Operation(value) => value.span,
        };
        let mut work = self.compiler.work;
        let result = (|| {
            self.compiler
                .charge_at(&mut work, module, span, module.len() + 16)?;
            let lookup = self.compiler.locals();
            let node = match original {
                BodyStaticOriginal::Expression(value) => lookup.try_node_id_expr(value),
                BodyStaticOriginal::Natural(value) => lookup.try_node_id_natural(value),
                BodyStaticOriginal::Operation(value) => lookup.try_node_id_static_op(value),
            };
            let owner = node.and_then(|node| {
                self.compiler
                    .source
                    .resolution
                    .try_declaration(node.definition())
                    .filter(|declaration| declaration.name.0 == module)
                    .map(|declaration| (node.definition(), declaration.module))
            });
            let Some((owner, original_module)) = owner else {
                let message = "static body lacks its original owner and module association";
                self.compiler
                    .charge_at(&mut work, module, span, message.len() + 1)?;
                return Err(self.error(module, span, ErrorCode::TypeMismatch, message));
            };
            let plan = original_body_static(
                &self.compiler.source,
                &lookup,
                owner,
                original_module,
                original,
                &mut |at, cells| self.compiler.charge_at(&mut work, module, at, cells),
                &|at, message| self.error(module, at, ErrorCode::TypeMismatch, message),
            )?;
            capture(self.compiler, &mut work, plan)
        })();
        self.compiler.work = work;
        result
    }

    pub(super) fn static_natural_value(
        &mut self,
        module: &str,
        original: &Natural,
    ) -> Result<u32, CompileError> {
        let (environment, value) = self.static_plan(
            module,
            BodyStaticOriginal::Natural(original),
            |compiler, work, plan| {
                compiler.charge_at(work, module, original.span, 2)?;
                let BodyStaticKind::Natural { value } = &plan.kind else {
                    return Err(plan_error(
                        compiler,
                        work,
                        module,
                        original.span,
                        "static count lacks its original natural plan",
                    )?);
                };
                Ok((Arc::clone(&plan.environment), Arc::clone(value)))
            },
        )?;
        self.compiler.evaluate_plan_natural(&value, &environment)
    }

    pub(super) fn static_binding(
        &mut self,
        module: &str,
        name: &Ident,
        original: &Natural,
    ) -> Result<(), CompileError> {
        let (environment, value) = self.static_plan(
            module,
            BodyStaticOriginal::Natural(original),
            |compiler, work, plan| {
                compiler.charge_at(work, module, original.span, name.text.len() + 12)?;
                let BodyStaticKind::Binding { key, value } = &plan.kind else {
                    return Err(plan_error(
                        compiler,
                        work,
                        module,
                        original.span,
                        "static binding lacks its original initializer plan",
                    )?);
                };
                if compiler.locals().try_binder(name) != Some(key.id) {
                    return Err(plan_error(
                        compiler,
                        work,
                        module,
                        name.span,
                        "static binding differs from its original lexical binder",
                    )?);
                }
                Ok((Arc::clone(&plan.environment), Arc::clone(value)))
            },
        )?;
        // An unused initializer is checked too. References deliberately retain
        // the original alias walk rather than trusting a replacement value map.
        self.compiler.evaluate_plan_natural(&value, &environment)?;
        Ok(())
    }

    pub(super) fn static_branch(
        &mut self,
        module: &str,
        original: &Expr,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        let selected = self.select_static_branch(module, original)?;
        let checkpoint = self.static_checkpoint();
        let result = self.block(module, selected, env)?;
        self.finish_static_branch(module, original.span, checkpoint)?;
        Ok(result)
    }

    pub(super) fn select_static_branch<'a>(
        &mut self,
        module: &str,
        original: &'a Expr,
    ) -> Result<&'a Block, CompileError> {
        let (environment, left, comparison, right) = self.static_plan(
            module,
            BodyStaticOriginal::Expression(original),
            |compiler, work, plan| {
                compiler.charge_at(work, module, original.span, 4)?;
                let BodyStaticKind::Predicate {
                    left,
                    comparison,
                    right,
                } = &plan.kind
                else {
                    return Err(plan_error(
                        compiler,
                        work,
                        module,
                        original.span,
                        "static branch lacks its original predicate plan",
                    )?);
                };
                Ok((
                    Arc::clone(&plan.environment),
                    Arc::clone(left),
                    *comparison,
                    Arc::clone(right),
                ))
            },
        )?;
        let ExprKind::StaticIf {
            then_branch,
            else_branch,
            ..
        } = &original.kind
        else {
            unreachable!("original predicate accessor checked the expression kind")
        };
        let left = self.compiler.evaluate_plan_natural(&left, &environment)?;
        let right = self.compiler.evaluate_plan_natural(&right, &environment)?;
        let truth = match comparison {
            Compare::Eq => left == right,
            Compare::Ne => left != right,
            Compare::Lt => left < right,
            Compare::Le => left <= right,
            Compare::Gt => left > right,
            Compare::Ge => left >= right,
        };
        Ok(if truth { then_branch } else { else_branch })
    }

    pub(super) fn static_checkpoint(&self) -> Option<(usize, (usize, usize, usize))> {
        self.nominal_qmatch
            .as_ref()
            .filter(|_| self.uses_qmatch_v5())
            .map(|frame| (self.raw.operations.len(), frame.static_checkpoint()))
    }

    pub(super) fn finish_static_branch(
        &mut self,
        module: &str,
        span: Span,
        checkpoint: Option<(usize, (usize, usize, usize))>,
    ) -> Result<(), CompileError> {
        if let Some((start, position)) = checkpoint {
            nominal::record_static(
                self,
                module,
                span,
                start,
                position,
                StaticRegion::Conditional,
            )?;
        }
        Ok(())
    }

    fn carry_type(
        &mut self,
        module: &str,
        span: Span,
        value: &Value,
        expected: &Ty,
    ) -> Result<(), CompileError> {
        self.compiler.charge(
            module,
            span,
            value
                .tree_size()
                .nodes
                .saturating_add(expected.tree_size().nodes)
                .saturating_add(4),
        )?;
        let actual = value.ty();
        let mut work = self.compiler.work;
        let same = super::super::operations::same_port_budgeted(&actual, expected, &mut |cells| {
            self.compiler.charge_at(&mut work, module, span, cells)
        });
        self.compiler.work = work;
        if !same? {
            return Err(self.static_refusal(
                module,
                span,
                ErrorCode::TypeMismatch,
                "static fold must preserve the complete exact carry type",
            )?);
        }
        Ok(())
    }

    pub(super) fn static_fold(
        &mut self,
        module: &str,
        original: &Expr,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        let mut fold = self.plan_fold(module, original)?;
        let mut value = self.expr(module, fold.initial, env)?;
        self.seed_fold(module, &mut fold, &value)?;
        while let Some(current) = fold.range.next() {
            let (mut local, frame) = self.enter_iteration(module, &fold, current, env, value)?;
            let result = self.block(module, fold.body, &mut local);
            self.compiler.restore_natural_binding(frame);
            value = result?;
            self.finish_iteration(module, &fold, &local, &value)?;
        }
        self.finish_fold(module, &fold)?;
        Ok(value)
    }

    pub(super) fn plan_fold<'a>(
        &mut self,
        module: &str,
        original: &'a Expr,
    ) -> Result<Fold<'a>, CompileError> {
        let (owner, environment, index, start, end, carry_type) = self.static_plan(
            module,
            BodyStaticOriginal::Expression(original),
            |compiler, work, plan| {
                let BodyStaticKind::Fold {
                    index,
                    start,
                    end,
                    carry_type,
                } = &plan.kind
                else {
                    return Err(plan_error(
                        compiler,
                        work,
                        module,
                        original.span,
                        "static fold lacks its original carry and range plan",
                    )?);
                };
                compiler.charge_at(work, module, original.span, index.name.len() + 6)?;
                Ok((
                    plan.owner,
                    Arc::clone(&plan.environment),
                    index.clone(),
                    Arc::clone(start),
                    Arc::clone(end),
                    Arc::clone(carry_type),
                ))
            },
        )?;
        let ExprKind::StaticFold {
            quantum,
            index: original_index,
            carry,
            initial,
            body,
            ..
        } = &original.kind
        else {
            unreachable!("original fold accessor checked the expression kind")
        };
        self.compiler.charge(module, original.span, 8)?;
        if self.compiler.locals().try_binder(original_index) != Some(index.id) {
            return Err(self.static_refusal(
                module,
                original_index.span,
                ErrorCode::TypeMismatch,
                "static fold differs from its original index binder",
            )?);
        }
        let start = self.compiler.evaluate_plan_natural(&start, &environment)?;
        let end = self.compiler.evaluate_plan_natural(&end, &environment)?;
        if end < start {
            return Err(self.static_refusal(
                module,
                original.span,
                ErrorCode::Contract,
                "static fold requires start <= end",
            )?);
        };
        let expected = self
            .compiler
            .close_body_type(owner, &carry_type, initial.span)?;
        Ok(Fold {
            initial,
            body,
            range: start..end,
            span: original.span,
            quantum: *quantum,
            index,
            index_span: original_index.span,
            carry,
            expected,
            checkpoint: None,
        })
    }

    pub(super) fn seed_fold(
        &mut self,
        module: &str,
        fold: &mut Fold<'_>,
        value: &Value,
    ) -> Result<(), CompileError> {
        // The ordinary initializer runs exactly once, even for an empty range.
        self.carry_type(module, fold.initial.span, value, &fold.expected)?;
        if value.owns_quantum() != fold.quantum {
            return Err(self.static_refusal(
                module,
                fold.span,
                ErrorCode::TypeMismatch,
                "static fold category differs from its exact carry ownership",
            )?);
        }
        let Ok(iterations) = usize::try_from(fold.range.end - fold.range.start) else {
            return Err(self.static_refusal(
                module,
                fold.span,
                ErrorCode::Limit,
                "static fold range exceeds usize",
            )?);
        };
        self.compiler.charge(module, fold.span, iterations)?;
        // Seed events belong to the enclosing sequence.
        fold.checkpoint = self.static_checkpoint();
        Ok(())
    }

    pub(super) fn enter_iteration(
        &mut self,
        module: &str,
        fold: &Fold<'_>,
        current: u32,
        env: &Env,
        value: Value,
    ) -> Result<(Env, super::super::instances::NaturalFrame), CompileError> {
        let body = fold.body;
        let carry = fold.carry;
        // The source frame is never replaced by the iteration's scope.
        // Mixed products containing any Q owner are hidden as a whole.
        let frame_storage = env
            .iter()
            .fold(env_size(env) + env.len() + 1, |size, (key, _)| {
                size.saturating_add(key.name.len())
            });
        self.compiler.charge(module, body.span, frame_storage)?;
        let mut local: Env = env
            .iter()
            .map(|(key, binding)| (key.clone(), folded_binding(binding)))
            .collect();
        self.compiler.charge(
            module,
            carry.span,
            value
                .tree_size()
                .nodes
                .saturating_mul(2)
                .saturating_add(pattern_storage(carry)),
        )?;
        self.bind(module, carry, value, &mut local, &mut BTreeSet::new())?;
        let frame = self
            .compiler
            .push_natural_binding(&fold.index, current, fold.index_span)?;
        Ok((local, frame))
    }

    pub(super) fn finish_iteration(
        &mut self,
        module: &str,
        fold: &Fold<'_>,
        local: &Env,
        value: &Value,
    ) -> Result<(), CompileError> {
        let body = fold.body;
        self.carry_type(module, body.result.span, value, &fold.expected)?;
        let local_storage = local
            .iter()
            .fold(env_size(local) + local.len() + 1, |size, (key, _)| {
                size.saturating_add(key.name.len())
            });
        self.compiler.charge(module, body.span, local_storage)?;
        self.no_owned_bindings(module, body.result.span, local, std::iter::empty())
    }

    pub(super) fn finish_fold(
        &mut self,
        module: &str,
        fold: &Fold<'_>,
    ) -> Result<(), CompileError> {
        if let Some((raw_start, checkpoint)) = fold.checkpoint {
            nominal::record_static(
                self,
                module,
                fold.span,
                raw_start,
                checkpoint,
                StaticRegion::Fold,
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_fold_frame_hides_zero_width_and_mixed_quantum_owners() {
        for value in [
            Value::quantum(0, Ty::unit()),
            Value::quantum(1, Ty::bits(0)),
            Value::pair(Value::EmptyBits, Value::quantum(2, Ty::unit())),
        ] {
            let original = Binding::Live(value);
            assert_eq!(folded_binding(&original), Binding::Hidden { quantum: true });
            assert!(original.as_ref().unwrap().owns_quantum());
        }
        for binding in [
            Binding::Consumed,
            Binding::Hidden { quantum: false },
            Binding::Live(Value::EmptyBits),
            Binding::Live(Value::bits(vec![ClassicalId(7)])),
        ] {
            assert_eq!(folded_binding(&binding), binding);
        }
    }
}
