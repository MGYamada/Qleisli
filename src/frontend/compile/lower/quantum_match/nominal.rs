//! Propose actual call fragments to the existing original-source qmatch gate.
//! The source reader checks all supported original events and their literal IR.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;
use crate::frontend::compile::operations::Node as OperationBody;
use crate::frontend::types::nominal::Body;
use crate::interchange::carrier::{Interface, Owner};
use crate::interchange::qmatch::{
    ArmBody, ArmSubject, ContextSubject, OperationNode, OperationSubject, Position, SelectionBody,
    SelectionSubject, SourceSite, StaticInterval, WorkspaceInterval,
};

mod arms;
pub(super) use arms::{BuiltinArmOrigin, builtin_arm};
#[cfg(test)]
mod tests;

pub(in crate::frontend::compile::lower) struct Frame {
    key: Key,
    raw_forwarding: Option<Arc<OperationBody>>,
    supplies: Vec<(String, crate::interchange::qmatch::OperationSubject)>,
    inputs: Vec<Owner>,
    classical_inputs: Vec<ClassicalId>,
    start: usize,
    positions: Vec<Position>,
    static_intervals: Vec<StaticInterval>,
    workspace_intervals: Vec<WorkspaceInterval>,
    events_outside_static_profile: usize,
    primitive_prelude: bool,
    selections: Vec<Selection>,
    calls: Vec<(Position, Arc<ContextSubject>)>,
    retained_static_calls: Vec<(String, usize, usize)>,
    retained_mixed_control_calls: Vec<(String, usize)>,
    branches: Vec<(Position, Arc<ContextSubject>, Arc<ContextSubject>)>,
    contains_selections: bool,
    contains_meaning_applications: bool,
    source_gate: bool,
    needs_qmatch_v5: bool,
    requires_mixed_access_replay: bool,
    prefer_runtime_root: bool,
}

struct Selection {
    span: Span,
    offset: usize,
    arms: Vec<ArmSubject>,
    inputs: Vec<Owner>,
    outputs: Vec<Owner>,
    start: usize,
    count: usize,
}

fn outputs(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    value: &Value,
) -> Result<Vec<Owner>, CompileError> {
    // Project actual owner leaves without rewriting the retained runtime tree.
    // Ordinary values and every level of grouping stay in Value/runtime storage.
    match value {
        Value::Quantum(..) => Ok(vec![owner(lower, module, span, value)?]),
        Value::Pair(left, right) => {
            let mut result = outputs(lower, module, span, left)?;
            result.extend(outputs(lower, module, span, right)?);
            Ok(result)
        }
        Value::Tuple(fields) | Value::Record(_, fields) => {
            let mut result = Vec::new();
            for field in fields {
                result.extend(outputs(lower, module, span, field)?);
            }
            Ok(result)
        }
        _ => Ok(Vec::new()),
    }
}

/// Inert metadata must not impose the separate six-bit carrier acceptance
/// profile on an existing built-in Raw owner. Native consumers retain their
/// own type/code limits; describing a tree grants no validity or capability.
pub(super) fn builtin_basis_description(ty: &Ty) -> Vec<crate::interchange::carrier::Atom> {
    use crate::interchange::carrier::Atom;
    let mut result = Vec::new();
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        result.push(match &ty.kind {
            Kind::Unit => Atom::Unit,
            Kind::Bit => Atom::Bit,
            Kind::Bits(width) => Atom::Bits(*width),
            Kind::Tuple(fields) => {
                pending.extend(fields.iter().rev());
                if fields.len() == 2 {
                    Atom::Pair
                } else {
                    Atom::Tuple(fields.len() as u32)
                }
            }
            _ => unreachable!("built-in basis was checked before description"),
        });
    }
    result
}

fn owner(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    value: &Value,
) -> Result<Owner, CompileError> {
    let slot = lower.quantum(module, span, value, false)?;
    let register = &lower.raw.registers[&slot];
    let cost =
        register
            .size()
            .saturating_add(crate::frontend::compile::operations::port_copy_nodes(
                &register.basis,
            ));
    lower.compiler.charge(module, span, cost)?;
    let register = lower.raw.registers[&slot].clone();
    let basis = if register.basis.basis_bits().is_some() {
        lower
            .compiler
            .charge(module, span, 2 * register.basis.tree_size().nodes)?;
        builtin_basis_description(&register.basis)
    } else {
        lower
            .compiler
            .carrier_description(module, span, &register.basis)?
    };
    Ok(Owner {
        port: QuantumPort {
            token: register.token,
            shape: BasisShape {
                bits: register.wires.len() as u8,
            },
            wires: register.wires,
        },
        basis,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "retain the complete original source and native interfaces"
)]
fn retained_raw(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    inputs: &[Owner],
    classical_inputs: &[ClassicalId],
    start: usize,
    value: &Value,
    declared_effect: Effect,
) -> Result<RawProgram, CompileError> {
    lower
        .compiler
        .charge(module, span, value.tree_size().nodes)?;
    let mut quantum_outputs = Vec::new();
    let mut classical_outputs = Vec::new();
    value.outputs(
        &lower.raw.registers,
        &mut quantum_outputs,
        &mut classical_outputs,
    );
    lower.compiler.charge(
        module,
        span,
        crate::frontend::raw_state::operations_size(&lower.raw.operations[start..]),
    )?;
    lower
        .compiler
        .charge(module, span, classical_inputs.len())?;
    Ok(RawProgram {
        quantum_inputs: inputs.iter().map(|owner| owner.port.clone()).collect(),
        classical_inputs: classical_inputs.to_vec(),
        operations: lower.raw.operations[start..].to_vec(),
        quantum_outputs,
        classical_outputs,
        declared_effect,
    })
}

impl Frame {
    pub(in crate::frontend::compile::lower) fn has_parked_owners(&self, live: usize) -> bool {
        self.inputs.len() < live
    }

    /// A pending plain Raw specialization is also lowered in the caller.
    /// Submit that exact complete segment as its own fresh native root, before
    /// it can count as checked. Typed roots, aliased classical inputs and
    /// general operation supplies use independent standalone materialization.
    pub(in crate::frontend::compile::lower) fn check_recursive_body(
        &self,
        lower: &mut Lowerer<'_, '_>,
        module: &str,
        span: Span,
        value: &Value,
        effect: Effect,
    ) -> Result<(), CompileError> {
        if lower.uses_qmatch_v5()
            || lower.compiler.force_typed_root
            || lower.compiler.concrete_context.finite_transform
            || !lower.nominal_modules.borrow().is_empty()
            || self.source_gate
            || self.contains_selections
            || self.needs_qmatch_v5
            || self.contains_meaning_applications
            || self.requires_mixed_access_replay
            || !self.classical_inputs.is_empty()
            || !self.supplies.is_empty()
            || !matches!(value, Value::Quantum(..))
            || ordinary::has_nominal(&value.ty())
            || lower.compiler.nominal_basis_roots.contains(&self.key)
            || lower.compiler.nominal_meaning_roots.contains(&self.key)
        {
            return Ok(());
        }
        let Some(record) = lower.specialization_record() else {
            return Ok(());
        };
        let Some((instance, _, _)) = lower.compiler.concrete_context.pending_calls.get(&record)
        else {
            return Ok(());
        };
        let instance = Arc::clone(instance);
        if !instance.interface.bases.is_empty()
            || !instance.operations.is_empty() && self.raw_forwarding.is_none()
            || instance.definition != self.key
            || lower.compiler.source.interfaces[&self.key].declares_access
            || instance.interface.parameters.len() != self.inputs.len()
            || !instance
                .interface
                .parameters
                .iter()
                .all(|ty| matches!(ty.kind, Kind::Q(_)) && !ordinary::has_nominal(ty))
        {
            return Ok(());
        }
        // A runtime branch merges *every* live register, including those
        // held by a suspended caller. Such spectator phis are outside this
        // signature. Leave that root queued for standalone materialization,
        // including when the branch occurs in a helper.
        if lower.raw.registers.len() > 1 {
            let segment = &lower.raw.operations[self.start..];
            lower.compiler.charge(module, span, segment.len())?;
            if segment
                .iter()
                .any(|op| matches!(op, RawOp::ClassicalBranch { .. }))
            {
                return Ok(());
            }
        }
        lower
            .compiler
            .validate_body_instance(&instance, module, span)?;
        lower.compiler.charge(
            module,
            span,
            total_size(self.inputs.iter().map(|input| input.port.wires.len() + 3)),
        )?;
        let raw = retained_raw(
            lower,
            module,
            span,
            &self.inputs,
            &[],
            self.start,
            value,
            effect,
        )?;
        lower
            .compiler
            .kernel
            .accept_raw_with_budget(raw, &mut lower.compiler.exact_work)
            .map_err(|failure| {
                let limit = failure.code == "limit";
                verification_error_in_segment(
                    lower.compiler,
                    &lower.operation_sources,
                    self.start,
                    module,
                    span,
                    failure,
                    limit,
                )
            })?;
        lower
            .compiler
            .concrete_context
            .pending_calls
            .remove(&record);
        lower
            .compiler
            .concrete_context
            .checked_decreasing
            .insert(record);
        Ok(())
    }

    pub(in crate::frontend::compile::lower) fn start(
        lower: &mut Lowerer<'_, '_>,
        key: Key,
        args: &[Value],
    ) -> Result<Option<Self>, CompileError> {
        let name = lower
            .compiler
            .source
            .resolution
            .declaration(key)
            .name
            .clone();
        let span = lower.compiler.declarations[&key].span;
        lower.compiler.charge(
            &name.0,
            span,
            total_size(args.iter().map(|arg| arg.tree_size().nodes)),
        )?;
        lower.compiler.charge(
            &name.0,
            span,
            total_size(args.iter().map(|arg| arg.tree_size().nodes)).saturating_mul(2),
        )?;
        let mut inputs = Vec::new();
        let mut classical_inputs = Vec::new();
        for arg in args {
            inputs.extend(outputs(lower, &name.0, span, arg)?);
            let mut quantum_tokens = Vec::new();
            arg.outputs(
                &lower.raw.registers,
                &mut quantum_tokens,
                &mut classical_inputs,
            );
        }
        lower.compiler.charge(
            &name.0,
            span,
            classical_inputs.len().saturating_add(1).saturating_pow(2),
        )?;
        // Ordinary actuals may alias. This is the physical SSA interface;
        // original source arguments retain each formal occurrence separately.
        let mut seen = BTreeSet::new();
        classical_inputs.retain(|id| seen.insert(*id));
        let source_gate = inputs.iter().any(|owner| {
            owner.basis.iter().any(|atom| {
                matches!(
                    atom,
                    crate::interchange::carrier::Atom::Enum(..)
                        | crate::interchange::carrier::Atom::Record(..)
                )
            })
        });
        // A plain Raw self-call needs the checked provider and its actual
        // instructions. Do not repeatedly serialize the full chain of Op
        // references for a v5 request that this root cannot issue.
        let raw_forwarding = if !lower.uses_qmatch_v5()
            && !source_gate
            && !lower.compiler.concrete_context.finite_transform
            && lower.compiler.concrete_context.iterating == Some(key)
            && lower.compiler.plain_forwarding(key)
        {
            lower
                .compiler
                .concrete_context
                .current
                .as_ref()
                .filter(|i| i.definition == key)
                .and_then(|i| i.forwarded_provider())
                .cloned()
        } else {
            None
        };
        let supplies = if raw_forwarding.is_some() {
            Vec::new()
        } else {
            lower.compiler.qmatch_supplies(key, &name.0, span)?
        };
        let contains_meaning_applications = supplies
            .iter()
            .any(|(_, operation)| !operation.meaning_references.is_empty());
        Ok(Some(Self {
            key,
            raw_forwarding,
            supplies,
            inputs,
            classical_inputs,
            start: lower.raw.operations.len(),
            positions: Vec::new(),
            static_intervals: Vec::new(),
            workspace_intervals: Vec::new(),
            events_outside_static_profile: 0,
            primitive_prelude: false,
            selections: Vec::new(),
            calls: Vec::new(),
            retained_static_calls: Vec::new(),
            retained_mixed_control_calls: Vec::new(),
            branches: Vec::new(),
            contains_selections: false,
            contains_meaning_applications,
            source_gate,
            needs_qmatch_v5: false,
            requires_mixed_access_replay: false,
            prefer_runtime_root: false,
        }))
    }

    pub(in crate::frontend::compile::lower) fn requires_source_gate(&self) -> bool {
        self.source_gate
    }

    pub(in crate::frontend::compile::lower) fn require_mixed_access_replay(&mut self) {
        self.requires_mixed_access_replay = true;
        self.source_gate = true;
    }

    pub(in crate::frontend::compile::lower) fn retain_mixed_control_call(
        &mut self,
        module: &str,
        offset: usize,
    ) {
        self.retained_mixed_control_calls
            .push((module.into(), offset));
    }

    pub(super) fn require_qmatch_v5(&mut self) {
        self.needs_qmatch_v5 = true;
    }

    pub(in crate::frontend::compile::lower) fn prefer_runtime_root(&mut self) {
        self.prefer_runtime_root = true;
    }

    pub(in crate::frontend::compile::lower) fn record_event_outside_static_profile(&mut self) {
        self.events_outside_static_profile += 1;
    }

    fn include_qmatch_profile(&mut self, body: &ContextSubject) {
        self.needs_qmatch_v5 |= body.needs_qmatch_v5;
        if body.requires_mixed_access_replay {
            self.require_mixed_access_replay();
        }
        self.prefer_runtime_root |= body.prefer_runtime_root;
    }

    pub(in crate::frontend::compile::lower) fn static_checkpoint(&self) -> (usize, usize, usize) {
        (
            self.positions.len(),
            self.static_intervals.len(),
            self.events_outside_static_profile,
        )
    }

    /// A branch inherits its original declaration/actuals, while its literal
    /// operation coordinates start at zero in that actual Raw child list.
    pub(in crate::frontend::compile::lower) fn branch_frame(&self) -> Self {
        Self {
            key: self.key,
            raw_forwarding: self.raw_forwarding.clone(),
            supplies: Vec::new(),
            inputs: Vec::new(),
            // A branch inherits bindings and is not a standalone call scope.
            classical_inputs: Vec::new(),
            start: 0,
            positions: Vec::new(),
            static_intervals: Vec::new(),
            workspace_intervals: Vec::new(),
            events_outside_static_profile: 0,
            primitive_prelude: false,
            selections: Vec::new(),
            calls: Vec::new(),
            retained_static_calls: Vec::new(),
            retained_mixed_control_calls: Vec::new(),
            branches: Vec::new(),
            contains_selections: false,
            contains_meaning_applications: false,
            source_gate: self.source_gate,
            needs_qmatch_v5: false,
            requires_mixed_access_replay: false,
            prefer_runtime_root: false,
        }
    }

    /// Retain a real branch body without pretending that it is the complete
    /// containing source function. The enclosing v5 gate checks its origin.
    pub(in crate::frontend::compile::lower) fn branch_subject(
        self,
        lower: &mut Lowerer<'_, '_>,
        module: &str,
    ) -> Result<Arc<ContextSubject>, CompileError> {
        lower.compiler.charge(
            module,
            lower.compiler.declarations[&self.key].span,
            self.selections.len().saturating_mul(8) + 1,
        )?;
        let selections = self
            .selections
            .into_iter()
            .map(|selected| {
                Ok(SelectionBody {
                    position: position(
                        lower,
                        module,
                        selected.span,
                        selected.offset,
                        selected.start,
                        selected.count,
                    )?,
                    interface: Interface {
                        inputs: selected.inputs,
                        outputs: selected.outputs,
                        public_effect: Effect::Unitary,
                    },
                    arms: selected.arms,
                })
            })
            .collect::<Result<Vec<_>, CompileError>>()?;
        Ok(Arc::new(ContextSubject {
            supplies: self.supplies,
            positions: self.positions,
            static_intervals: self.static_intervals,
            workspace_intervals: self.workspace_intervals,
            selections,
            calls: self.calls,
            branches: self.branches,
            operation: None,
            retained_static_calls: self.retained_static_calls,
            retained_mixed_control_calls: self.retained_mixed_control_calls,
            contains_selections: self.contains_selections,
            contains_meaning_applications: self.contains_meaning_applications,
            requires_source_gate: self.source_gate,
            needs_qmatch_v5: self.needs_qmatch_v5,
            requires_mixed_access_replay: self.requires_mixed_access_replay,
            prefer_runtime_root: self.prefer_runtime_root,
        }))
    }

    pub(in crate::frontend::compile::lower) fn finish(
        self,
        lower: &mut Lowerer<'_, '_>,
        value: &Value,
    ) -> Result<Option<Arc<ContextSubject>>, CompileError> {
        if self.raw_forwarding.is_some()
            && (lower.uses_qmatch_v5()
                || self.source_gate
                || self.contains_selections
                || self.contains_meaning_applications
                || self.requires_mixed_access_replay
                || self.needs_qmatch_v5)
        {
            let name = &lower.compiler.source.resolution.declaration(self.key).name;
            return Err(lower.error(
                &name.0,
                lower.compiler.declarations[&self.key].span,
                ErrorCode::Unsupported,
                "recursive operation requires its original source context",
            ));
        }
        if lower.uses_qmatch_v5() || !self.source_gate && !self.selections.is_empty() {
            let module = lower
                .compiler
                .source
                .resolution
                .declaration(self.key)
                .name
                .0
                .clone();
            return self.branch_subject(lower, &module).map(Some);
        }
        if self.source_gate && self.contains_selections && !self.branches.is_empty() {
            let name = lower
                .compiler
                .source
                .resolution
                .declaration(self.key)
                .name
                .0
                .clone();
            return Err(lower.error(&name, lower.compiler.declarations[&self.key].span, ErrorCode::Unsupported,
                "nominal qmatch with ordinary branches is outside the currently checked source profile"));
        }
        let selections = self.selections;
        if selections.is_empty() {
            return Ok(Some(Arc::new(ContextSubject {
                supplies: self.supplies,
                positions: self.positions,
                static_intervals: self.static_intervals,
                workspace_intervals: self.workspace_intervals,
                selections: Vec::new(),
                calls: self.calls,
                branches: self.branches,
                operation: None,
                retained_static_calls: self.retained_static_calls,
                retained_mixed_control_calls: self.retained_mixed_control_calls,
                contains_selections: self.contains_selections,
                contains_meaning_applications: self.contains_meaning_applications,
                requires_source_gate: self.source_gate,
                needs_qmatch_v5: self.needs_qmatch_v5,
                requires_mixed_access_replay: self.requires_mixed_access_replay,
                prefer_runtime_root: self.prefer_runtime_root,
            })));
        }
        let span = selections
            .first()
            .map_or(lower.compiler.declarations[&self.key].span, |first| {
                first.span
            });
        let name = lower
            .compiler
            .source
            .resolution
            .declaration(self.key)
            .name
            .clone();
        // A qmatch value may be nested in an ordinary runtime product. Keep
        // that value and its full type tree intact; the Raw boundary lists
        // only its actual owners and classical storage, in structural order.
        let declared_effect = lower.compiler.source.effects[&self.key]
            .asserted()
            .unwrap_or_else(|| lower.compiler.source.effects[&self.key].inferred());
        let raw = retained_raw(
            lower,
            &name.0,
            span,
            &self.inputs,
            &self.classical_inputs,
            self.start,
            value,
            declared_effect,
        )?;
        let rows =
            lower
                .compiler
                .qmatch_source_rows(self.key, &name.0, span, self.primitive_prelude)?;
        let sources = rows
            .iter()
            .map(|row| row.as_ref().clone())
            .collect::<Vec<_>>();
        let copies = selections
            .iter()
            .flat_map(|selected| selected.inputs.iter().chain(&selected.outputs))
            .map(|owner| {
                owner.port.wires.len()
                    + owner
                        .basis
                        .iter()
                        .map(|atom| {
                            1 + match atom {
                                crate::interchange::carrier::Atom::Enum(_, names)
                                | crate::interchange::carrier::Atom::Record(_, names) => {
                                    names.iter().map(|name| name.len() + 1).sum::<usize>()
                                }
                                _ => 0,
                            }
                        })
                        .sum::<usize>()
                    + 1
            })
            .sum::<usize>();
        lower.compiler.charge(&name.0, span, copies)?;
        let interfaces = selections
            .iter()
            .map(|selected| Interface {
                inputs: selected.inputs.clone(),
                outputs: selected.outputs.clone(),
                public_effect: Effect::Unitary,
            })
            .collect::<Vec<_>>();
        let subjects = selections
            .iter()
            .zip(&interfaces)
            .map(|(selected, interface)| {
                Ok(SelectionSubject {
                    interface,
                    arms: &selected.arms,
                    position: position(
                        lower,
                        &name.0,
                        selected.span,
                        selected.offset,
                        selected.start,
                        selected.count,
                    )?,
                })
            })
            .collect::<Result<Vec<_>, CompileError>>()?;
        if !selections.is_empty() && self.source_gate {
            let proposal = crate::interchange::qmatch::proposal(
                &raw,
                SourceSite {
                    module: name.0.clone(),
                    function: name.1,
                },
                &self.positions,
                &subjects,
                &sources,
            )
            .and_then(|(artifact, request)| {
                lower
                    .compiler
                    .kernel
                    .check_qmatch_source(&artifact, &request)
            });
            let checked = proposal.map_err(|error| {
                let limit = error.code == "limit";
                verification_error(
                    lower.compiler,
                    &lower.operation_sources,
                    &name.0,
                    span,
                    error,
                    limit,
                )
            })?;
            lower
                .compiler
                .exact_work
                .charge(checked.native().exact_work())
                .map_err(|e| lower.compiler.op_error(&name.0, span, e.into()))?;
        }
        let selections = selections
            .into_iter()
            .zip(interfaces)
            .map(|(selected, interface)| {
                Ok(SelectionBody {
                    interface,
                    position: position(
                        lower,
                        &name.0,
                        selected.span,
                        selected.offset,
                        selected.start,
                        selected.count,
                    )?,
                    arms: selected.arms,
                })
            })
            .collect::<Result<Vec<_>, CompileError>>()?;
        Ok(Some(Arc::new(ContextSubject {
            supplies: self.supplies,
            positions: self.positions,
            static_intervals: self.static_intervals,
            workspace_intervals: self.workspace_intervals,
            selections,
            calls: self.calls,
            branches: self.branches,
            operation: None,
            retained_static_calls: self.retained_static_calls,
            retained_mixed_control_calls: self.retained_mixed_control_calls,
            contains_selections: self.contains_selections,
            contains_meaning_applications: self.contains_meaning_applications,
            requires_source_gate: self.source_gate,
            needs_qmatch_v5: self.needs_qmatch_v5,
            requires_mixed_access_replay: self.requires_mixed_access_replay,
            prefer_runtime_root: self.prefer_runtime_root,
        })))
    }
}

/// Record only a real source dispatch, after its argument expressions have run.
/// Synthetic primitive calls made while lowering qmatch are not source events.
pub(in crate::frontend::compile::lower) fn record_primitive(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    callee: &Ident,
    start: usize,
) -> Result<(), CompileError> {
    let Some(frame) = lower.nominal_qmatch.as_ref() else {
        return Ok(());
    };
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            callee.span,
            ErrorCode::InvalidIr,
            "primitive precedes its original qmatch context",
        )
    })?;
    let count = lower
        .raw
        .operations
        .len()
        .checked_sub(start)
        .ok_or_else(|| {
            lower.error(
                module,
                callee.span,
                ErrorCode::InvalidIr,
                "primitive removed its original operation prefix",
            )
        })?;
    let original = lower.compiler.originals.module(module).ok_or_else(|| {
        lower.error(
            module,
            callee.span,
            ErrorCode::InvalidIr,
            "qmatch primitive context lacks its original source module",
        )
    })?;
    let prelude = !original.ast.no_implicit_prelude;
    let position = position(
        lower,
        module,
        callee.span,
        callee.span.start,
        relative,
        count,
    )?;
    lower.compiler.charge(module, callee.span, 4)?;
    let frame = lower.nominal_qmatch.as_mut().expect("original context");
    frame.positions.push(position);
    frame.primitive_prelude |= prelude;
    Ok(())
}

/// Record the literal Raw interval of one original coherent expression.
pub(in crate::frontend::compile::lower) fn record_coherent_table(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    count: usize,
) -> Result<(), CompileError> {
    let Some(frame) = lower.nominal_qmatch.as_ref() else {
        return Ok(());
    };
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            span,
            ErrorCode::InvalidIr,
            "coherent table precedes its original qmatch context",
        )
    })?;
    let position = position(lower, module, span, span.start, relative, count)?;
    lower.compiler.charge(module, span, 4)?;
    let frame = lower.nominal_qmatch.as_mut().expect("original context");
    frame.record_event_outside_static_profile();
    frame.positions.push(position);
    Ok(())
}

/// Keep the literal occurrence independently of any adjacent Raw shape.
pub(in crate::frontend::compile::lower) fn record_workspace(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    count: usize,
    fresh: bool,
) -> Result<(), CompileError> {
    record_coherent_table(lower, module, span, start, count)?;
    lower.compiler.charge(module, span, 3)?;
    let frame = lower
        .nominal_qmatch
        .as_mut()
        .expect("original workspace context");
    frame.workspace_intervals.push(WorkspaceInterval {
        start: start - frame.start,
        count,
        fresh,
    });
    Ok(())
}

/// A named event encloses only the callee expansion, after its actual argument
/// expressions. Its child's offsets remain in that child's original module.
pub(in crate::frontend::compile::lower) fn record_named(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    callee: &Ident,
    start: usize,
    body: Option<Arc<ContextSubject>>,
    static_record: Option<usize>,
) -> Result<(), CompileError> {
    let Some(frame) = lower.nominal_qmatch.as_ref() else {
        return Ok(());
    };
    let Some(body) = body else {
        if frame.requires_source_gate() {
            return Err(lower.error(
                module,
                callee.span,
                ErrorCode::Unsupported,
                "qmatch call requires its complete original lowering context",
            ));
        }
        return Ok(());
    };
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            callee.span,
            ErrorCode::InvalidIr,
            "named call precedes its original source context",
        )
    })?;
    let count = lower
        .raw
        .operations
        .len()
        .checked_sub(start)
        .ok_or_else(|| {
            lower.error(
                module,
                callee.span,
                ErrorCode::InvalidIr,
                "named call removed its original operation prefix",
            )
        })?;
    let position = position(
        lower,
        module,
        callee.span,
        callee.span.start,
        relative,
        count,
    )?;
    lower.compiler.charge(
        module,
        callee.span,
        8 + static_record.map_or(0, |_| module.len() + 3),
    )?;
    let frame = lower.nominal_qmatch.as_mut().expect("original context");
    frame.record_event_outside_static_profile();
    frame.positions.push(position.clone());
    frame.contains_selections |= body.contains_selections;
    frame.contains_meaning_applications |= body.contains_meaning_applications;
    frame.include_qmatch_profile(&body);
    frame.calls.push((position, body));
    if let Some(record) = static_record {
        frame
            .retained_static_calls
            .push((module.to_owned(), callee.span.start, record));
    }
    Ok(())
}

pub(in crate::frontend::compile::lower) fn retain_checked_calls(
    compiler: &mut Compiler<'_>,
    module: &str,
    span: Span,
    context: &ContextSubject,
) -> Result<(), CompileError> {
    let mut pending = vec![context];
    while let Some(context) = pending.pop() {
        compiler.charge(
            module,
            span,
            context.calls.len() + 2 * context.branches.len() + 1,
        )?;
        for (owner, offset, record) in &context.retained_static_calls {
            compiler.charge(
                module,
                span,
                (owner.len() + 3).saturating_mul(compiler.checked_static_calls.len() + 1),
            )?;
            compiler
                .checked_static_calls
                .entry((owner.clone(), *offset))
                .or_default()
                .insert(*record);
        }
        for (owner, offset) in &context.retained_mixed_control_calls {
            compiler.charge(
                module,
                span,
                (owner.len() + 2).saturating_mul(compiler.checked_mixed_control_calls.len() + 1),
            )?;
            compiler
                .checked_mixed_control_calls
                .insert((owner.clone(), *offset));
        }
        pending.extend(context.calls.iter().map(|(_, child)| child.as_ref()));
        for (_, then_body, else_body) in &context.branches {
            pending.extend([then_body.as_ref(), else_body.as_ref()]);
        }
        for selection in &context.selections {
            compiler.charge(module, span, selection.arms.len() + 1)?;
            pending.extend(selection.arms.iter().filter_map(|arm| match &arm.body {
                ArmBody::Inline { context, .. } => Some(context.as_ref()),
                _ => None,
            }));
        }
    }
    Ok(())
}

/// Retain one actual operation application after its arguments have run.
/// Its child carries the complete original tree, including unused suppliers.
pub(in crate::frontend::compile::lower) fn record_operation(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    operation: &crate::frontend::compile::operations::Operation,
    access: Access,
) -> Result<(), CompileError> {
    if lower.nominal_qmatch.as_ref().is_some_and(|frame| {
        frame
            .raw_forwarding
            .as_ref()
            .is_some_and(|node| Arc::ptr_eq(node, &operation.node))
            && operation
                .source_formal
                .as_ref()
                .is_some_and(|formal| formal.definition == frame.key)
    }) {
        // apply_operation already checked the actual requested access.
        return Ok(());
    }
    if lower.nominal_qmatch.is_none() {
        if operation.uses_carrier() {
            return Err(lower.error(
                module,
                span,
                ErrorCode::Unsupported,
                "typed Meaning application needs its original source context",
            ));
        }
        return Ok(());
    }
    let original = lower
        .compiler
        .qmatch_operation_application(operation, access, module, span)?;
    record_operation_subject(lower, module, span, start, original)
}

/// Keep the original forward body and the entire emitted interval, including
/// a zero-length power. The source reader resolves the operation independently.
pub(in crate::frontend::compile::lower) fn record_named_transform(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    name: &Ident,
    target: &Ty,
    count: Option<u16>,
) -> Result<(), CompileError> {
    if lower.nominal_qmatch.is_none() {
        return Ok(());
    }
    let mut subject = arms::builtin_named_origin(lower, module, name, target)?;
    let child = subject.description.root;
    subject.description.root = subject.description.nodes.len() as u32;
    subject.description.nodes.push(match count {
        Some(count) => OperationNode::Power {
            child,
            count: u32::from(count),
        },
        None => OperationNode::Inverse(child),
    });
    record_operation_subject(lower, module, span, start, subject)
}

fn record_operation_subject(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    original: OperationSubject,
) -> Result<(), CompileError> {
    let frame = lower
        .nominal_qmatch
        .as_ref()
        .expect("original operation context");
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            span,
            ErrorCode::InvalidIr,
            "operation call precedes its original source context",
        )
    })?;
    let count = lower
        .raw
        .operations
        .len()
        .checked_sub(start)
        .ok_or_else(|| {
            lower.error(
                module,
                span,
                ErrorCode::InvalidIr,
                "operation call removed its actual instruction prefix",
            )
        })?;
    let position = position(lower, module, span, span.start, relative, count)?;
    lower.compiler.charge(module, span, 12)?;
    let frame = lower
        .nominal_qmatch
        .as_mut()
        .expect("original operation context");
    frame.record_event_outside_static_profile();
    frame.contains_meaning_applications |= !original.meaning_references.is_empty();
    for body in original.original_contexts() {
        frame.include_qmatch_profile(body);
    }
    let body = Arc::new(ContextSubject {
        operation: Some(Arc::new(original)),
        ..ContextSubject::default()
    });
    frame.positions.push(position.clone());
    frame.calls.push((position, body));
    Ok(())
}

pub(in crate::frontend::compile::lower) fn record_branch(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    then_body: Option<Arc<ContextSubject>>,
    else_body: Option<Arc<ContextSubject>>,
) -> Result<(), CompileError> {
    let Some(frame) = lower.nominal_qmatch.as_ref() else {
        return Ok(());
    };
    let (Some(then_body), Some(else_body)) = (then_body, else_body) else {
        return Err(lower.error(
            module,
            span,
            ErrorCode::InvalidIr,
            "original branch lost one of its actual lowering contexts",
        ));
    };
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            span,
            ErrorCode::InvalidIr,
            "branch precedes its original containing context",
        )
    })?;
    let position = position(lower, module, span, span.start, relative, 1)?;
    lower.compiler.charge(module, span, 12)?;
    let frame = lower
        .nominal_qmatch
        .as_mut()
        .expect("original containing context");
    frame.contains_selections |= then_body.contains_selections || else_body.contains_selections;
    frame.contains_meaning_applications |=
        then_body.contains_meaning_applications || else_body.contains_meaning_applications;
    frame.source_gate |= then_body.requires_source_gate || else_body.requires_source_gate;
    frame.include_qmatch_profile(&then_body);
    frame.include_qmatch_profile(&else_body);
    frame.record_event_outside_static_profile();
    frame.positions.push(position.clone());
    frame.branches.push((position, then_body, else_body));
    Ok(())
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(in crate::frontend::compile::lower) enum StaticRegion {
    Conditional,
    Fold,
}

pub(in crate::frontend::compile::lower) fn record_static(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    start: usize,
    (checkpoint, interval_checkpoint, static_checkpoint): (usize, usize, usize),
    region: StaticRegion,
) -> Result<(), CompileError> {
    let label = match region {
        StaticRegion::Conditional => "static branch",
        StaticRegion::Fold => "static fold",
    };
    let frame = lower
        .nominal_qmatch
        .as_ref()
        .expect("original static context");
    let relative = start.checked_sub(frame.start).ok_or_else(|| {
        lower.error(
            module,
            span,
            ErrorCode::InvalidIr,
            format!("{label} precedes its original context"),
        )
    })?;
    let count = lower
        .raw
        .operations
        .len()
        .checked_sub(start)
        .ok_or_else(|| {
            lower.error(
                module,
                span,
                ErrorCode::InvalidIr,
                format!("{label} removed its original operation prefix"),
            )
        })?;
    let position = position(lower, module, span, span.start, relative, count)?;
    let children = frame
        .positions
        .len()
        .checked_sub(checkpoint)
        .ok_or_else(|| {
            lower.error(
                module,
                span,
                ErrorCode::InvalidIr,
                format!("{label} removed its original position prefix"),
            )
        })?;
    let nested = if region == StaticRegion::Fold {
        frame
            .static_intervals
            .len()
            .checked_sub(interval_checkpoint)
            .ok_or_else(|| {
                lower.error(
                    module,
                    span,
                    ErrorCode::InvalidIr,
                    "static fold removed its enclosing partition prefix",
                )
            })?
    } else {
        0
    };
    lower
        .compiler
        .charge(module, span, 4 + 4 * children + 4 * nested)?;
    let frame = lower
        .nominal_qmatch
        .as_mut()
        .expect("original static context");
    match region {
        StaticRegion::Fold => {
            // A fold has an explicit partition even for no active children.
            // Lowering collects descendants first, so put this parent before them.
            let children = frame.positions.split_off(checkpoint);
            frame.static_intervals.insert(
                interval_checkpoint,
                StaticInterval {
                    parent: position.clone(),
                    children,
                },
            );
        }
        StaticRegion::Conditional => {
            // Prefer v5 for the literal primitive and selection continuation profile.
            // Required v5 checks still cover their additional named continuation forms.
            if frame.events_outside_static_profile != static_checkpoint {
                frame.prefer_runtime_root();
            }
            frame.record_event_outside_static_profile();
            frame.static_intervals.truncate(interval_checkpoint);
            // A selected branch needs an explicit partition only for compound lists.
            if children > 1 {
                frame.static_intervals.push(StaticInterval {
                    parent: position.clone(),
                    children: frame.positions.split_off(checkpoint),
                });
            } else {
                frame.positions.truncate(checkpoint);
            }
        }
    }
    frame.positions.push(position);
    Ok(())
}

fn position(
    lower: &Lowerer<'_, '_>,
    module: &str,
    span: Span,
    offset: usize,
    start: usize,
    count: usize,
) -> Result<Position, CompileError> {
    let number = |value| {
        u32::try_from(value).map_err(|_| {
            lower.error(
                module,
                span,
                ErrorCode::Limit,
                "qmatch source/interval position exceeds u32",
            )
        })
    };
    Ok(Position {
        offset: number(offset)?,
        start: number(start)?,
        count: number(count)?,
    })
}

fn controlled(steps: Vec<CircuitStep>, bits: usize) -> RawProgram {
    RawProgram {
        quantum_inputs: vec![
            QuantumPort {
                token: TokenId(0),
                wires: vec![WireId(0)],
                shape: BasisShape { bits: 1 },
            },
            QuantumPort {
                token: TokenId(1),
                wires: (1..=bits as u32).map(WireId).collect(),
                shape: BasisShape { bits: bits as u8 },
            },
        ],
        classical_inputs: vec![],
        operations: vec![
            RawOp::Join {
                left: TokenId(0),
                right: TokenId(1),
                output: TokenId(2),
            },
            RawOp::ApplyUnitary {
                input: TokenId(2),
                output: TokenId(3),
                steps,
            },
            RawOp::Split {
                input: TokenId(3),
                left: TokenId(4),
                right: TokenId(5),
                left_bits: 1,
            },
        ],
        quantum_outputs: vec![TokenId(4), TokenId(5)],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit<'a>(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    offset: usize,
    target_expression: &Expr,
    written_arms: impl IntoIterator<Item = (&'a QuantumLabel, &'a CoherentArm, Span)>,
    env: &mut Env,
    selector: Value,
    selector_slot: Slot,
    target: Value,
    target_slot: Slot,
) -> Result<Value, CompileError> {
    if lower
        .nominal_qmatch
        .as_ref()
        .is_none_or(|frame| frame.selections.len() >= 128)
    {
        return Err(lower.error(module, span, ErrorCode::Unsupported, "nominal qmatch requires an original structural function with quantum parameters and at most 128 selections"));
    }
    let frame = lower.nominal_qmatch.as_mut().expect("original context");
    frame.source_gate = true;
    frame.require_qmatch_v5();
    let basis = &lower.raw.registers[&selector_slot].basis;
    let count = match &basis.kind {
        Kind::Nominal(nominal) => match &nominal.body {
            Body::Enum(labels) => labels.len(),
            _ => {
                return Err(lower.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "qmatch requires a fieldless enum or built-in ordinal selector",
                ));
            }
        },
        Kind::Unit => 1,
        Kind::Bit => 2,
        Kind::Bits(bits) if *bits <= 6 => 1usize << *bits,
        _ => {
            return Err(lower.error(
                module,
                span,
                ErrorCode::TypeMismatch,
                "qmatch requires a fieldless enum or built-in ordinal selector",
            ));
        }
    };
    let selector_bits = lower.raw.registers[&selector_slot].wires.len();
    lower
        .compiler
        .charge_with_identity(module, span, count, Value::nominal_type_work(basis))?;
    let basis = lower.raw.registers[&selector_slot].basis.clone();
    lower.compiler.charge_snapshot(
        module,
        span,
        Value::nominal_type_work(&lower.raw.registers[&target_slot].basis),
    )?;
    let target_basis = lower.raw.registers[&target_slot].basis.clone();
    let target_bits = lower.raw.registers[&target_slot].wires.len();
    let width_allowed = if lower.uses_qmatch_v5() {
        selector_bits <= MAX_SECTOR_BITS && target_bits <= MAX_SECTOR_BITS
    } else {
        selector_bits + target_bits <= MAX_SECTOR_BITS
    };
    if count == 0 || count > 64 || !width_allowed {
        return Err(lower.error(
            module,
            span,
            ErrorCode::Limit,
            if lower.uses_qmatch_v5() {
                "selected nominal qmatch requires at most six bits per owner and 64 labels"
            } else {
                "nominal qmatch currently requires at most six joined bits and 64 labels"
            },
        ));
    }
    let mut seen = BTreeSet::new();
    let mut steps = Vec::new();
    let mut arms = Vec::new();
    for (label, arm, arm_span) in written_arms {
        let (label_basis, ordinal) = match (&basis.kind, label) {
            (Kind::Nominal(_), QuantumLabel::Variant(label)) => {
                lower.compiler.enum_label(module, label)?
            }
            (Kind::Unit | Kind::Bit | Kind::Bits(_), QuantumLabel::Ordinal(label)) => {
                (basis.clone(), *label as usize)
            }
            _ => {
                return Err(lower.error(
                    module,
                    arm_span,
                    ErrorCode::TypeMismatch,
                    "qmatch requires labels from the exact original selector type",
                ));
            }
        };
        if label_basis != basis || ordinal >= count || !seen.insert(ordinal) {
            return Err(lower.error(
                module,
                arm_span,
                ErrorCode::TypeMismatch,
                "qmatch labels must cover the exact selector declaration once",
            ));
        }
        let (subject, mut body) = match arm {
            CoherentArm::Block(block) => arms::inline_arm(
                lower,
                module,
                block,
                target_expression,
                &target_basis,
                target_bits,
            )?,
            CoherentArm::Operation(operation) => {
                let (body, steps, original) = arms::prepare(
                    lower,
                    module,
                    operation,
                    &target_basis,
                    target_bits,
                    env,
                    target_expression.span,
                )?;
                let subject = ArmSubject {
                    body,
                    controlled: controlled(steps.clone(), target_bits),
                    operation: Some(original),
                };
                (subject, steps)
            }
        };
        lower.compiler.charge(
            module,
            span,
            total_size(body.iter().map(super::super::super::circuit::size)).saturating_mul(2)
                + body.len() * (selector_bits + 1),
        )?;
        arms.push(subject);
        lift_arm(&mut body, selector_bits, target_bits, ordinal, true)
            .map_err(|e| lower.compiler.op_error(module, arm_span, e))?;
        if steps.len().saturating_add(body.len()) > crate::contract::MAX_CONTRACT_STEPS {
            return Err(lower.error(
                module,
                span,
                ErrorCode::Limit,
                "qmatch exceeds the existing circuit step bound",
            ));
        }
        steps.extend(body);
    }
    if seen.len() != count {
        return Err(lower.error(
            module,
            span,
            ErrorCode::TypeMismatch,
            "qmatch requires every exact enum label",
        ));
    }
    apply_selection(lower, module, span, offset, [selector, target], steps, arms)
}

/// Retain the same original source event and literal interval for each lowering profile.
pub(super) fn apply_selection(
    lower: &mut Lowerer<'_, '_>,
    module: &str,
    span: Span,
    offset: usize,
    [selector, target]: [Value; 2],
    steps: Vec<CircuitStep>,
    arms: Vec<ArmSubject>,
) -> Result<Value, CompileError> {
    let frame_start = lower.nominal_qmatch.as_ref().map(|frame| frame.start);
    let inputs = if frame_start.is_some() {
        vec![
            owner(lower, module, span, &selector)?,
            owner(lower, module, span, &target)?,
        ]
    } else {
        Vec::new()
    };
    let start = lower.raw.operations.len();
    let result = apply_selection_steps(lower, module, span, [selector, target], steps)?;
    let Some(frame_start) = frame_start else {
        return Ok(result);
    };
    let selected_outputs = outputs(lower, module, span, &result)?;
    let count = lower.raw.operations.len() - start;
    let relative = start - frame_start;
    let position = position(lower, module, span, offset, relative, count)?;
    lower.compiler.charge(module, span, 4)?;
    let frame = lower
        .nominal_qmatch
        .as_mut()
        .expect("checked original frame");
    for original in arms.iter().filter_map(|arm| arm.operation.as_ref()) {
        for body in original.original_contexts() {
            frame.include_qmatch_profile(body);
        }
    }
    for arm in &arms {
        if let ArmBody::Inline { context, .. } = &arm.body {
            frame.require_qmatch_v5();
            frame.contains_meaning_applications |= context.contains_meaning_applications;
            frame.include_qmatch_profile(context);
        }
    }
    frame.selections.push(Selection {
        span,
        offset,
        arms,
        inputs,
        outputs: selected_outputs,
        start: relative,
        count,
    });
    frame.contains_selections = true;
    frame.positions.push(position);
    Ok(result)
}
