//! Full-instance body/provider reuse after ordinary original contract checks.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;

impl Compiler<'_> {
    fn accepted_copy_work(
        instance: &ClosedInstance,
        body: &AcceptedProgram,
    ) -> operations::CopyWork {
        instance
            .interface
            .parameters
            .iter()
            .chain([&instance.interface.result])
            .map(operations::port_work)
            .fold(
                operations::CopyWork::default(),
                operations::CopyWork::combine,
            )
            .plus(total_size(
                body.output_ports().iter().map(|port| port.wires.len() + 3),
            ))
            .plus(4)
    }

    pub(in crate::frontend::compile) fn materialize_instance(
        &mut self,
        instance: Arc<ClosedInstance>,
        module: &str,
        span: Span,
    ) -> Result<AcceptedProgram, CompileError> {
        self.materialize_instance_with_basis_body(instance, module, span, false)
    }

    pub(in crate::frontend::compile) fn materialize_finite_transform(
        &mut self,
        instance: Arc<ClosedInstance>,
        module: &str,
        span: Span,
    ) -> Result<AcceptedProgram, CompileError> {
        // Select the representation before preparing the provider. The finite
        // transform and its ordinary native evidence both use this same body.
        let previous = std::mem::replace(&mut self.concrete_context.finite_transform, true);
        let target = instance.definition;
        let result = self.materialize_instance(instance, module, span);
        self.concrete_context.finite_transform = previous;
        if matches!(&result, Err(error) if error.code == ErrorCode::Limit)
            && self.has_direct_recursion(target)
        {
            self.record_expansion_site(module, span);
        }
        result
    }

    fn instance_body_profile(&self) -> usize {
        usize::from(self.force_typed_root) + 2 * usize::from(self.concrete_context.finite_transform)
    }

    pub(in crate::frontend::compile) fn validate_body_instance(
        &mut self,
        instance: &ClosedInstance,
        module: &str,
        span: Span,
    ) -> Result<(), CompileError> {
        if self.effect_in_module(module, instance.definition) != Some(instance.source_effect) {
            return Err(self.error(
                module,
                span,
                ErrorCode::Effect,
                "instance source effect differs from this original caller",
            ));
        }
        self.validate_interface_naturals(instance.definition, &instance.interface, span)?;
        let required = self.required_bindings_closed(&instance.definition, &instance.interface)?;
        self.charge(module, span, instance.operations.len() + required.len() + 1)?;
        if instance.operations.len() != required.len() {
            return Err(self.error(
                module,
                span,
                ErrorCode::Arity,
                "instance operation actuals do not match its original interface",
            ));
        }
        for (formal, operation) in &instance.operations {
            self.charge(
                module,
                span,
                formal.name.len().saturating_mul(required.len() + 1) + 2,
            )?;
            let requirement = required.get(formal).ok_or_else(|| {
                self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "instance has a foreign operation actual",
                )
            })?;
            if operation.effect > instance.interface.operations[formal].ceiling() {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Effect,
                    "instance operation exceeds its original source effect ceiling",
                ));
            }
            self.validate_required_operation(requirement, operation, module, span)?;
        }
        Ok(())
    }

    // A selected compilation fixes the originals, entry, kernel and coefficient
    // choice. Only closed Q<Bit> -> Q<Bit> unitary declarations can share a
    // runtime body, and finite transforms have a separate representation.
    fn selected_gate_slot(&self, instance: &ClosedInstance) -> Option<usize> {
        let [input] = instance.interface.parameters.as_slice() else {
            return None;
        };
        (self.force_typed_root
            && self.selected_entry.is_some()
            && instance.record.is_none()
            && instance.source_effect == Effect::Unitary
            && self.source.interfaces[&instance.definition]
                .statics
                .is_empty()
            && instance.interface.bases.is_empty()
            && instance.interface.naturals.is_empty()
            && instance.interface.operations.is_empty()
            && instance.operations.is_empty()
            && input.quantum_basis() == Some(&Ty::bit())
            && instance.interface.result.quantum_basis() == Some(&Ty::bit()))
        .then_some(usize::from(self.concrete_context.finite_transform))
    }

    fn retained_instance_body(&self, instance: &ClosedInstance) -> &AcceptedProgram {
        match instance.record {
            None if self.force_typed_root => {
                let (key, body) = self.concrete_context.selected_gates
                    [usize::from(self.concrete_context.finite_transform)]
                .as_ref()
                .expect("retained selected gate");
                debug_assert_eq!(*key, instance.definition);
                body
            }
            None => &self.checked[&instance.definition],
            Some(record) => {
                let BodyState::Ready(body) =
                    &self.instances[record].bodies[self.instance_body_profile()]
                else {
                    unreachable!()
                };
                body
            }
        }
    }

    fn recheck_instance_body(
        &mut self,
        instance: &ClosedInstance,
        module: &str,
        span: Span,
    ) -> Result<AcceptedProgram, CompileError> {
        let body = self.retained_instance_body(instance);
        let raw = body.raw();
        let transport = crate::frontend::raw_state::operations_size(&raw.operations)
            .saturating_add(raw.classical_inputs.len())
            .saturating_add(raw.classical_outputs.len())
            .saturating_add(raw.quantum_outputs.len())
            .saturating_add(total_size(
                raw.quantum_inputs.iter().map(|port| port.wires.len() + 3),
            ));
        let work = Self::accepted_copy_work(instance, body).plus(transport);
        self.charge_copy(module, span, work)?;
        // A caller decision cannot authorize execution. Compare the immutable
        // graph and its nested evidence with the retained native subject.
        let checked = self
            .kernel
            .check_program_execution(self.retained_instance_body(instance))
            .map_err(|error| {
                self.error(
                    module,
                    span,
                    match error.code {
                        "limit" => ErrorCode::Limit,
                        "contract" => ErrorCode::Contract,
                        _ => ErrorCode::InvalidIr,
                    },
                    error.to_string(),
                )
            })?;
        self.exact_work
            .charge(checked.native_exact_work())
            .map_err(|error| self.op_error(module, span, error.into()))?;
        Ok(checked.into_program())
    }

    fn materialize_instance_with_basis_body(
        &mut self,
        instance: Arc<ClosedInstance>,
        module: &str,
        span: Span,
        reuse_basis_body: bool,
    ) -> Result<AcceptedProgram, CompileError> {
        let profile = self.instance_body_profile();
        self.validate_body_instance(&instance, module, span)?;
        self.check_dormant_instance(Arc::clone(&instance), module, span)?;
        let selected_slot = self.selected_gate_slot(&instance);
        if selected_slot.is_some_and(|slot| {
            self.concrete_context.selected_gates[slot]
                .as_ref()
                .is_some_and(|(key, _)| *key == instance.definition)
        }) {
            // Preserve actual call-depth and active-instance checks. Recheck
            // the entire retained runtime request and execution view with Lean.
            let frame = self.enter_instance(Arc::clone(&instance), module, span)?;
            let result = self.recheck_instance_body(&instance, module, span);
            self.leave_instance(frame);
            return result;
        }
        // Dependency order can supply a nongeneric project body. Only the
        // empty substitution in its original effect and Raw profile can use
        // that graph. Every access site keeps its own control check.
        if instance.record.is_none()
            && !self.force_typed_root
            && !self.concrete_context.finite_transform
            && matches!(self.originals, Originals::Project(_))
        {
            self.charge(module, span, 6 + self.checked.len().max(1).ilog2() as usize)?;
            let key = instance.definition;
            if self.source.interfaces[&key].statics.is_empty()
                && instance.interface.bases.is_empty()
                && instance.interface.naturals.is_empty()
                && instance.operations.is_empty()
                && self.effect_in_module(&self.source.resolution.declaration(key).name.0, key)
                    == Some(instance.source_effect)
                && self.checked.get(&key).is_some_and(|body| {
                    operations::ProviderRoot::of(body) == operations::ProviderRoot::Raw
                })
            {
                return self.recheck_instance_body(&instance, module, span);
            }
        }
        if reuse_basis_body && instance.record.is_none() && !self.concrete_context.finite_transform
        {
            if let Some(body) = self.checked.get(&instance.definition).filter(|body| {
                body.source_body_scope() == Some(crate::interchange::qmatch::v5::BASIS_PROFILE)
            }) {
                let work = Self::accepted_copy_work(&instance, body);
                self.charge_copy(module, span, work)?;
                // This is the same checked definition with an empty original
                // substitution. Its use is still checked in the caller's v5 graph.
                return Ok(self.checked[&instance.definition].clone());
            }
        }
        if let Some(record) = instance.record {
            match &self.instances[record].bodies[profile] {
                BodyState::Preparing => {
                    return Err(self.error(
                        module,
                        span,
                        ErrorCode::RecursiveCall,
                        "concrete body is already preparing for this complete identity",
                    ));
                }
                BodyState::Ready(body) => {
                    if body.has_raw_execution_check() {
                        // A previous use checked this exact immutable Raw
                        // body in execution scope within this compilation.
                        self.charge_copy(module, span, Self::accepted_copy_work(&instance, body))?;
                        let BodyState::Ready(body) = &self.instances[record].bodies[profile] else {
                            unreachable!()
                        };
                        return Ok(body.clone());
                    }
                    let execution = self.recheck_instance_body(&instance, module, span)?;
                    if execution.has_raw_execution_check() {
                        self.instances[record].bodies[profile] =
                            BodyState::Ready(execution.clone());
                        return Ok(execution);
                    }
                    return Ok(self.retained_instance_body(&instance).clone());
                }
                BodyState::Unprepared => {}
            }
            self.instances[record].bodies[profile] = BodyState::Preparing;
        }
        let result = lower::lower_instance_function(
            self,
            Arc::clone(&instance),
            false,
            Some((module, span)),
        );
        if let (Some(slot), Ok(body)) = (selected_slot, &result) {
            // Qmatch requires its own original-body replay and call context.
            if body.runtime_result().is_some() && body.source_body_scope().is_none() {
                self.charge_copy(module, span, Self::accepted_copy_work(&instance, body))?;
                self.concrete_context.selected_gates[slot] =
                    Some((instance.definition, Box::new(body.clone())));
            }
        }
        if let Some(record) = instance.record {
            match &result {
                Ok(body) => {
                    let charge =
                        self.charge_copy(module, span, Self::accepted_copy_work(&instance, body));
                    if let Err(error) = charge {
                        self.instances[record].bodies[profile] = BodyState::Unprepared;
                        return Err(error);
                    }
                    self.instances[record].bodies[profile] = BodyState::Ready(body.clone());
                }
                Err(_) => self.instances[record].bodies[profile] = BodyState::Unprepared,
            }
        }
        result
    }

    pub(in crate::frontend::compile) fn provider_instance(
        &mut self,
        instance: Arc<ClosedInstance>,
        meaning: Option<Key>,
        module: &str,
        span: Span,
    ) -> Result<operations::Operation, CompileError> {
        self.provider_instance_with_formal(instance, meaning, false, module, span)
    }

    pub(super) fn provider_instance_with_formal(
        &mut self,
        instance: Arc<ClosedInstance>,
        meaning: Option<Key>,
        inside_formal_meaning: bool,
        module: &str,
        span: Span,
    ) -> Result<operations::Operation, CompileError> {
        let profile = self.instance_body_profile();
        if instance.source_effect > Effect::Isometry
            || self.effect_in_module(module, instance.definition) != Some(instance.source_effect)
        {
            return Err(self.error(
                module,
                span,
                ErrorCode::Effect,
                "provider's caller-visible source effect must be at most Isometry",
            ));
        }
        let [input] = instance.interface.parameters.as_slice() else {
            return Err(self.error(
                module,
                span,
                ErrorCode::TypeMismatch,
                "provider requires one quantum input and output",
            ));
        };
        let (Some(basis), Some(codomain)) = (
            input.quantum_basis(),
            instance.interface.result.quantum_basis(),
        ) else {
            return Err(self.error(
                module,
                span,
                ErrorCode::TypeMismatch,
                "provider requires exact Q<A> -> Q<B> ports",
            ));
        };
        if !inside_formal_meaning
            && meaning.is_none()
            && (basis.basis_bits().is_none() || codomain.basis_bits().is_none())
        {
            return Err(self.error(
                module,
                span,
                ErrorCode::Unsupported,
                "typed provider requires an original checked Meaning occurrence",
            ));
        }
        if let Some(meaning) = meaning {
            let expected = &self.meanings[&meaning];
            let cost = operations::port_work(&expected.basis)
                .combine(operations::port_work(&expected.codomain))
                .combine(operations::port_work(basis))
                .combine(operations::port_work(codomain));
            self.charge_copy(module, span, cost)?;
            let expected = &self.meanings[&meaning];
            if expected.basis != *basis || expected.codomain != *codomain {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "provider and Meaning have different exact ports",
                ));
            }
        }
        // Both original port types were checked above. A nominal Meaning
        // checks this same retained basis body again in the caller's graph.
        // Generic providers keep the full actual contract/body gate.
        let reuse_basis_body =
            inside_formal_meaning || meaning.is_some_and(|id| self.meanings[&id].target.is_none());
        let body = self.materialize_instance_with_basis_body(
            Arc::clone(&instance),
            module,
            span,
            reuse_basis_body,
        )?;
        let closed_provider = if instance.record.is_none() {
            self.charge(module, span, 5)?;
            if !self.source.interfaces[&instance.definition]
                .statics
                .is_empty()
                || !instance.interface.bases.is_empty()
                || !instance.interface.naturals.is_empty()
                || !instance.operations.is_empty()
            {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "nongeneric provider cache requires the original empty substitution",
                ));
            }
            Some((
                instance.definition,
                meaning,
                instance.source_effect,
                operations::ProviderRoot::of(&body),
            ))
        } else {
            None
        };
        if let Some(cache) = closed_provider {
            self.charge(module, span, self.providers.len() + 1)?;
            if let Some(cached) = self.providers.get(&cache) {
                // The original definition in this immutable source collection
                // binds the source. Fresh native decoding issues fresh receipt
                // identities, so compare the complete canonical accepted Raw
                // graph and retained dependency source bytes before reuse.
                let cost = cached.comparison_work(&body);
                self.charge_snapshot(module, span, cost)?;
                let cached = &self.providers[&cache];
                if !cached.same_artifact(&body) {
                    return Err(self.error(
                        module,
                        span,
                        ErrorCode::Contract,
                        "cached provider has a different freshly checked Raw/source graph",
                    ));
                }
                return Ok(cached.operation.clone());
            }
        }
        if let Some(record) = instance.record {
            self.charge(
                module,
                span,
                self.instances[record].providers[profile].len() + 1,
            )?;
            let mut found = None;
            for (ordinal, (requested, _)) in
                self.instances[record].providers[profile].iter().enumerate()
            {
                if *requested == meaning {
                    found = Some(ordinal);
                    break;
                }
            }
            if let Some(ordinal) = found {
                let cost = self.instances[record].providers[profile][ordinal]
                    .1
                    .copy_work();
                self.charge_copy(module, span, cost)?;
                return Ok(self.instances[record].providers[profile][ordinal].1.clone());
            }
        }
        self.charge_copy(
            module,
            span,
            operations::port_work(basis).combine(operations::port_work(codomain)),
        )?;
        let mut operation = self.provider_program(
            module,
            span,
            instance.definition,
            meaning,
            inside_formal_meaning,
            instance.source_effect,
            basis.clone(),
            codomain.clone(),
            &body,
            &instance.operations,
        )?;
        // Preserve the complete original substitution, including unused actuals.
        // Every clone shares this immutable occurrence; its actual body is still
        // independently encoded and checked by the enclosing native graph.
        self.charge(module, span, 2)?;
        let origin = operation
            .source_origin
            .as_mut()
            .and_then(Arc::get_mut)
            .ok_or_else(|| {
                self.error(
                    module,
                    span,
                    ErrorCode::InvalidIr,
                    "new provider lost its unique original lowering context",
                )
            })?;
        origin.instance = Some(Arc::clone(&instance));
        self.charge(module, span, instance.operations.len().saturating_mul(3))?;
        let reverse = instance
            .operations
            .values()
            .all(|operation| operation.access[0] && operation.access[1]);
        let control = instance
            .operations
            .values()
            .all(|operation| operation.access.iter().all(|access| *access));
        operation.access[1] &= reverse;
        operation.access[2] &= reverse && control;
        if let Some(record) = instance.record {
            let providers = &self.instances[record].providers[profile];
            let growth = if providers.len() == providers.capacity() {
                providers.len() + 1
            } else {
                0
            };
            self.charge_copy(module, span, operation.copy_work().plus(growth + 1))?;
            if growth != 0 {
                self.instances[record].providers[profile].reserve_exact(1);
            }
            self.instances[record].providers[profile].push((meaning, operation.clone()));
        } else if let Some(cache) = closed_provider {
            self.charge_copy(module, span, operation.copy_work().plus(1))?;
            self.providers.insert(
                cache,
                operations::CachedProvider {
                    operation: operation.clone(),
                    body,
                },
            );
        }
        Ok(operation)
    }
}
