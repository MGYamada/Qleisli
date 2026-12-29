//! Isolated lowering for exact semantic compute/use/uncompute contracts.
//!
//! Both circuits are retained in raw IR. The independent verifier, rather than
//! this frontend, establishes their intertwining equation and authorizes the
//! private auxiliary's exact cleanup.

use super::*;
use crate::contract::{MAX_CLEAN_COMPUTATION_BITS, MAX_CONTRACT_STEPS};

impl Lowerer<'_, '_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn certified_computed(
        &mut self,
        module: &str,
        span: Span,
        source: Value,
        function: &Ident,
        static_args: &[StaticOp],
        logical: &Ident,
        data_binder: &Ident,
        ancilla_binder: &Ident,
        body: &Block,
        env: &Env,
    ) -> Result<Value, CompileError> {
        let source_slot = self.quantum(module, span, &source, false)?;
        self.compiler
            .charge(module, span, self.raw.registers[&source_slot].size())?;
        let source_reg = self.raw.registers[&source_slot].clone();
        if source_reg.wires.len() >= MAX_CLEAN_COMPUTATION_BITS {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                format!(
                    "semantic contracts currently allow at most {} data bits and 1 auxiliary bit",
                    MAX_CLEAN_COMPUTATION_BITS - 1
                ),
            ));
        }
        if self
            .compiler
            .locals()
            .local_key(function)
            .is_some_and(|key| env.contains_key(key))
            || self.bound_operation(function).is_some()
        {
            return Err(self.error(
                module,
                function.span,
                ErrorCode::TypeMismatch,
                "with_computed requires a classical function name, not a local value",
            ));
        }
        let Callee::User(key) = self.compiler.resolve(module, function)? else {
            return Err(self.error(
                module,
                function.span,
                ErrorCode::TypeMismatch,
                "predicate must be a classical function",
            ));
        };
        let instance = self.computed_predicate_instance(module, function, key, static_args)?;
        let (table, requires_source) =
            self.computed_table(module, function, key, &source_reg.basis, instance)?;
        if data_binder.text == ancilla_binder.text {
            return Err(self.error(
                module,
                ancilla_binder.span,
                ErrorCode::Ownership,
                "certified data and auxiliary binders must be distinct",
            ));
        }
        let logical_steps =
            self.static_steps(module, logical, &source_reg.basis, env, logical.span)?;
        let (use_steps, circuit) = self.certified_body(
            module,
            &source_reg.basis,
            data_binder,
            ancilla_binder,
            body,
            env,
            "certified with_computed",
        )?;
        if use_steps.len() > MAX_CONTRACT_STEPS || logical_steps.len() > MAX_CONTRACT_STEPS {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                format!(
                    "semantic contract circuits currently allow at most {MAX_CONTRACT_STEPS} steps each"
                ),
            ));
        }
        let wire = self.wire();
        let output = self.token();
        let start = self.raw.operations.len();
        self.raw.operations.push(RawOp::CertifiedCompute {
            source: source_reg.token,
            source_out: output,
            ancilla_wires: vec![wire],
            function: table,
            use_steps,
            logical_steps,
        });
        self.raw
            .registers
            .get_mut(&source_slot)
            .expect("owned source")
            .token = output;
        self.record_circuit_sources(module, span, start, circuit);
        if requires_source {
            self.nominal_basis_used = Some(true);
        }
        quantum_match::nominal::record_coherent_table(self, module, span, start, 1)?;
        Ok(source)
    }

    pub(super) fn workspace(
        &mut self,
        module: &str,
        span: Span,
        scope: &crate::frontend::ast::WorkspaceScope,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        if !self.uses_qmatch_v5() || self.nominal_qmatch.is_none() {
            return Err(self.error(
                module,
                span,
                ErrorCode::Unsupported,
                "workspace scope requires the original source-body gate",
            ));
        }
        let data = self.expr(module, &scope.data, env)?;
        let scratch = scope
            .dirty
            .as_ref()
            .map(|arg| self.expr(module, arg, env))
            .transpose()?;
        let data_slot = self.quantum(module, span, &data, false)?;
        let reg = &self.raw.registers[&data_slot];
        let bits = reg.wires.len();
        self.compiler.charge(module, span, reg.size())?;
        let basis = reg.basis.clone();
        if bits >= MAX_CLEAN_COMPUTATION_BITS {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                format!(
                    "workspace contracts allow at most {} data bits and one scratch bit",
                    MAX_CLEAN_COMPUTATION_BITS - 1
                ),
            ));
        }
        let label = if scratch.is_some() {
            "dirty workspace"
        } else {
            "clean workspace"
        };
        let (steps, circuit) = self.certified_body(
            module,
            &basis,
            &scope.data_binder,
            &scope.scratch_binder,
            &scope.body,
            env,
            label,
        )?;
        if steps.len() > MAX_CONTRACT_STEPS {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                format!("{label} allows at most {MAX_CONTRACT_STEPS} circuit steps"),
            ));
        }
        let start = self.raw.operations.len();
        let fresh = scratch.is_none();
        let operation;
        let result = if let Some(scratch) = scratch {
            let packed =
                self.primitive_call(module, span, PrimitiveId::Join, vec![data, scratch])?;
            let slot = self.quantum(module, span, &packed, false)?;
            operation = self.raw.operations.len();
            self.apply_circuit(slot, steps);
            self.primitive_call(module, span, PrimitiveId::Split, vec![packed])?
        } else {
            let logical_steps =
                self.static_steps(module, &scope.logical, &basis, env, scope.logical.span)?;
            if logical_steps.len() > MAX_CONTRACT_STEPS {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Limit,
                    format!("{label} allows at most {MAX_CONTRACT_STEPS} logical circuit steps"),
                ));
            }
            let source = self.raw.registers[&data_slot].token;
            let wire = self.wire();
            let output = self.token();
            operation = start;
            self.raw.operations.push(RawOp::CertifiedCompute {
                source,
                source_out: output,
                ancilla_wires: vec![wire],
                function: vec![0; 1 << bits],
                use_steps: steps,
                logical_steps,
            });
            self.raw
                .registers
                .get_mut(&data_slot)
                .expect("owned data")
                .token = output;
            data
        };
        self.record_circuit_sources(module, span, operation, circuit);
        // Every emitted workspace scope requires the original-source v5 checker.
        // Raw checking alone cannot establish a dirty restoration contract.
        self.nominal_basis_used = Some(true);
        let count = self.raw.operations.len() - start;
        quantum_match::nominal::record_workspace(self, module, span, start, count, fresh)?;
        Ok(result)
    }

    fn record_circuit_sources(
        &mut self,
        module: &str,
        span: Span,
        index: usize,
        circuit: CircuitSources,
    ) {
        if !circuit.is_empty() {
            let site = OperationSite {
                module: module.to_owned(),
                span,
                instance: self.specialization_record(),
            };
            self.operation_sources.insert(
                vec![index],
                OperationSource {
                    site,
                    library_call: self.compiler.concrete_context.project_library_call.clone(),
                    circuit: Some(Box::new(circuit)),
                    recursive_put: None,
                    parked_call: None,
                },
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn certified_body(
        &mut self,
        module: &str,
        basis: &Ty,
        data_binder: &Ident,
        ancilla_binder: &Ident,
        body: &Block,
        env: &Env,
        label: &str,
    ) -> Result<(Vec<CircuitStep>, CircuitSources), CompileError> {
        let joint = Ty::quantum(Ty::pair(basis.clone(), Ty::bit()));
        self.compiler
            .check_tree(module, body.span, joint.tree_size())?;
        self.compiler.charge(
            module,
            body.span,
            joint.tree_size().nodes.saturating_mul(3) + env_size(env),
        )?;
        use super::super::operations::CopyWork;
        let bindings = self
            .bindings
            .values()
            .map(|operation| operation.copy_work())
            .fold(CopyWork::default(), CopyWork::combine);
        self.compiler.charge_copy(module, body.span, bindings)?;
        let mut inner = Lowerer {
            nominal_modules: std::rc::Rc::clone(&self.nominal_modules),
            nominal_basis_used: None,
            source_planned: false,
            compiler: self.compiler,
            raw: RawState::new(),
            operation_sources: BTreeMap::new(),
            recursive_call: None,
            typed_site: self.typed_site.clone(),
            instrument_calls: Vec::new(),
            nominal_qmatch: None,
            source_context: None,
            tuple_binding_origins: Vec::new(),
            access_updates: Vec::new(),
            effect: Effect::Unitary,
            contract_effect: Effect::Unitary,
            effect_source: None,
            depth: self.depth,
            bindings: self.bindings.clone(),
        };
        let mut quantum_inputs = vec![];
        let mut classical_inputs = vec![];
        let input = inner.input(
            &joint,
            module,
            body.span,
            &mut quantum_inputs,
            &mut classical_inputs,
        )?;
        let Value::Pair(data, ancilla) =
            inner.primitive_call(module, body.span, PrimitiveId::Split, vec![input])?
        else {
            unreachable!("split returns a pair")
        };
        // Hidden outer names still hide functions, but no outer classical or
        // quantum value can be captured by the independently checked circuit.
        let mut local: Env = env
            .iter()
            .map(|(name, binding)| (name.clone(), binding.hidden()))
            .collect();
        inner.bind_env(data_binder, Binding::Live(*data), &mut local);
        inner.bind_env(ancilla_binder, Binding::Live(*ancilla), &mut local);
        let result = inner.block(module, body, &mut local)?;
        inner.no_owned_bindings(module, body.span, &local, [data_binder, ancilla_binder])?;
        if inner.contract_effect != Effect::Unitary {
            return Err(inner.error(
                module,
                body.span,
                ErrorCode::Effect,
                format!("{label} body must be unitary"),
            ));
        }
        let expected = Ty::pair(Ty::quantum(basis.clone()), Ty::quantum(Ty::bit()));
        if result.ty() != expected {
            return Err(inner.error(
                module,
                body.result.span,
                ErrorCode::TypeMismatch,
                format!("{label} must return (Q<A>, Q<Bit>) in data/auxiliary order"),
            ));
        }
        let Value::Pair(data, ancilla) = result else {
            unreachable!("checked pair type")
        };
        let result =
            inner.primitive_call(module, body.span, PrimitiveId::Join, vec![*data, *ancilla])?;
        let slot = inner.quantum(module, body.span, &result, false)?;
        let raw = RawProgram {
            quantum_inputs,
            classical_inputs,
            operations: inner.raw.operations,
            quantum_outputs: vec![inner.raw.registers[&slot].token],
            classical_outputs: vec![],
            declared_effect: Effect::Unitary,
        };
        let checked = inner
            .compiler
            .kernel
            .accept_raw_with_budget(raw, &mut inner.compiler.exact_work)
            .map_err(|err| {
                let limit = err.code == "limit";
                verification_error(
                    inner.compiler,
                    &inner.operation_sources,
                    module,
                    body.span,
                    err,
                    limit,
                )
            })?;
        super::super::circuit::flatten_with_sources(
            inner.compiler,
            module,
            body.span,
            &checked,
            Some(&inner.operation_sources),
        )
    }
}
