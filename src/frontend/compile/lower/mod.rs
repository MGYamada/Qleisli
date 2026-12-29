//! Source evaluation, lexical scopes, calls, and checked IR construction.
//!
//! Values and their ownership representation live in `value`; sealed operations
//! and classical branch merging have separate implementations. All of them use
//! the same complete register store and ID supply, including suspended callers.

mod branch;
#[cfg(test)]
mod call_state_tests;
mod certified;
mod classical;
mod computed_phase;
mod dormant_access;
mod function_contract;
mod nominal;
mod operations;
mod ordinary;
mod places;
mod primitives;
mod quantum_match;
mod record;
mod recursive;
mod runtime;
mod runtime_transforms;
mod scope;
mod static_primitives;
mod statics;
mod transforms;
mod value;

use crate::frontend::diagnostic::static_operand_mismatch;

use value::{Binding, Env, Register, Slot, Value, env_size};

use super::*;
use crate::frontend::compile::instances::{ClosedInstance, Expansion};
use crate::frontend::core::PrimitiveId;
use crate::frontend::pattern::{self, BindingContext};
use crate::frontend::raw_state::RawState;
use crate::ir::*;
use std::borrow::Cow;

pub(super) use dormant_access::{PrimitiveControlVisit, check_dormant_primitive_control};

#[derive(Clone, Copy)]
enum CallArguments<'a> {
    Runtime(RuntimeArguments<'a>),
    Classical(&'a [BasisExpr]),
}
impl CallArguments<'_> {
    fn span(self, index: usize) -> Span {
        match self {
            Self::Runtime(args) => args.get(index).span,
            Self::Classical(args) => args[index].span,
        }
    }
}

#[derive(Clone, Copy)]
struct CallSite<'a> {
    module: &'a str,
    span: Span,
    args: CallArguments<'a>,
}

// Diagnostic metadata only: acceptance still depends solely on raw IR.
// Keys use the independent verifier's operation/branch-index path convention.
pub(super) type OperationSources = BTreeMap<Vec<usize>, OperationSource>;
pub(super) type CircuitSources = BTreeMap<usize, OperationSite>;

pub(super) struct OperationSource {
    pub(super) site: OperationSite,
    // Preserve the project edge before a nested bundled call changes the site.
    library_call: Option<(Arc<str>, Span, Key)>,
    pub(super) circuit: Option<Box<CircuitSources>>,
    // Original caller of a recursive builder with a selected static put_bit.
    recursive_put: Option<Box<OperationSite>>,
    // The original unnamed spectator ports participate in a full Raw phi
    // while a by-value named call is replayed with just its argument ports.
    parked_call: Option<Box<(String, Span, Key)>>,
}

#[derive(Clone)]
pub(super) struct OperationSite {
    module: String,
    span: Span,
    pub(super) instance: Option<usize>,
}

enum ComputedPredicate {
    Table(Vec<u16>, bool),
    Circuit(Vec<CircuitStep>),
}

struct TupleBindingOrigin {
    module: String,
    span: Span,
    name: String,
}

fn verification_error(
    compiler: &Compiler<'_>,
    sources: &OperationSources,
    module: &str,
    span: Span,
    failure: crate::interchange::Error,
    limit: bool,
) -> CompileError {
    verification_error_in_segment(compiler, sources, 0, module, span, failure, limit)
}

// The independent root starts at operation zero. Only the leading operation
// index moves when that root is a subcall of a larger Raw program.
fn operation_source<'s>(
    sources: &'s OperationSources,
    pointer: &str,
    first: usize,
) -> Option<&'s OperationSource> {
    if first != 0 && !pointer.starts_with("/operations/") {
        return None;
    }
    let mut path: Vec<usize> = pointer
        .split('/')
        .skip(2)
        .filter_map(|part| match part {
            "then_ops" => Some(0),
            "else_ops" => Some(1),
            _ => part.parse().ok(),
        })
        .collect();
    let index = path.first_mut()?;
    *index = index.checked_add(first)?;
    (1..=path.len())
        .rev()
        .find_map(|length| sources.get(&path[..length]))
}

fn verification_error_in_segment(
    compiler: &Compiler<'_>,
    sources: &OperationSources,
    first: usize,
    module: &str,
    span: Span,
    failure: crate::interchange::Error,
    limit: bool,
) -> CompileError {
    // Optional post-rejection explanations retain source locations. They never
    // issue an acceptance decision or replace the native rejection category.
    let original_site = (|| {
        let mut parts = failure.json_pointer.strip_prefix("/sources/")?.split('/');
        let owner = parts.next()?.replace("~1", "/").replace("~0", "~");
        let start = parts.next()?.parse().ok()?;
        let end = parts.next()?.parse().ok()?;
        let original = compiler.originals.module(&owner)?;
        (parts.next().is_none() && start < end && original.source.get(start..end).is_some())
            .then_some((owner, Span::new(start, end)))
    })();
    let message = if original_site.is_some() {
        format!("{}: {}", failure.code, failure.message)
    } else {
        failure.to_string()
    };
    let (module, span) = original_site.as_ref().map_or_else(
        || {
            operation_source(sources, &failure.json_pointer, first)
                .map_or((module, span), |source| {
                    (source.site.module.as_str(), source.site.span)
                })
        },
        |(owner, span)| (owner.as_str(), *span),
    );
    let mut error = compiler.error(
        module,
        span,
        if limit {
            ErrorCode::Limit
        } else if matches!(failure.code, "io" | "kernel") {
            ErrorCode::Project
        } else if failure.code == "unsupported" {
            ErrorCode::Unsupported
        } else {
            ErrorCode::InvalidIr
        },
        match &compiler.checking {
            Some(key) => {
                // A source work refusal already names the declaration it stopped in.
                let context = format!(" while checking {}", compiler.source.resolution.path(*key));
                if message.ends_with(&context) || message.contains(&format!("{context};")) {
                    message
                } else {
                    message + &context
                }
            }
            None => message,
        },
    );
    error.counterexample = failure.counterexample;
    error
}

// The private lexical and effect state around an inlined source call.
// Recursive expansion can suspend these on the heap while lowering the callee.
struct Caller {
    origins: Vec<BTreeMap<String, Option<TupleBindingOrigin>>>,
    updates: Vec<BTreeSet<BinderKey>>,
    qmatch: Option<quantum_match::nominal::Frame>,
    depth: usize,
}

struct ReturnCheck {
    return_ty: Ty,
    available: Effect,
    previous_effect: Effect,
    previous_contract_effect: Effect,
    previous_effect_source: Option<(String, Span)>,
}

// An original occurrence used only to explain the typed transport and work
// profile. Never include these labels in an admission request or a work receipt.
struct TypedSite {
    module: String,
    span: Span,
    construct: String,
    live_qubits: Option<usize>,
}

// The register store includes quantum values held by pending arguments and
// suspended callers, not just bindings visible in the current lexical Env.
// Branches snapshot registers/effects, but never rewind the fresh ID supply.
// Every emitted program must still pass the independent IR verifier.
struct Lowerer<'c, 'p> {
    compiler: &'c mut Compiler<'p>,
    // Producer eligibility only, never native evidence. Constructor visits in
    // either branch/callee prevent nominal intermediates using untyped Raw.
    nominal_modules: std::rc::Rc<std::cell::RefCell<BTreeSet<String>>>,
    // Enabled only for a complete root that can require independent body checking.
    nominal_basis_used: Option<bool>,
    // Root requires original-body checking before any operations are lowered.
    source_planned: bool,
    raw: RawState<u32>,
    operation_sources: OperationSources,
    // The v5 duty queue follows original recursive declarations even
    // when a selected base case emits no operation to carry a location.
    recursive_call: Option<Box<OperationSite>>,
    typed_site: std::rc::Rc<std::cell::RefCell<Option<TypedSite>>>,
    instrument_calls: Vec<crate::contract::instrument::InstrumentCall>,
    nominal_qmatch: Option<quantum_match::nominal::Frame>,
    source_context: Option<Arc<crate::interchange::qmatch::ContextSubject>>,
    // Diagnostics only; never consulted by ownership, scope or IR checking.
    tuple_binding_origins: Vec<BTreeMap<String, Option<TupleBindingOrigin>>>,
    access_updates: Vec<BTreeSet<crate::frontend::resolve::locals::BinderKey>>,
    // `effect` classifies the emitted Raw operations. Source eligibility keeps
    // public boundaries independently, even when their bodies inline to less.
    effect: Effect,
    contract_effect: Effect,
    // Origin of the strongest derived effect; diagnostic metadata only.
    effect_source: Option<(String, Span)>,
    depth: usize,
    bindings: super::operations::Bindings,
}

struct PatternBinding<'a, 'c, 'p> {
    lowerer: &'a mut Lowerer<'c, 'p>,
    module: &'a str,
    env: &'a mut Env,
}
impl BindingContext<Pattern> for PatternBinding<'_, '_, '_> {
    type Value = Value;
    type Error = CompileError;

    fn linear(&self, value: &Value) -> bool {
        value.owns_quantum()
    }

    fn matches_shape(&self, value: &Value, arity: usize) -> bool {
        match value {
            Value::Unit => arity == 0,
            Value::Pair(..) => arity == 2,
            Value::Tuple(fields) => arity != 0 && fields.len() == arity,
            _ => false,
        }
    }

    fn consume_fields(&mut self, value: Value) -> Vec<Value> {
        value.into_fields().expect("checked nonempty tuple shape")
    }

    fn bind_name(&mut self, name: &Ident, _span: Span, value: Value) -> Result<(), CompileError> {
        let binder = self.lowerer.compiler.locals().binder(name);
        if self
            .lowerer
            .compiler
            .locals()
            .info(binder)
            .shadowed
            .and_then(|old| self.env.get(self.lowerer.compiler.locals().key(old)))
            .and_then(Binding::as_ref)
            .is_some_and(Value::owns_quantum)
        {
            return Err(self.lowerer.error(
                self.module,
                name.span,
                ErrorCode::Ownership,
                "binding would hide unconsumed quantum ownership",
            ));
        }
        if let Some(origins) = self.lowerer.tuple_binding_origins.last_mut() {
            // Names (including non-tuples) shadow outer diagnostic metadata.
            // No quantum slot/type tree is copied here.
            origins.insert(
                name.text.clone(),
                matches!(&value, Value::Pair(..) | Value::Tuple(_)).then(|| TupleBindingOrigin {
                    module: self.module.to_owned(),
                    span: name.span,
                    name: name.text.clone(),
                }),
            );
        }
        self.lowerer.bind_env(name, Binding::Live(value), self.env);
        Ok(())
    }

    fn wildcard_error(&self, span: Span) -> CompileError {
        self.lowerer.error(
            self.module,
            span,
            ErrorCode::Ownership,
            "wildcard would discard quantum ownership",
        )
    }

    fn duplicate_error(&self, span: Span) -> CompileError {
        self.lowerer.error(
            self.module,
            span,
            ErrorCode::Ownership,
            "duplicate name in a binding pattern",
        )
    }

    fn shape_error(&self, span: Span, arity: usize, value: &Value) -> CompileError {
        let actual = match value {
            Value::Quantum(_, ty) | Value::Enumeration(ty, _) | Value::Record(ty, _) => {
                Cow::Borrowed(ty)
            }
            _ => Cow::Owned(value.ty()),
        };
        let help = if matches!(value, Value::Quantum(..)) {
            "; help: a quantum register is one owner; call `split` to obtain its immediate product fields, then split any nested register separately"
        } else {
            ""
        };
        self.lowerer.error(
            self.module,
            span,
            ErrorCode::TypeMismatch,
            if arity == 0 {
                format!("empty pattern requires ordinary Unit, found `{}`", actual.runtime())
            } else {
                format!("tuple pattern requires a tuple value with the same immediate arity: expected a tuple of {arity} immediate fields, found `{}`{help}", actual.runtime())
            },
        )
    }
}

impl Lowerer<'_, '_> {
    fn circuit_width(&self, module: &str, span: Span, basis: &Ty) -> Result<usize, CompileError> {
        basis.basis_bits().ok_or_else(|| {
            self.error(
                module,
                span,
                ErrorCode::Unsupported,
                "this finite circuit consumer requires typed nominal code-space evidence",
            )
        })
    }

    fn note_nominal(&mut self, ty: &Ty, module: &str, span: Span) -> Result<(), CompileError> {
        let Kind::Nominal(nominal) = &ty.kind else {
            unreachable!("checked nominal constructor")
        };
        if self
            .typed_site
            .borrow()
            .as_ref()
            .is_none_or(|site| site.live_qubits.is_none())
        {
            use crate::frontend::types::nominal::Body;
            let kind = match &nominal.body {
                Body::Record(_) => "record",
                Body::Enum(_) => "enum",
            };
            let origin = &nominal.origin;
            let live = self
                .raw
                .registers
                .values()
                .map(|register| register.wires.len())
                .sum();
            *self.typed_site.borrow_mut() = Some(TypedSite {
                module: module.to_owned(),
                span,
                construct: format!("{kind} `{}::{}`", origin.module, origin.name),
                live_qubits: Some(live),
            });
        }
        let modules = self.nominal_modules.borrow().len();
        self.compiler.charge(
            module,
            span,
            (nominal.origin.module.len() + 1).saturating_mul(modules + 1),
        )?;
        self.nominal_modules
            .borrow_mut()
            .insert(nominal.origin.module.clone());
        Ok(())
    }

    fn bind_env(&mut self, name: &Ident, value: Binding, env: &mut Env) {
        let id = self.compiler.locals().binder(name);
        if let Some(old) = self.compiler.locals().info(id).shadowed {
            let key = self.compiler.locals().key(old);
            // Once the RHS consumes an updated owner, its old binder has
            // nothing to restore. Keep the fresh binding out of that update.
            if matches!(env.remove(key), Some(Binding::Consumed)) {
                if let Some(updates) = self.access_updates.last_mut() {
                    updates.remove(key);
                }
            }
        }
        env.insert(self.compiler.locals().key(id).clone(), value);
    }

    fn add_effect(&mut self, module: &str, span: Span, effect: Effect) {
        if effect > self.contract_effect {
            self.effect_source = Some((module.to_owned(), span));
        }
        self.effect = self.effect.max(effect);
        self.contract_effect = self.contract_effect.max(effect);
    }

    fn add_contract_effect(&mut self, module: &str, span: Span, effect: Effect) {
        if effect > self.contract_effect {
            self.effect_source = Some((module.to_owned(), span));
        }
        self.contract_effect = self.contract_effect.max(effect);
    }

    fn error(
        &self,
        module: &str,
        span: Span,
        code: ErrorCode,
        message: impl Into<String>,
    ) -> CompileError {
        self.compiler.error(module, span, code, message)
    }
    fn token(&mut self) -> TokenId {
        self.raw.token()
    }
    fn wire(&mut self) -> WireId {
        self.raw.wire()
    }
    fn classical(&mut self) -> ClassicalId {
        self.raw.classical()
    }
    fn slot(&mut self) -> Slot {
        self.raw.slot()
    }

    fn register(&mut self, basis: Ty, wires: Vec<WireId>) -> Value {
        let slot = self.raw.register(basis.clone(), wires);
        Value::quantum(slot, basis)
    }

    fn input(
        &mut self,
        ty: &Ty,
        module: &str,
        span: Span,
        quantum: &mut Vec<QuantumPort>,
        classical: &mut Vec<ClassicalId>,
    ) -> Result<Value, CompileError> {
        self.compiler.tick(module, span)?;
        Ok(match &ty.kind {
            Kind::Nominal(nominal) => {
                use crate::frontend::types::nominal::Body;
                self.note_nominal(ty, module, span)?;
                let width = ty
                    .basis_width()
                    .filter(|width| *width <= 6)
                    .ok_or_else(|| {
                        self.error(
                            module,
                            span,
                            ErrorCode::Limit,
                            "ordinary nominal input exceeds the six-bit finite carrier profile",
                        )
                    })? as usize;
                self.compiler.charge_with_identity(
                    module,
                    span,
                    width + 1,
                    Value::nominal_type_work(ty),
                )?;
                match &nominal.body {
                    Body::Enum(_) => {
                        let ids = (0..width).map(|_| self.classical()).collect::<Vec<_>>();
                        classical.extend_from_slice(&ids);
                        Value::Enumeration(ty.clone(), ids)
                    }
                    Body::Record(fields) => {
                        let values = fields
                            .iter()
                            .map(|field| self.input(&field.ty, module, span, quantum, classical))
                            .collect::<Result<_, _>>()?;
                        Value::Record(ty.clone(), values)
                    }
                }
            }
            Kind::Unit => Value::Unit,
            Kind::Bit => {
                let id = self.classical();
                classical.push(id);
                Value::Classical(id)
            }
            Kind::Q(basis) => {
                let width = basis.basis_width().ok_or_else(|| {
                    self.error(
                        module,
                        span,
                        ErrorCode::TypeMismatch,
                        "finite quantum input requires a closed ordinary basis tree",
                    )
                })? as usize;
                let bits = self
                    .compiler
                    .narrow_u8(module, span, width, "Raw input width")?;
                // Both the register and the original Raw input retain their
                // ordered physical axes, including the empty vector at zero.
                self.compiler
                    .charge(module, span, width.saturating_mul(2).saturating_add(3))?;
                let wires = (0..width).map(|_| self.wire()).collect();
                let value = self.register((**basis).clone(), wires);
                let Value::Quantum(slot, _) = &value else {
                    unreachable!()
                };
                let reg = &self.raw.registers[slot];
                quantum.push(QuantumPort {
                    token: reg.token,
                    wires: reg.wires.clone(),
                    shape: BasisShape { bits },
                });
                value
            }
            Kind::Tuple(fields) => Value::tuple(
                fields
                    .iter()
                    .map(|field| self.input(field, module, span, quantum, classical))
                    .collect::<Result<_, _>>()?,
            ),
            Kind::Bits(width) => {
                let width = usize::try_from(*width).map_err(|_| {
                    self.error(
                        module,
                        span,
                        ErrorCode::Limit,
                        "finite word width exceeds usize",
                    )
                })?;
                let compiler = &mut *self.compiler;
                let raw = &mut self.raw;
                Value::input_word(
                    width,
                    classical,
                    |cells| compiler.charge(module, span, cells),
                    || raw.classical(),
                )?
            }
            Kind::Parameter(_) => {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Unsupported,
                    "unresolved Basis parameter in finite input",
                ));
            }
        })
    }

    fn uses_qmatch_v5(&self) -> bool {
        self.nominal_basis_used.is_some()
            || self.compiler.force_typed_root && self.compiler.selected_entry.is_some()
    }

    fn call_user(
        &mut self,
        key: &Key,
        args: Vec<Value>,
        site: Option<CallSite<'_>>,
    ) -> Result<Value, CompileError> {
        let decl = self.compiler.declarations[key];
        let key_name = self
            .compiler
            .source
            .resolution
            .declaration(*key)
            .name
            .clone();
        let (module, span) = site.map_or((key_name.0.as_str(), decl.span), |site| {
            (site.module, site.span)
        });
        if self.compiler.current_instance_owner() != Some(*key) {
            let instance = self.compiler.prepare_instance(
                *key,
                BTreeMap::new(),
                BTreeMap::new(),
                BTreeMap::new(),
                module,
                span,
            )?;
            return self.call_instance(key, args, site, instance, false);
        }
        let depth_limit = if self.compiler.force_typed_root {
            16
        } else {
            MAX_DEPTH
        };
        let expansion_limit = |reason: &str| {
            let resolution = &self.compiler.source.resolution;
            let mut message = format!("{reason} while expanding {}::{}", key_name.0, key_name.1);
            if let Some((owner, call)) = self.compiler.concrete_context.selected_self_call {
                if owner != *key {
                    message.push_str(&format!(
                        " in the recursive call to {}",
                        resolution.path(owner)
                    ));
                }
                self.error(
                    &resolution.declaration(owner).name.0,
                    call,
                    ErrorCode::Limit,
                    message,
                )
            } else {
                self.error(module, span, ErrorCode::Limit, message)
            }
        };
        if self.depth >= depth_limit {
            return Err(expansion_limit(&format!(
                "function expansion exceeds the initial depth limit of {depth_limit}"
            )));
        }
        if self.compiler.force_typed_root {
            crate::frontend::work::charge(
                "selected_calls",
                "calls",
                1024,
                self.compiler.selected_calls,
                1,
            );
            if self.compiler.selected_calls >= 1024 {
                return Err(expansion_limit(
                    "selected ordinary expansion exceeds 1024 calls",
                ));
            }
            self.compiler.selected_calls += 1;
        }
        let caller = self.suspend_caller(self.depth + 1);
        let result = (|| {
            self.nominal_qmatch = quantum_match::nominal::Frame::start(self, *key, &args)?;
            let start = self.raw.operations.len();
            let parked = site.filter(|call| {
                matches!(
                    call.args,
                    CallArguments::Runtime(RuntimeArguments::Values(_))
                ) && self
                    .nominal_qmatch
                    .as_ref()
                    .is_some_and(|frame| frame.has_parked_owners(self.raw.registers.len()))
            });
            let value = self.call_user_inner(key, args, site)?;
            self.finish_source_context(&value)?;
            if let Some(call) = parked {
                if let Some((position, _, _)) = self
                    .source_context
                    .as_ref()
                    .and_then(|body| body.branches.first())
                {
                    let index = start + position.start as usize;
                    if let Some(source) = self.operation_sources.get_mut(&vec![index]) {
                        source.parked_call =
                            Some(Box::new((call.module.to_owned(), call.span, *key)));
                    }
                }
            }
            Ok(value)
        })();
        self.restore_caller(caller);
        result
    }

    fn suspend_caller(&mut self, depth: usize) -> Caller {
        Caller {
            origins: std::mem::take(&mut self.tuple_binding_origins),
            updates: std::mem::take(&mut self.access_updates),
            qmatch: self.nominal_qmatch.take(),
            depth: std::mem::replace(&mut self.depth, depth),
        }
    }

    fn finish_source_context(&mut self, value: &Value) -> Result<(), CompileError> {
        self.source_context = match self.nominal_qmatch.take() {
            Some(frame) => frame.finish(self, value)?,
            None => None,
        };
        Ok(())
    }

    fn restore_caller(&mut self, caller: Caller) {
        self.nominal_qmatch = caller.qmatch;
        self.tuple_binding_origins = caller.origins;
        self.access_updates = caller.updates;
        self.depth = caller.depth;
    }

    fn call_user_inner(
        &mut self,
        key: &Key,
        args: Vec<Value>,
        site: Option<CallSite<'_>>,
    ) -> Result<Value, CompileError> {
        let (mut env, check) = self.prepare_user(key, args, site)?;
        let decl = self.compiler.declarations[key];
        let module = self
            .compiler
            .source
            .resolution
            .declaration(*key)
            .name
            .0
            .clone();
        let result = match &decl.body {
            FnBody::Quantum(body) if self.compiler.has_direct_recursion(*key) => {
                let call = site.map(|site| {
                    Box::new(OperationSite {
                        module: site.module.to_owned(),
                        span: site.span,
                        instance: self.specialization_record(),
                    })
                });
                if self.recursive_call.is_none() {
                    self.recursive_call = call.clone();
                }
                self.recursive_block(*key, &module, body, &mut env)
                    .map(|(value, insertion)| {
                        if let Some(origin) =
                            insertion.and_then(|index| self.operation_sources.get_mut(&vec![index]))
                        {
                            origin.recursive_put = call;
                        }
                        value
                    })
            }
            FnBody::Quantum(body) => self.block(&module, body, &mut env),
            FnBody::Basis(body) if decl.kind == FnKind::Classical => {
                self.classical_expr(&module, body, &mut env)
            }
            _ => unreachable!("complete checked callable declaration"),
        };
        self.finish_user(key, site, env, check, result)
    }

    fn prepare_user(
        &mut self,
        key: &Key,
        args: Vec<Value>,
        site: Option<CallSite<'_>>,
    ) -> Result<(Env, ReturnCheck), CompileError> {
        let decl = self.compiler.declarations[key];
        let key_name = self
            .compiler
            .source
            .resolution
            .declaration(*key)
            .name
            .clone();
        self.compiler.tick(&key_name.0, decl.span)?;
        let declares_access = self.compiler.source.interfaces[key].declares_access;
        if declares_access
            && !matches!(
                site,
                Some(CallSite {
                    args: CallArguments::Runtime(RuntimeArguments::Accesses(_)),
                    ..
                })
            )
        {
            return Err(self.error(
                &key_name.0,
                decl.span,
                ErrorCode::Ownership,
                "a declared access body requires its original marked call",
            ));
        }
        let (params, return_ty) = self.compiler.signature(key)?;
        if decl.kind == FnKind::Meaning {
            return Err(self.error(
                &key_name.0,
                decl.span,
                ErrorCode::TypeMismatch,
                "Meaning declarations are not ordinary runtime callees",
            ));
        }
        let (caller_module, caller_span) = site.map_or((key_name.0.as_str(), decl.span), |site| {
            (site.module, site.span)
        });
        let available = self
            .compiler
            .effect_in_module(caller_module, *key)
            .ok_or_else(|| {
                self.error(
                    caller_module,
                    caller_span,
                    ErrorCode::Effect,
                    "callee has no available source effect",
                )
            })?;
        if args.len() != params.len() {
            let (module, span) = site.map_or((key_name.0.as_str(), decl.span), |site| {
                (site.module, site.span)
            });
            return Err(self.error(
                module,
                span,
                ErrorCode::Arity,
                "function argument count does not match",
            ));
        }
        let mut env = Env::new();
        let mut names = BTreeSet::new();
        for (index, ((param, ty), value)) in decl.params.iter().zip(params).zip(args).enumerate() {
            let (module, span) = site.map_or((key_name.0.as_str(), param.span), |site| {
                (site.module, site.args.span(index))
            });
            self.compiler
                .charge(module, span, value.tree_size().nodes)?;
            self.compiler
                .charge(module, span, value.nominal_copy_work())?;
            if !value.ty().equivalent_by_budgeted(
                &ty,
                &mut |a, b| Ok::<_, CompileError>(a == b),
                &mut |cells| self.compiler.charge(module, span, cells),
            )? {
                let argument = match &param.pattern.kind {
                    PatternKind::Name(name) => format!("argument `{}`", name.text),
                    _ => format!("argument {}", index + 1),
                };
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    format!(
                        "{argument} has the wrong type: expected `{}`, found `{}`",
                        ty.runtime(),
                        value.ty().runtime()
                    ),
                ));
            }
            self.bind(&key_name.0, &param.pattern, value, &mut env, &mut names)?;
        }
        Ok((
            env,
            ReturnCheck {
                return_ty,
                available,
                previous_effect: std::mem::replace(&mut self.effect, Effect::Unitary),
                previous_contract_effect: std::mem::replace(
                    &mut self.contract_effect,
                    Effect::Unitary,
                ),
                previous_effect_source: self.effect_source.take(),
            },
        ))
    }

    fn finish_user(
        &mut self,
        key: &Key,
        site: Option<CallSite<'_>>,
        mut env: Env,
        check: ReturnCheck,
        result: Result<Value, CompileError>,
    ) -> Result<Value, CompileError> {
        let ReturnCheck {
            return_ty,
            available,
            previous_effect,
            previous_contract_effect,
            previous_effect_source,
        } = check;
        let decl = self.compiler.declarations[key];
        let key_name = self
            .compiler
            .source
            .resolution
            .declaration(*key)
            .name
            .clone();
        let declares_access = self.compiler.source.interfaces[key].declares_access;
        let (caller_module, caller_span) = site.map_or((key_name.0.as_str(), decl.span), |site| {
            (site.module, site.span)
        });
        let expanded: Result<_, CompileError> = (|| {
            let value = result?;
            let (result_span, body_span) = match &decl.body {
                FnBody::Quantum(body) => (body.result.span, body.span),
                FnBody::Basis(body) => (body.span, body.span),
                _ => unreachable!("complete checked callable declaration"),
            };
            self.compiler
                .charge(&key_name.0, result_span, value.tree_size().nodes)?;
            self.compiler
                .charge(&key_name.0, result_span, value.nominal_copy_work())?;
            if !value.ty().equivalent_by_budgeted(
                &return_ty,
                &mut |a, b| Ok::<_, CompileError>(a == b),
                &mut |cells| self.compiler.charge(&key_name.0, result_span, cells),
            )? {
                return Err(self.error(
                    &key_name.0,
                    result_span,
                    ErrorCode::TypeMismatch,
                    format!(
                        "result does not match the function return type: expected `{}`, found `{}`",
                        return_ty.runtime(),
                        value.ty().runtime()
                    ),
                ));
            }
            let value = if declares_access {
                let mut owners = Vec::new();
                for parameter in &decl.params {
                    let Some((_, marker)) = parameter.access else {
                        continue;
                    };
                    let PatternKind::Name(name) = &parameter.pattern.kind else {
                        unreachable!("checked access owner binder");
                    };
                    self.compiler
                        .charge(&key_name.0, marker, name.text.len() + 2)?;
                    let locals = self.compiler.locals();
                    let returned = env.remove(locals.key(locals.binder(name)));
                    let Some(Binding::Live(owner @ Value::Quantum(..))) = returned else {
                        return Err(self.error(
                            &key_name.0,
                            marker,
                            ErrorCode::Ownership,
                            "declared access body did not return its original quantum owner",
                        ));
                    };
                    owners.push(owner);
                }
                if owners.len() == 1 {
                    owners.pop().expect("one declared access owner")
                } else {
                    Value::tuple(owners)
                }
            } else {
                value
            };
            let mut pending: Vec<_> = decl.params.iter().rev().map(|p| &p.pattern).collect();
            let mut parameter_names = Vec::new();
            while let Some(pattern) = pending.pop() {
                match &pattern.kind {
                    PatternKind::Name(name) => parameter_names.push(name),
                    PatternKind::Tuple(fields) => pending.extend(fields.iter().rev()),
                    PatternKind::Wildcard => {}
                }
            }
            self.no_owned_bindings(&key_name.0, body_span, &env, parameter_names)?;
            let inferred = self.effect;
            let contract_effect = self.contract_effect;
            if crate::frontend::effects::FunctionEffect::checked(decl.kind, contract_effect)
                .is_none()
            {
                let (module, span) = self
                    .effect_source
                    .as_ref()
                    .map_or((key_name.0.as_str(), decl.span), |(module, span)| {
                        (module.as_str(), *span)
                    });
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Effect,
                    crate::frontend::effects::assertion_error(
                        &decl.name.text,
                        decl.kind,
                        contract_effect,
                    ),
                ));
            }
            let source_fact = self.compiler.source.effects[key];
            if inferred > source_fact.inferred() || contract_effect > source_fact.inferred() {
                return Err(self.error(
                    &key_name.0,
                    result_span,
                    ErrorCode::Effect,
                    "concrete expansion exceeds the complete checked source effect",
                ));
            }
            Ok((value, inferred))
        })();
        // A refused callee cannot leave its private effect context in the
        // suspended caller. Raw owners, fresh IDs and consumed work still
        // belong to the complete expansion and are never rolled back here.
        self.effect = previous_effect;
        self.contract_effect = previous_contract_effect;
        self.effect_source = previous_effect_source;
        let (value, inferred) = expanded?;
        self.add_effect(caller_module, caller_span, inferred);
        self.add_contract_effect(caller_module, caller_span, available);
        Ok(value)
    }

    fn no_owned_bindings<'b>(
        &self,
        module: &str,
        fallback: Span,
        env: &Env,
        bindings: impl IntoIterator<Item = &'b Ident>,
    ) -> Result<(), CompileError> {
        if let Some((name, _)) = env
            .iter()
            .find(|(_, value)| value.as_ref().is_some_and(Value::owns_quantum))
        {
            let span = bindings
                .into_iter()
                .find(|binding| binding.text == name.name)
                .map_or(fallback, |binding| binding.span);
            Err(self.error(
                module,
                span,
                ErrorCode::Ownership,
                format!("quantum ownership `{name}` was not returned or explicitly consumed"),
            ))
        } else {
            Ok(())
        }
    }

    fn block(&mut self, module: &str, block: &Block, env: &mut Env) -> Result<Value, CompileError> {
        self.enter_block();
        let result = self.block_inner(module, block, env);
        self.leave_block(result.is_ok());
        result
    }

    fn enter_block(&mut self) {
        self.tuple_binding_origins.push(BTreeMap::new());
        self.access_updates.push(BTreeSet::new());
    }

    fn leave_block(&mut self, success: bool) {
        self.tuple_binding_origins.pop();
        let updates = self.access_updates.pop().expect("block updates");
        if success {
            if let Some(parent) = self.access_updates.last_mut() {
                parent.extend(updates);
            }
        }
    }

    fn block_inner(
        &mut self,
        module: &str,
        block: &Block,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        self.compiler
            .charge(module, block.span, env_size(env).saturating_mul(2))?;
        let entry = env.clone();
        let mut local = env.clone();
        for stmt in &block.statements {
            self.compiler.tick(module, stmt.span)?;
            match &stmt.kind {
                StmtKind::StaticLet { name, value } => {
                    self.static_binding(module, name, value)?;
                }
                StmtKind::MutableLet { .. } | StmtKind::Assign { .. } => {
                    return Err(self.error(
                        module,
                        stmt.span,
                        ErrorCode::Unsupported,
                        "mutable bindings and place assignment cannot be lowered",
                    ));
                }
                StmtKind::Let { pattern, value } => {
                    let value = self.expr(module, value, &mut local)?;
                    let mut names = BTreeSet::new();
                    self.bind(module, pattern, value, &mut local, &mut names)?;
                }
                StmtKind::Expr(expr) => {
                    let value = self.expr(module, expr, &mut local)?;
                    if value.owns_quantum() {
                        return Err(self.error(
                            module,
                            stmt.span,
                            ErrorCode::Ownership,
                            "expression statement would discard quantum ownership",
                        ));
                    }
                }
            }
        }
        let result = self.expr(module, &block.result, &mut local)?;
        *env = self.close_block(module, block, entry, &local)?;
        Ok(result)
    }

    fn close_block(
        &mut self,
        module: &str,
        block: &Block,
        mut entry: Env,
        local: &Env,
    ) -> Result<Env, CompileError> {
        if !self
            .access_updates
            .last()
            .expect("block updates")
            .is_empty()
        {
            self.compiler.charge(module, block.span, env_size(&entry))?;
        }
        self.compiler.charge_snapshot(
            module,
            block.span,
            total_size(
                entry
                    .values()
                    .chain(local.values())
                    .filter_map(Binding::as_ref)
                    .map(Value::nominal_equality_work),
            ),
        )?;
        scope::close_scope_with_updates(&mut entry, local, self.access_updates.last().expect("block updates")).map_err(|name| {
            let span = self.compiler.locals().info(name.id).span;
            self.error(module, span, ErrorCode::Ownership, format!("local quantum ownership `{name}` escapes neither through the result nor an explicit discard"))
        })?;
        Ok(entry)
    }

    fn bind(
        &mut self,
        module: &str,
        pattern: &Pattern,
        value: Value,
        env: &mut Env,
        names: &mut BTreeSet<String>,
    ) -> Result<(), CompileError> {
        self.compiler
            .charge_snapshot(module, pattern.span, value.nominal_equality_work())?;
        pattern::bind(
            pattern,
            value,
            names,
            &mut PatternBinding {
                lowerer: self,
                module,
                env,
            },
        )
    }

    // Canonical direct power and inverse share the existing finite transform
    // path. A zero count still checks the real body before repeating its steps.
    fn named_transform(
        &mut self,
        module: &str,
        span: Span,
        function: &Ident,
        count: Option<u16>,
        input: &Expr,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        let value = self.expr(module, input, env)?;
        if count.is_none() {
            let op = if let Some(op) = self.retained_bound_operation(module, function)? {
                Some(op)
            } else {
                match self.compiler.resolve(module, function)? {
                    Callee::User(key) => {
                        let (params, result) = self.compiler.signature(&key)?;
                        if crate::frontend::types::UnaryInterface::new(&params, &result)
                            .is_some_and(|ports| ports.input != ports.output)
                        {
                            Some(self.compiler.provider(module, function, None)?)
                        } else {
                            // Endomorphic named calls retain their existing
                            // shared contract steps, including nested evidence.
                            // Wrapping them in a new provider would change that
                            // identity across power, inverse and control.
                            None
                        }
                    }
                    Callee::Primitive(_) => None,
                }
            };
            if let Some(op) = op {
                return self.apply_operation(module, span, input.span, &op, value, Access::Adjoint);
            }
        }
        let slot = self.quantum(module, input.span, &value, false)?;
        let basis = self.raw.registers[&slot].basis.clone();
        let access = if count.is_none() {
            Access::Adjoint
        } else {
            Access::Apply
        };
        // Zero copies still check the body, but only the input contributes to
        // the selected schedule.
        let input_sites =
            (count == Some(0)).then(|| std::mem::take(&mut self.compiler.schedule_sites));
        let operation = self.operation_steps(module, function, &basis, env, access, input.span)?;
        let is_operation = operation.is_some();
        let mut steps = match operation {
            Some(steps) => steps,
            None => self.static_steps(module, function, &basis, env, input.span)?,
        };
        let cost = total_size(steps.iter().map(super::circuit::size));
        let mut expected = self.target_meaning(module, function, &basis)?;
        match count {
            None => {
                self.compiler.charge(module, span, cost)?;
                if !is_operation {
                    super::circuit::invert(&mut steps);
                }
                expected = expected
                    .map(|m| m.adjoint(&mut self.compiler.exact_work))
                    .transpose()
                    .map_err(|e| self.compiler.op_error(module, span, e.into()))?;
            }
            Some(count) => {
                self.compiler.charge(
                    module,
                    span,
                    cost.saturating_add(1).saturating_mul(usize::from(count)),
                )?;
                if is_operation
                    && steps.len().saturating_mul(usize::from(count))
                        > crate::contract::MAX_CONTRACT_STEPS
                {
                    return Err(self.error(
                        module,
                        span,
                        ErrorCode::Limit,
                        "operation repetition exceeds 1024 steps",
                    ));
                }
                // Bind one body to its independently extracted meaning.
                // Validate serial copies structurally, without constructing U^n.
                self.check_transformed(module, span, &basis, &steps, expected.as_ref())?;
                let body = steps;
                steps = (0..count).flat_map(|_| body.iter().cloned()).collect();
                transforms::check_repeated_steps(&body, &steps, count)
                    .map_err(|e| self.compiler.op_error(module, span, e))?;
                expected = None;
            }
        }
        self.check_transformed(module, span, &basis, &steps, expected.as_ref())?;
        if let Some(sites) = input_sites {
            self.compiler.schedule_sites = sites;
        }
        let start = self.raw.operations.len();
        self.apply_circuit(slot, steps);
        if !is_operation {
            quantum_match::nominal::record_named_transform(
                self, module, span, start, function, &basis, count,
            )?;
        }
        Ok(value)
    }

    fn exclusive_call(
        &mut self,
        module: &str,
        arguments: &[AccessArgument],
        env: &mut Env,
        source: &Expr,
    ) -> Result<Value, CompileError> {
        let ordinary = arguments.iter().find(|arg| arg.access().is_none());
        if let Some(ordinary) = ordinary {
            if !self.uses_qmatch_v5() || self.nominal_qmatch.is_none() {
                return Err(self.error(
                    module,
                    ordinary.value.span,
                    ErrorCode::Unsupported,
                    "mixed quantum access requires the original source-body checker",
                ));
            }
            self.nominal_qmatch
                .as_mut()
                .expect("original access context")
                .require_mixed_access_replay();
        }
        let (values, places) = self.prepare_places(module, arguments, env)?;
        let returned = self.checked_access_action(module, source, values, env)?;
        self.restore_places(module, places, returned, env)?;
        let ExprKind::AccessCall { callee, .. } = &source.kind else {
            unreachable!("original access call")
        };
        self.compiler.charge(module, callee.span, 1)?;
        if ordinary.is_some() || self.compiler.declares_access_target(callee) {
            self.compiler
                .charge(module, source.span, arguments.len() + 1)?;
            if arguments
                .iter()
                .any(|argument| argument.access() == Some(QuantumAccess::Ctrl))
                && self.compiler.current_instance_owner().is_some_and(|owner| {
                    self.compiler.declarations[&owner].static_params.is_empty()
                })
            {
                self.compiler
                    .charge(module, callee.span, module.len() + 4)?;
                self.nominal_qmatch
                    .as_mut()
                    .expect("original access control context")
                    .retain_mixed_control_call(module, callee.span.start);
            }
        }
        Ok(Value::Unit)
    }

    fn checked_access_action(
        &mut self,
        module: &str,
        source: &Expr,
        values: Vec<Value>,
        env: &mut Env,
    ) -> Result<Vec<Value>, CompileError> {
        let ExprKind::AccessCall {
            callee,
            static_args,
            args: arguments,
        } = &source.kind
        else {
            unreachable!("access action from its original expression");
        };
        let span = source.span;
        if arguments.len() != values.len() {
            return Err(self.error(
                module,
                span,
                ErrorCode::Arity,
                "prepared access arguments differ from the original call arity",
            ));
        }
        let mut owners = Vec::new();
        let control = arguments
            .iter()
            .any(|arg| arg.access() == Some(QuantumAccess::Ctrl));
        let mut ports = Vec::new();
        let mut signatures = Vec::new();
        let mut axes = Vec::new();
        let mut offset = 0;
        for (argument, value) in arguments.iter().zip(&values) {
            let Some(mode) = argument.access() else {
                if !matches!(value, Value::Unit)
                    && (control || !matches!(value, Value::Classical(_)))
                {
                    return Err(self.error(
                        module,
                        argument.value.span,
                        ErrorCode::TypeMismatch,
                        "ordinary access argument differs from its checked interface",
                    ));
                }
                continue;
            };
            if control {
                let Value::Quantum(slot, _) = value else {
                    unreachable!("prepared access owner");
                };
                let register = &self.raw.registers[slot];
                self.compiler
                    .charge(module, argument.value.span, register.size())?;
                signatures.push(super::operations::contract_basis(&register.basis));
                ports.push(QuantumPort {
                    token: register.token,
                    wires: register.wires.clone(),
                    shape: BasisShape {
                        bits: register.wires.len() as u8,
                    },
                });
                if mode == QuantumAccess::Ctrl {
                    axes.extend(offset..offset + register.wires.len());
                }
                offset += register.wires.len();
            }
            owners.push(value.ty());
        }
        let first = self.raw.operations.len();
        if control && self.bound_operation(callee).is_none() {
            if let Callee::User(key) = self.compiler.resolve(module, callee)? {
                if self.compiler.effect_in_module(module, key) != Some(Effect::Unitary) {
                    return Err(self.error(
                        module,
                        callee.span,
                        ErrorCode::Effect,
                        "control access requires an available Unitary source effect",
                    ));
                }
            }
        }
        let result = self.runtime_call(module, callee, static_args, env, source, Some(values))?;
        let returned = if owners.len() == 1 {
            vec![result]
        } else {
            result.into_fields().ok_or_else(|| {
                self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "exclusive call must return the same ordered owner partition",
                )
            })?
        };
        if returned.len() != owners.len()
            || returned
                .iter()
                .zip(&owners)
                .any(|(value, ty)| !matches!(value, Value::Quantum(..)) || value.ty() != *ty)
        {
            return Err(self.error(
                module,
                span,
                ErrorCode::TypeMismatch,
                "exclusive call must return the same exact ordered Q<A> interface",
            ));
        }
        if control {
            self.compiler.charge(
                module,
                span,
                self.raw.operations.len() - first + returned.len(),
            )?;
            let outputs = returned
                .iter()
                .map(|value| {
                    let Value::Quantum(slot, _) = value else {
                        unreachable!("exact returned owner interface checked above");
                    };
                    self.raw.registers[slot].token
                })
                .collect();
            // Check the actual emitted call interval with the original ordered
            // ports. A declared Unitary effect is not sector evidence.
            let call = RawProgram {
                quantum_inputs: ports,
                classical_inputs: vec![],
                operations: self.raw.operations[first..].to_vec(),
                quantum_outputs: outputs,
                classical_outputs: vec![],
                declared_effect: Effect::Unitary,
            };
            if let Err(failure) = self.compiler.kernel.check_control_owners(
                &call,
                &signatures,
                &axes,
                &mut self.compiler.exact_work,
            ) {
                self.compiler.charge(
                    module,
                    span,
                    failure.code.len()
                        + failure.message.len()
                        + failure.json_pointer.len()
                        + crate::frontend::diagnostic::CONTROL_ACCESS_EXPLANATION.len()
                        + 16,
                )?;
                let code = match failure.code {
                    "contract" => ErrorCode::Contract,
                    "limit" => ErrorCode::Limit,
                    "io" | "kernel" => ErrorCode::Project,
                    _ => ErrorCode::InvalidIr,
                };
                return Err(self.error(
                    module,
                    span,
                    code,
                    format!(
                        "{failure}; {}",
                        crate::frontend::diagnostic::CONTROL_ACCESS_EXPLANATION
                    ),
                ));
            }
        }
        Ok(returned)
    }

    fn original_runtime_call(
        &mut self,
        module: &str,
        expression: &Expr,
        callee: &Ident,
        static_arguments: &[StaticOp],
        runtime_arguments: RuntimeArguments<'_>,
        target: Key,
    ) -> Result<crate::frontend::resolve::locals::UseSiteId, CompileError> {
        let span = expression.span;
        let mut work = self.compiler.work;
        let result = (|| {
            macro_rules! refuse {
                ($message:literal) => {{
                    self.compiler.charge_at(
                        &mut work,
                        module,
                        span,
                        $message.len().saturating_add(1),
                    )?;
                    return Err(self.compiler.error(
                        module,
                        span,
                        ErrorCode::TypeMismatch,
                        $message,
                    ));
                }};
            }
            self.compiler.charge_at(&mut work, module, span, 6)?;
            let lookup = self.compiler.locals();
            let Some(node) = lookup.try_node_id_expr(expression) else {
                refuse!("runtime call is not an original source occurrence");
            };
            self.compiler.charge_at(&mut work, module, span, 1)?;
            let Some(owner) = self
                .compiler
                .source
                .resolution
                .try_declaration(node.definition())
            else {
                refuse!("runtime call lacks its original source owner");
            };
            self.compiler.charge_at(
                &mut work,
                module,
                span,
                owner
                    .name
                    .0
                    .len()
                    .saturating_add(module.len())
                    .saturating_add(1),
            )?;
            if owner.name.0 != module {
                refuse!("runtime call lacks its original source module");
            }
            let checked = super::calls::CheckedCall::original(
                &self.compiler.source,
                &lookup,
                super::calls::OriginalCall {
                    owner: node.definition(),
                    module: owner.module,
                    expression,
                    callee,
                    static_arguments,
                    runtime_arguments,
                },
                &mut |at, cells| self.compiler.charge_at(&mut work, module, at, cells),
                &|at, code, message| self.compiler.error(module, at, code, message),
            )?;
            self.compiler.charge_at(&mut work, module, span, 1)?;
            if checked.plan().target != target {
                refuse!("runtime callee differs from its original call plan target");
            }
            Ok(checked.plan().callee.site)
        })();
        self.compiler.work = work;
        result
    }

    fn runtime_instance(
        &mut self,
        module: &str,
        source: &Expr,
        callee: &Ident,
        static_args: &[StaticOp],
        args: RuntimeArguments<'_>,
        key: Key,
    ) -> Result<Arc<ClosedInstance>, CompileError> {
        let span = source.span;
        let declares_access = self.compiler.source.interfaces[&key].declares_access;
        if declares_access {
            if !self.uses_qmatch_v5() || self.nominal_qmatch.is_none() {
                return Err(self.error(
                    module,
                    callee.span,
                    ErrorCode::Unsupported,
                    "declared access requires the original source-body checker",
                ));
            }
            self.nominal_qmatch
                .as_mut()
                .expect("original access context")
                .require_mixed_access_replay();
        }
        let original =
            self.original_runtime_call(module, source, callee, static_args, args, key)?;
        self.compiler.charge(
            module,
            span,
            self.compiler.source.static_calls[&original].arguments.len() + 1,
        )?;
        let plan = &self.compiler.source.static_calls[&original];
        let cost = plan.arguments.iter().fold(2usize, |cells, actual| {
            cells.saturating_add(actual.formal.name.len() + 2)
        });
        self.compiler.charge(module, span, cost)?;
        let plan = &self.compiler.source.static_calls[&original];
        let actuals = plan.arguments.clone();
        let environment = Arc::clone(&plan.environment);
        let instance = self.compiler.bind_runtime_source_instance(
            key,
            &actuals,
            &environment,
            &self.bindings,
            module,
            span,
        )?;
        Ok(instance)
    }

    fn runtime_call(
        &mut self,
        module: &str,
        callee: &Ident,
        static_args: &[StaticOp],
        env: &mut Env,
        source: &Expr,
        prepared: Option<Vec<Value>>,
    ) -> Result<Value, CompileError> {
        let span = source.span;
        let args = match &source.kind {
            ExprKind::Call { args, .. } => RuntimeArguments::Values(args),
            ExprKind::AccessCall { args, .. } => RuntimeArguments::Accesses(args),
            _ => unreachable!("runtime call from its original expression"),
        };
        // Keep legacy ordinary-call resolution and diagnostics. New
        // static calls resolve descriptions after runtime arguments.
        let legacy_target = if static_args.is_empty() && self.bound_operation(callee).is_none() {
            if self
                .compiler
                .locals()
                .local_key(callee)
                .is_some_and(|key| env.contains_key(key))
            {
                return Err(self.error(
                    module,
                    callee.span,
                    ErrorCode::TypeMismatch,
                    "a local value is not callable",
                ));
            }
            Some(self.compiler.resolve(module, callee)?)
        } else {
            None
        };
        let values = if let Some(values) = prepared {
            values
        } else {
            args.iter()
                .map(|arg| self.expr(module, arg, env))
                .collect::<Result<Vec<_>, _>>()?
        };
        self.static_name(module, callee, env)?;
        if self.bound_operation(callee).is_some() {
            if !static_args.is_empty() || values.len() != 1 {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Arity,
                    "operation application requires one quantum argument",
                ));
            }
            let value = values.into_iter().next().expect("one argument");
            let op = self
                .retained_bound_operation(module, callee)?
                .expect("bound operation");
            let operand_span = args.first().map_or(span, |argument| argument.span);
            return self.apply_operation(module, span, operand_span, &op, value, Access::Apply);
        }
        let site = CallSite {
            module,
            span,
            args: CallArguments::Runtime(args),
        };
        match legacy_target
            .map(Ok)
            .unwrap_or_else(|| self.compiler.resolve(module, callee))?
        {
            Callee::User(key) => {
                let instance =
                    self.runtime_instance(module, source, callee, static_args, args, key)?;
                let declares_access = self.compiler.source.interfaces[&key].declares_access;
                let start = self.raw.operations.len();
                // The native original-body receipt retains this declared
                // specialization at the written marked call.
                let static_record = instance
                    .record
                    .filter(|_| declares_access || !instance.operations.is_empty());
                self.source_context = None;
                let replay_mixed_control = self.uses_qmatch_v5()
                    && self.nominal_qmatch.is_some()
                    && !self.compiler.in_inactive_region();
                let value =
                    self.call_instance(&key, values, Some(site), instance, replay_mixed_control)?;
                let context = self.source_context.take();
                quantum_match::nominal::record_named(
                    self,
                    module,
                    callee,
                    start,
                    context,
                    static_record,
                )?;
                Ok(value)
            }
            Callee::Primitive(primitive) => {
                if !matches!(
                    primitive,
                    PrimitiveId::H | PrimitiveId::Phase | PrimitiveId::GlobalPhaseEighth
                ) {
                    if let Some(frame) = &mut self.nominal_qmatch {
                        frame.record_event_outside_static_profile();
                    }
                }
                if matches!(
                    primitive,
                    PrimitiveId::TakeBit
                        | PrimitiveId::PutBit
                        | PrimitiveId::EmptyBits
                        | PrimitiveId::PrependBit
                ) {
                    self.prefer_runtime_root();
                }
                if !static_args.is_empty() {
                    return self.primitive_static_with_source(
                        module, source, callee, primitive, values, args,
                    );
                }
                let start = self.raw.operations.len();
                let value = self.primitive_with_source(module, span, primitive, values, args)?;
                quantum_match::nominal::record_primitive(self, module, callee, start)?;
                Ok(value)
            }
        }
    }

    fn expr(&mut self, module: &str, expr: &Expr, env: &mut Env) -> Result<Value, CompileError> {
        let first_operation = self.begin_expr(module, expr)?;
        let result = self.expr_inner(module, expr, env);
        self.depth -= 1;
        self.finish_expr(module, expr, first_operation, result?)
    }

    fn begin_expr(&mut self, module: &str, expr: &Expr) -> Result<usize, CompileError> {
        self.compiler.tick(module, expr.span)?;
        if self.depth >= MAX_DEPTH {
            return Err(self.error(
                module,
                expr.span,
                ErrorCode::Limit,
                "expression expansion exceeds the initial depth limit",
            ));
        }
        self.depth += 1;
        Ok(self.raw.operations.len())
    }

    fn finish_expr(
        &mut self,
        module: &str,
        expr: &Expr,
        first_operation: usize,
        value: Value,
    ) -> Result<Value, CompileError> {
        self.record_operation_sources(module, expr.span, first_operation);
        if self.typed_site.borrow().is_none() {
            let construct = match &expr.kind {
                ExprKind::Workspace(scope) if scope.dirty.is_some() => Some("dirty workspace"),
                ExprKind::Workspace(_) => Some("clean workspace"),
                ExprKind::WithComputed { .. } | ExprKind::CertifiedComputed { .. } => {
                    Some("with_computed")
                }
                ExprKind::QuantumIf { .. } => Some("qif"),
                ExprKind::QuantumMatch(_) => Some("qmatch"),
                _ => None,
            };
            if let Some(construct) = construct {
                *self.typed_site.borrow_mut() = Some(TypedSite {
                    module: module.to_owned(),
                    span: expr.span,
                    construct: construct.to_owned(),
                    live_qubits: None,
                });
            }
        }
        // Values entering an environment are bounded before they can be reused.
        // Constructors combine only previously checked children, so even an
        // over-limit temporary adds at most one layer before being rejected.
        self.compiler
            .check_tree(module, expr.span, value.tree_size())?;
        Ok(value)
    }

    // A regular named scope rechecks the literal operations on its argument
    // ports. Unlike an exclusive access, it has no caller-port projection.
    // Reject only a recorded by-value call with a real branch in a v5 body.
    fn check_parked_branch_profile(&self, raw: &RawProgram) -> Result<(), CompileError> {
        let Some((branch, (module, span, key))) =
            raw.operations.iter().enumerate().find_map(|(index, op)| {
                if !matches!(op, RawOp::ClassicalBranch { .. }) {
                    return None;
                }
                let source = self.operation_sources.get(&vec![index])?;
                Some((&source.site, source.parked_call.as_deref()?))
            })
        else {
            return Ok(());
        };
        let site = self.typed_site.borrow();
        let Some(site) = site.as_ref() else {
            return Ok(());
        };
        let location = |owner: &str, span| {
            let source = self
                .compiler
                .originals
                .module(owner)
                .expect("original expression");
            let (line, column) = coordinates(source.source, span).expect("source span");
            format!("{owner}:{line}:{column}")
        };
        let caller = self.compiler.source.resolution.path(*key);
        Err(self.error(module, *span, ErrorCode::Unsupported, format!(
            "call to {caller} with an unrelated live quantum owner. Its runtime branch (if or match) at {} merges caller ports that the original-body check for {} at {} cannot replay inside this call. When independent, create the unrelated owner after the call or bind the arguments and inline the branch",
            location(&branch.module, branch.span), site.construct, location(&site.module, site.span)
        )))
    }

    // The native source queue requires acyclic coverage from this root.
    // Keep the more specific selected register insertion message when possible.
    fn check_recursive_compute_profile(&self, raw: &RawProgram) -> Result<(), CompileError> {
        let insertion = self
            .operation_sources
            .values()
            .find_map(|s| s.recursive_put.as_deref());
        let Some(call) = insertion.or(self.recursive_call.as_deref()) else {
            return Ok(());
        };
        let Some(scope) = raw.operations.iter().enumerate().find_map(|(index, op)| {
            if !matches!(op, RawOp::StructuralCompute { .. }) {
                return None;
            }
            self.operation_sources.get(&vec![index]).map(|s| &s.site)
        }) else {
            return Ok(());
        };
        let label = call
            .instance
            .map(|record| self.compiler.specialization_label(record))
            .unwrap_or_else(|| Arc::from("a generic function"));
        let original = self
            .compiler
            .originals
            .module(&scope.module)
            .expect("computed source");
        let (line, column) = coordinates(original.source, scope.span).expect("computed expression");
        let reason = if insertion.is_some() {
            " uses put_bit in an if static arm"
        } else {
            ""
        };
        Err(self.error(&call.module, call.span, ErrorCode::Unsupported, format!(
            "recursive call to {label}{reason}. The original-body check required by with_computed at {}:{line}:{column} cannot replay a recursive declaration, even at its base case. For an iterative layer, use qfor static",
            scope.module
        )))
    }

    fn specialization_record(&self) -> Option<usize> {
        self.compiler
            .concrete_context
            .current
            .as_ref()
            .and_then(|i| i.record)
    }

    fn record_operation_sources(&mut self, module: &str, span: Span, first_operation: usize) {
        // Nested expressions/callees already supplied more precise positions.
        // Fill only the operations emitted directly by this expression.
        let instance = self.specialization_record();
        for index in first_operation..self.raw.operations.len() {
            self.operation_sources
                .entry(vec![index])
                .or_insert_with(|| OperationSource {
                    site: OperationSite {
                        module: module.to_owned(),
                        span,
                        instance,
                    },
                    library_call: self.compiler.concrete_context.project_library_call.clone(),
                    circuit: None,
                    recursive_put: None,
                    parked_call: None,
                });
        }
    }

    fn prefer_runtime_root(&mut self) {
        if let Some(frame) = &mut self.nominal_qmatch {
            frame.prefer_runtime_root();
        }
    }

    fn expr_inner(
        &mut self,
        module: &str,
        expr: &Expr,
        env: &mut Env,
    ) -> Result<Value, CompileError> {
        // These original forms are handled by the typed runtime root.
        if matches!(
            expr.kind,
            ExprKind::Match(_)
                | ExprKind::AccessCall { .. }
                | ExprKind::ApplyContract { .. }
                | ExprKind::StaticFold { .. }
                | ExprKind::WithComputed { .. }
                | ExprKind::CertifiedComputed { .. }
                | ExprKind::Workspace(_)
        ) {
            self.prefer_runtime_root();
        }
        match &expr.kind {
            ExprKind::Workspace(workspace) => self.workspace(module, expr.span, workspace, env),
            ExprKind::Variant(value) => self.variant_value(module, expr.span, value),
            ExprKind::Match(selection) => {
                let scrutinee = self.expr(module, &selection.scrutinee, env)?;
                self.match_value(
                    module,
                    expr.span,
                    scrutinee,
                    &selection.arms,
                    env,
                    |lower, module, body, env| lower.block(module, body, env),
                )
            }
            ExprKind::Record(record) => self.record_value(
                module,
                expr.span,
                record,
                env,
                |lower, module, value, env| lower.expr(module, value, env),
            ),
            ExprKind::Field { receiver, field } => {
                let receiver = self.expr(module, receiver, env)?;
                self.record_field(module, field, receiver)
            }
            ExprKind::UnsupportedClosure(_) => Err(self.error(
                module,
                expr.span,
                ErrorCode::Unsupported,
                "runtime closure values are unsupported",
            )),
            ExprKind::StaticIf { .. } => self.static_branch(module, expr, env),
            ExprKind::StaticFold { .. } => self.static_fold(module, expr, env),
            ExprKind::Controlled { operation, args } => {
                if args.len() == 2 {
                    if let Some(value) = self.runtime_transform(
                        module,
                        expr,
                        operation,
                        &args[1],
                        env,
                        Access::Controlled,
                    )? {
                        return Ok(value);
                    }
                }
                self.controlled_application(module, expr.span, operation, args, env)
            }
            ExprKind::ApplyContract {
                implementation,
                specification,
                input,
            } => {
                let value = self.expr(module, input, env)?;
                self.apply_function_contract(
                    module,
                    expr.span,
                    implementation,
                    specification,
                    value,
                    env,
                )
            }
            ExprKind::ApplyStatic { operation, input } => {
                if let Some(value) =
                    self.runtime_transform(module, expr, operation, input, env, Access::Apply)?
                {
                    return Ok(value);
                }
                if let Some((function, count, count_span)) = named_literal_repetition(operation) {
                    let count = u16::try_from(count)
                        .ok()
                        .filter(|count| *count <= 4096)
                        .ok_or_else(|| {
                            self.error(
                                module,
                                count_span,
                                ErrorCode::Limit,
                                "static repetition exceeds the 4096-count limit",
                            )
                        })?;
                    return self.named_transform(
                        module,
                        expr.span,
                        function,
                        Some(count),
                        input,
                        env,
                    );
                }
                let value = self.expr(module, input, env)?;
                let op = self.operation(module, operation, env)?;
                self.apply_operation(module, expr.span, input.span, &op, value, Access::Apply)
            }
            ExprKind::Adjoint { operation, input } => {
                if let Some(value) =
                    self.runtime_transform(module, expr, operation, input, env, Access::Adjoint)?
                {
                    return Ok(value);
                }
                if let StaticOpKind::Name(function) = &operation.kind {
                    self.named_transform(module, expr.span, function, None, input, env)
                } else {
                    self.constructed_inverse(module, expr.span, operation, input, env)
                }
            }
            ExprKind::RepeatStatic { input, .. } => {
                let function = match &expr.kind {
                    ExprKind::RepeatStatic { function, .. } => function,
                    _ => {
                        return Err(self.error(
                            module,
                            expr.span,
                            ErrorCode::Unsupported,
                            "finite adjoint requires a function name",
                        ));
                    }
                };
                let count = match expr.kind {
                    ExprKind::RepeatStatic { count, .. } => Some(count),
                    _ => None,
                };
                self.named_transform(module, expr.span, function, count, input, env)
            }
            ExprKind::QuantumMatch(selection) => {
                self.quantum_match(module, expr.span, selection, env)
            }
            ExprKind::QuantumIf {
                control,
                target,
                zero,
                one,
            } => self.quantum_if(module, expr.span, control, target, [zero, one], env),
            ExprKind::Unit => Ok(Value::Unit),
            ExprKind::Bit(_) | ExprKind::Not(_) | ExprKind::And(..) | ExprKind::Xor(..) => {
                use crate::frontend::ordinary::Boolean;
                let (operation, operands): (_, Vec<&Expr>) = match &expr.kind {
                    ExprKind::Bit(value) => (Boolean::Constant(*value), vec![]),
                    ExprKind::Not(input) => (Boolean::Not, vec![input]),
                    ExprKind::And(left, right) => (Boolean::And, vec![left, right]),
                    ExprKind::Xor(left, right) => (Boolean::Xor, vec![left, right]),
                    _ => unreachable!("matched Boolean source expression"),
                };
                self.boolean(
                    module,
                    expr.span,
                    operation,
                    operands.into_iter(),
                    env,
                    |lowerer, operand, env| lowerer.expr(module, operand, env),
                )
            }
            ExprKind::Name(name) => self.read_name(module, name, env),
            ExprKind::Tuple(fields) => Ok(Value::tuple(
                fields
                    .iter()
                    .map(|field| self.expr(module, field, env))
                    .collect::<Result<_, _>>()?,
            )),
            ExprKind::Call {
                callee,
                static_args,
                ..
            } => self.runtime_call(module, callee, static_args, env, expr, None),
            ExprKind::AccessCall { args, .. } => self.exclusive_call(module, args, env, expr),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let value = self.expr(module, condition, env)?;
                let Value::Classical(condition) = value else {
                    return Err(self.error(
                        module,
                        expr.span,
                        ErrorCode::TypeMismatch,
                        format!(
                            "if requires a Bit condition: expected `Bit`, found `{}`",
                            value.ty().runtime()
                        ),
                    ));
                };
                self.branch(module, expr.span, condition, then_branch, else_branch, env)
            }
            ExprKind::CoherentLift {
                binder,
                input,
                basis,
            } => {
                let input = self.expr(module, input, env)?;
                self.lift(module, expr.span, binder, input, basis)
            }
            ExprKind::WithComputed {
                source,
                function,
                static_args,
                binder,
                body,
            } => {
                let source = self.expr(module, source, env)?;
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
                        "with_computed requires a classical function name",
                    ));
                }
                let owner = self.compiler.checking;
                let before = self.compiler.exact_work.remaining();
                let result = self.computed(
                    module,
                    expr.span,
                    source,
                    function,
                    static_args,
                    binder,
                    body,
                    env,
                    expr,
                );
                self.compiler.record_computed_work(owner, expr.span, before);
                result
            }
            ExprKind::CertifiedComputed {
                source,
                function,
                static_args,
                logical,
                data_binder,
                ancilla_binder,
                body,
            } => {
                let source = self.expr(module, source, env)?;
                let owner = self.compiler.checking;
                let before = self.compiler.exact_work.remaining();
                let result = self.certified_computed(
                    module,
                    expr.span,
                    source,
                    function,
                    static_args,
                    logical,
                    data_binder,
                    ancilla_binder,
                    body,
                    env,
                );
                self.compiler.record_computed_work(owner, expr.span, before);
                result
            }
        }
    }

    fn apply_circuit(&mut self, slot: Slot, steps: Vec<CircuitStep>) {
        let output = self.token();
        let reg = self.raw.registers.get_mut(&slot).expect("owned register");
        self.raw.operations.push(RawOp::ApplyUnitary {
            input: reg.token,
            output,
            steps,
        });
        reg.token = output;
    }

    fn static_steps(
        &mut self,
        module: &str,
        name: &Ident,
        basis: &Ty,
        env: &Env,
        operand_span: Span,
    ) -> Result<Vec<CircuitStep>, CompileError> {
        if self
            .compiler
            .locals()
            .local_key(name)
            .is_some_and(|key| env.contains_key(key))
            || self.bound_operation(name).is_some()
        {
            return Err(self.error(
                module,
                name.span,
                ErrorCode::TypeMismatch,
                "static operation requires a function name, not a local value",
            ));
        }
        let target = self.compiler.resolve(module, name)?;
        let ty = Ty::quantum(basis.clone());
        match &target {
            Callee::User(key) => {
                if self.compiler.effect_in_module(module, *key) != Some(Effect::Unitary) {
                    return Err(self.error(
                        module,
                        name.span,
                        ErrorCode::Effect,
                        crate::frontend::effects::unitary_required(
                            "static operation requires an available Unitary source effect",
                        ),
                    ));
                }
                if !self.compiler.declarations[key].static_params.is_empty() {
                    return Err(self.error(
                        module,
                        name.span,
                        ErrorCode::Arity,
                        "static target requires a closed function",
                    ));
                }
                let (params, result) = self.compiler.signature(key)?;
                if params != [ty.clone()] || result != ty {
                    if params.len() == 1
                        && params.first() == Some(&result)
                        && result.quantum_basis().is_some()
                    {
                        return Err(self.error(
                            module,
                            operand_span,
                            ErrorCode::TypeMismatch,
                            static_operand_mismatch(&result, &ty, false),
                        ));
                    }
                    return Err(self.error(
                        module,
                        name.span,
                        ErrorCode::TypeMismatch,
                        "static operation requires one Q<A> input and the same Q<A> result",
                    ));
                }
            }
            Callee::Primitive(primitive) => {
                if !matches!(primitive, PrimitiveId::H | PrimitiveId::GlobalPhaseEighth) {
                    return Err(self.error(
                        module,
                        name.span,
                        ErrorCode::Effect,
                        "static operation requires a unary unitary language primitive",
                    ));
                }
                if *primitive == PrimitiveId::H && *basis != Ty::bit() {
                    return Err(self.error(
                        module,
                        operand_span,
                        ErrorCode::TypeMismatch,
                        static_operand_mismatch(&Ty::bit(), basis, true),
                    ));
                }
            }
        }
        self.compiler
            .charge(module, name.span, ty.tree_size().nodes.saturating_mul(3))?;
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
            bindings: BTreeMap::new(),
        };
        let mut quantum_inputs = vec![];
        let mut classical_inputs = vec![];
        let arg = inner.input(
            &ty,
            module,
            name.span,
            &mut quantum_inputs,
            &mut classical_inputs,
        )?;
        let result = match target {
            Callee::User(key) => inner.call_bound(&key, vec![arg], None, BTreeMap::new())?,
            Callee::Primitive(primitive) => {
                inner.primitive_call(module, name.span, primitive, vec![arg])?
            }
        };
        let slot = inner.quantum(module, name.span, &result, false)?;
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
                    name.span,
                    err,
                    limit,
                )
            })?;
        super::circuit::flatten(inner.compiler, module, name.span, &checked)
    }

    fn lift(
        &mut self,
        module: &str,
        span: Span,
        binder: &Pattern,
        input: Value,
        basis: &BasisExpr,
    ) -> Result<Value, CompileError> {
        let slot = self.quantum(module, span, &input, false)?;
        self.compiler
            .charge(module, span, self.raw.registers[&slot].size())?;
        let reg = self.raw.registers[&slot].clone();
        let typed = self.nominal_basis_used.is_some();
        let mut nominal = ordinary::has_nominal(&reg.basis);
        let width = reg.wires.len();
        if width > MAX_BITS {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                "basis lift input exceeds the finite width limit",
            ));
        }
        let physical_inputs = 1usize << width;
        self.compiler
            .charge(module, span, physical_inputs.saturating_mul(2))?;
        let input_codes = if typed && nominal {
            let (encoded_width, codes) = self.basis_codes(module, span, &reg.basis)?;
            if encoded_width != width {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::InvalidIr,
                    "basis lift owner differs from its nominal code width",
                ));
            }
            codes
        } else {
            self.circuit_width(module, span, &reg.basis)?;
            (0..physical_inputs).collect()
        };
        let mut result_ty = None;
        let mut table = vec![None; physical_inputs];
        let mut seen = BTreeSet::new();
        for &label in &input_codes {
            let env = self
                .compiler
                .bind_basis_pattern(module, binder, &reg.basis, label as u16)?;
            let value = if typed {
                self.compiler
                    .eval_typed_basis(module, basis, &env, &mut nominal)?
            } else {
                self.compiler.eval_basis(module, basis, &env, 0)?
            };
            if let Some(ty) = &result_ty {
                if !super::operations::same_port_budgeted(ty, &value.ty, &mut |cells| {
                    self.compiler.charge(module, span, cells)
                })? {
                    return Err(self.error(
                        module,
                        span,
                        ErrorCode::TypeMismatch,
                        "basis lift result type varies",
                    ));
                }
            }
            result_ty = Some(value.ty);
            if !seen.insert(usize::from(value.label)) {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::Ownership,
                    "coherent basis lift is not injective",
                ));
            }
            table[label] = Some(value.label);
        }
        let basis = result_ty.expect("nonempty domain");
        self.compiler
            .charge(module, span, basis.tree_size().nodes)?;
        nominal |= ordinary::has_nominal(&basis);
        let (bits, output_cardinality) = if typed && ordinary::has_nominal(&basis) {
            let (bits, codes) = self.basis_codes(module, span, &basis)?;
            if seen.iter().any(|code| codes.binary_search(code).is_err()) {
                return Err(self.error(
                    module,
                    span,
                    ErrorCode::TypeMismatch,
                    "basis lift emits a padding code",
                ));
            }
            (bits, codes.len())
        } else {
            let bits = self.circuit_width(module, span, &basis)?;
            (bits, 1usize << bits)
        };
        if bits < width {
            return Err(self.error(
                module,
                span,
                ErrorCode::TypeMismatch,
                "basis lift cannot shrink its domain",
            ));
        }
        // Raw has a complete physical domain. Only canonical rows come from
        // the source. Extend the remaining rows injectively in physical order.
        let mut free = (0..(1usize << bits)).filter(|code| !seen.contains(code));
        let table = table
            .into_iter()
            .map(|code| {
                code.unwrap_or_else(|| free.next().expect("physical output capacity") as u16)
            })
            .collect();
        if nominal {
            self.nominal_basis_used = Some(true);
            self.typed_site
                .borrow_mut()
                .get_or_insert_with(|| TypedSite {
                    module: module.to_owned(),
                    span,
                    construct: "nominal basis map".to_owned(),
                    live_qubits: None,
                });
        }
        let mut wires = reg.wires.clone();
        wires.extend((reg.wires.len()..bits).map(|_| self.wire()));
        let output = self.token();
        let start = self.raw.operations.len();
        self.raw.operations.push(RawOp::LiftBasis {
            input: reg.token,
            output,
            output_wires: wires.clone(),
            table,
        });
        self.raw.registers.insert(
            slot,
            Register {
                token: output,
                wires,
                basis: basis.clone(),
            },
        );
        quantum_match::nominal::record_coherent_table(self, module, span, start, 1)?;
        if output_cardinality != input_codes.len() {
            self.add_effect(module, span, Effect::Isometry);
        }
        Ok(Value::quantum(slot, basis))
    }

    fn basis_codes(
        &mut self,
        module: &str,
        span: Span,
        ty: &Ty,
    ) -> Result<(usize, Vec<usize>), CompileError> {
        self.compiler.basis_codes(module, span, ty)
    }

    fn computed_predicate_instance(
        &mut self,
        module: &str,
        function: &Ident,
        key: Key,
        static_args: &[StaticOp],
    ) -> Result<Option<Arc<ClosedInstance>>, CompileError> {
        if static_args.is_empty() {
            return Ok(None);
        }
        let span = function.span;
        let lookup = self.compiler.locals();
        let plan = lookup
            .try_reference_site(function)
            .and_then(|site| self.compiler.source.static_calls.get(&site))
            .filter(|plan| plan.target == key && Some(plan.owner) == self.compiler.checking)
            .ok_or_else(|| {
                self.error(
                    module,
                    span,
                    ErrorCode::InvalidIr,
                    "computed predicate lacks its original specialization",
                )
            })?;
        let cells = plan.arguments.iter().fold(2usize, |cells, actual| {
            cells.saturating_add(actual.formal.name.len() + 2)
        });
        let site = plan.callee.site;
        self.compiler.charge(module, span, cells)?;
        let plan = &self.compiler.source.static_calls[&site];
        let actuals = plan.arguments.clone();
        let environment = Arc::clone(&plan.environment);
        self.compiler
            .bind_runtime_source_instance(key, &actuals, &environment, &self.bindings, module, span)
            .map(Some)
    }

    fn computed_table(
        &mut self,
        module: &str,
        function: &Ident,
        key: Key,
        basis: &Ty,
        instance: Option<Arc<ClosedInstance>>,
    ) -> Result<(Vec<u16>, bool), CompileError> {
        if instance.is_none() {
            self.compiler
                .prepare_required_classical_table(key, module, function.span)?;
        }
        let requires_source =
            instance.is_some() || self.compiler.deferred_nominal_tables.contains(&key);
        let predicate = if requires_source {
            if self.nominal_qmatch.is_none() {
                return Err(self.computed_refusal(
                    module,
                    function.span,
                    ErrorCode::Unsupported,
                    "this finite basis table needs the original source-body gate",
                )?);
            }
            match instance {
                Some(instance) => self.compiler.original_classical_table_instance(instance)?,
                None => self.compiler.original_classical_table(key)?,
            }
        } else {
            let Some(predicate) = self.compiler.basis.get(&key) else {
                let (code, message) = self
                    .compiler
                    .missing_basis_reason(&key, "predicate must be a classical function");
                return Err(self.computed_refusal(module, function.span, code, message)?);
            };
            let size = predicate
                .signature_size()
                .saturating_add(predicate.table.len());
            self.compiler.charge(module, function.span, size)?;
            self.compiler.basis[&key].clone()
        };
        self.compiler
            .check_predicate_domain(module, function.span, &predicate, basis)?;
        let table = if requires_source {
            let (bits, codes) = self.basis_codes(module, function.span, basis)?;
            if codes.len() != predicate.table.len() {
                return Err(self.computed_refusal(
                    module,
                    function.span,
                    ErrorCode::InvalidIr,
                    "computed predicate rows do not match the exact source basis",
                )?);
            }
            let size = 1usize << bits;
            self.compiler
                .charge(module, function.span, size.saturating_add(codes.len()))?;
            let mut table = vec![0; size];
            for (code, value) in codes.into_iter().zip(predicate.table) {
                table[code] = value;
            }
            table
        } else {
            predicate.table
        };
        Ok((table, requires_source))
    }

    #[allow(clippy::too_many_arguments)]
    fn computed(
        &mut self,
        module: &str,
        span: Span,
        source: Value,
        function: &Ident,
        static_args: &[StaticOp],
        binder: &Ident,
        body: &Block,
        env: &Env,
        original: &Expr,
    ) -> Result<Value, CompileError> {
        let owner = self.original_computed_body(module, original, function, binder, body)?;
        let source_slot = self.quantum(module, span, &source, false)?;
        let Callee::User(key) = self.compiler.resolve(module, function)? else {
            return Err(self.computed_refusal(
                module,
                function.span,
                ErrorCode::TypeMismatch,
                "predicate must be a classical function",
            )?);
        };
        self.compiler.charge(
            module,
            function.span,
            self.raw.registers[&source_slot].basis.tree_size().nodes,
        )?;
        let basis = self.raw.registers[&source_slot].basis.clone();
        let instance = self.computed_predicate_instance(module, function, key, static_args)?;
        // Only a source-planned body or the selected entry itself opts into
        // structural predicate evidence. An inlined table must not change the
        // caller's verification path solely because its predicate can synthesize.
        let selected_body = self.compiler.selected_entry == Some(owner);
        let structural = if self.uses_qmatch_v5()
            && (self.source_planned || selected_body)
            && self.nominal_qmatch.is_some()
            && !self.compiler.concrete_context.finite_transform
            && !self.compiler.deferred_nominal_tables.contains(&key)
        {
            let instance_frame = match &instance {
                Some(instance) => Some(self.compiler.enter_instance(
                    Arc::clone(instance),
                    module,
                    function.span,
                )?),
                None => None,
            };
            let proposal = self.compiler.propose_structural_predicate(key, &basis);
            if let Some(frame) = instance_frame {
                self.compiler.leave_instance(frame);
            }
            match proposal {
                Ok(steps) => Some(steps),
                Err(error) if error.code == ErrorCode::Unsupported => None,
                Err(error) => return Err(error),
            }
        } else {
            None
        };
        let predicate = match structural {
            Some(steps) => ComputedPredicate::Circuit(steps),
            None => {
                let (table, requires_source) =
                    self.computed_table(module, function, key, &basis, instance)?;
                ComputedPredicate::Table(table, requires_source)
            }
        };
        self.compiler.charge(module, span, 5)?;
        let wire = self.wire();
        let ancilla = self.register(Ty::bit(), vec![wire]);
        let ancilla_slot = self.quantum(module, span, &ancilla, true)?;
        let initial_token = self.raw.registers[&ancilla_slot].token;
        // Only the computed ancilla and classical outer values are visible.
        // Independent fragment checking supplies no assumed external ports.
        self.compiler.charge(module, body.span, env_size(env))?;
        let mut local: Env = env
            .iter()
            .map(|(name, binding)| {
                let visible = if binding.as_ref().is_some_and(Value::owns_quantum) {
                    binding.hidden()
                } else {
                    binding.clone()
                };
                (name.clone(), visible)
            })
            .collect();
        self.bind_env(binder, Binding::Live(ancilla), &mut local);
        let start = self.raw.operations.len();
        // The auxiliary body is re-read by the checker. Its internal operations
        // have no positions in the surrounding literal Raw frame.
        let containing = self.nominal_qmatch.take();
        let previous_context = self.source_context.take();
        let previous_effect = self.effect;
        let previous_contract_effect = self.contract_effect;
        let previous_effect_source = self.effect_source.take();
        self.effect = Effect::Unitary;
        self.contract_effect = Effect::Unitary;
        let evaluated = (|| {
            let result = self.block(module, body, &mut local)?;
            self.no_owned_bindings(module, body.span, &local, [binder])?;
            if self.contract_effect != Effect::Unitary {
                return Err(self.computed_refusal(
                    module,
                    body.span,
                    ErrorCode::Effect,
                    "with_computed body must be unitary",
                )?);
            }
            Ok(result)
        })();
        self.effect = previous_effect;
        self.contract_effect = previous_contract_effect;
        self.effect_source = previous_effect_source;
        self.nominal_qmatch = containing;
        self.source_context = previous_context;
        let result = evaluated?;
        self.compiler
            .charge(module, body.span, result.tree_size().nodes + 2)?;
        if result.ty() != Ty::quantum(Ty::bit()) {
            return Err(self.computed_refusal(
                module,
                body.span,
                ErrorCode::Ownership,
                "with_computed must return its ancilla ownership",
            )?);
        }
        let returned = self.quantum(module, body.span, &result, true)?;
        let (use_ops, evidence) = self.normalize_computed_phase(
            module,
            original,
            owner,
            (initial_token, wire),
            start,
            returned,
        )?;
        // All replacement storage and the retained local equation are charged
        // before changing the proposed body. Work and issued IDs never rewind.
        self.compiler.charge(module, span, 14)?;
        if let ComputedPredicate::Circuit(steps) = &predicate {
            let cells = total_size(steps.iter().map(|step| step.controls.len() + 8));
            self.compiler.charge(module, span, cells)?;
        }
        if let Some(evidence) = evidence {
            self.compiler.computed_normalizations.push(evidence);
        }
        self.raw.operations.truncate(start);
        self.operation_sources.split_off(&vec![start]);
        self.raw
            .registers
            .remove(&returned)
            .expect("independently checked returned ancilla");
        let output = self.token();
        let source_reg = self
            .raw
            .registers
            .get_mut(&source_slot)
            .expect("protected source");
        let input = source_reg.token;
        source_reg.token = output;
        let operation = match predicate {
            ComputedPredicate::Circuit(forward) => {
                self.nominal_basis_used = Some(true);
                RawOp::StructuralCompute {
                    source: input,
                    source_out: output,
                    scratch: wire,
                    inverse: forward.clone(),
                    forward,
                    uses: use_ops,
                }
            }
            ComputedPredicate::Table(function, requires_source) => {
                if requires_source {
                    self.nominal_basis_used = Some(true);
                }
                RawOp::ComputeUseUncompute {
                    source: input,
                    source_out: output,
                    targets: vec![],
                    ancilla_wires: vec![wire],
                    function,
                    use_ops,
                }
            }
        };
        self.raw.operations.push(operation);
        quantum_match::nominal::record_coherent_table(self, module, span, start, 1)?;
        Ok(source)
    }
}

pub(super) fn lower_function(
    compiler: &mut Compiler<'_>,
    key: &Key,
) -> Result<AcceptedProgram, CompileError> {
    let span = compiler.declarations[key].span;
    let module = compiler.dormant_module(*key, span)?;
    let instance = compiler.prepare_instance(
        *key,
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        &module,
        span,
    )?;
    lower_instance_function(compiler, instance, false, None)
}

pub(super) fn lower_instance_function(
    compiler: &mut Compiler<'_>,
    instance: Arc<super::instances::ClosedInstance>,
    require_qmatch_v5: bool,
    caller: Option<(&str, Span)>,
) -> Result<AcceptedProgram, CompileError> {
    let key = instance.definition;
    let span = compiler.declarations[&key].span;
    let module = compiler.dormant_module(key, span)?;
    for (key, operation) in &instance.operations {
        compiler.charge_copy(
            &module,
            span,
            operation.copy_work().plus(key.name.len() + 1),
        )?;
    }
    let bindings = instance.operations.clone();
    let (caller_module, caller_span) = caller.unwrap_or((&module, span));
    let frame = compiler.enter_instance(instance, caller_module, caller_span)?;
    let result = lower_function_in_context(compiler, &key, bindings, require_qmatch_v5);
    compiler.leave_instance(frame);
    result
}

fn lower_function_in_context(
    compiler: &mut Compiler<'_>,
    key: &Key,
    bindings: super::operations::Bindings,
    require_qmatch_v5: bool,
) -> Result<AcceptedProgram, CompileError> {
    let decl = compiler.declarations[key];
    let key_name = compiler.source.resolution.declaration(*key).name.clone();
    let (params, return_type) = compiler.signature(key)?;
    let planned_basis = compiler.nominal_basis_roots.contains(key);
    let planned_meaning = compiler.nominal_meaning_roots.contains(key);
    let require_qmatch_v5 = require_qmatch_v5 || planned_meaning;
    let typed_basis = planned_basis
        || planned_meaning
        || compiler.force_typed_root && compiler.selected_entry.is_some();
    let mut lower = Lowerer {
        nominal_modules: std::rc::Rc::new(std::cell::RefCell::new(BTreeSet::new())),
        nominal_basis_used: typed_basis.then_some(false),
        source_planned: planned_basis || require_qmatch_v5,
        compiler,
        raw: RawState::new(),
        operation_sources: BTreeMap::new(),
        recursive_call: None,
        typed_site: Default::default(),
        instrument_calls: Vec::new(),
        nominal_qmatch: None,
        source_context: None,
        tuple_binding_origins: Vec::new(),
        access_updates: Vec::new(),
        effect: Effect::Unitary,
        contract_effect: Effect::Unitary,
        effect_source: None,
        depth: 0,
        bindings,
    };
    let mut quantum_inputs = Vec::new();
    let mut classical_inputs = Vec::new();
    // Signature types are already bounded; account for constructing their
    // value tree and the register's copy of each quantum basis type.
    lower.compiler.charge(
        &key_name.0,
        decl.span,
        total_size(params.iter().map(|ty| ty.tree_size().nodes)).saturating_mul(2),
    )?;
    let args = params
        .iter()
        .map(|ty| {
            lower.input(
                ty,
                &key_name.0,
                decl.span,
                &mut quantum_inputs,
                &mut classical_inputs,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let runtime_interface =
        return_type.linear() || params.iter().any(Ty::linear) || !decl.static_params.is_empty();
    // An ordinary selected entry can discover a required source-body
    // check while lowering a computed predicate. Retain its inputs before
    // call expansion, including the empty forest of a closed program.
    let runtime_inputs = if runtime_interface || typed_basis || require_qmatch_v5 {
        Some(runtime::inputs(&mut lower, *key, &args)?)
    } else {
        None
    };
    // Retain the original argument forest before call expansion consumes it.
    // Ordinary zero-width arguments still contribute their complete storage node.
    let input_storage = if quantum_inputs.is_empty() {
        lower.compiler.charge_with_identity(
            &key_name.0,
            decl.span,
            total_size(args.iter().map(|arg| arg.tree_size().nodes)),
            total_size(args.iter().map(Value::nominal_equality_work)),
        )?;
        args.iter()
            .map(ordinary::storage)
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(|failure| {
                verification_error(
                    lower.compiler,
                    &lower.operation_sources,
                    &key_name.0,
                    decl.span,
                    failure,
                    false,
                )
            })?
    } else {
        vec![]
    };
    let result = lower.call_user(key, args, None)?;
    let mixed_access = lower
        .source_context
        .as_ref()
        .is_some_and(|context| context.requires_mixed_access_replay);
    let qmatch = lower
        .source_context
        .as_ref()
        .filter(|context| {
            lower.uses_qmatch_v5()
                && (context.requires_mixed_access_replay
                    || lower.nominal_basis_used == Some(true)
                    || require_qmatch_v5 && context.contains_meaning_applications
                    || context.contains_selections
                        && (planned_basis
                            || require_qmatch_v5
                            || context.needs_qmatch_v5
                            || !context.prefer_runtime_root))
        })
        .cloned();
    if lower.nominal_basis_used == Some(true) && (qmatch.is_none() || runtime_inputs.is_none()) {
        return Err(lower.error(
            &key_name.0,
            decl.span,
            ErrorCode::Unsupported,
            "this coherent basis operation needs the original source-body gate",
        ));
    }
    if mixed_access && (runtime_inputs.is_none() || qmatch.is_none()) {
        return Err(lower.error(
            &key_name.0,
            decl.span,
            ErrorCode::Unsupported,
            "mixed quantum access requires the original source-body checker",
        ));
    }
    if require_qmatch_v5 && !(runtime_inputs.is_some() && qmatch.is_some()) {
        return Err(lower.error(
            &key_name.0,
            decl.span,
            ErrorCode::Unsupported,
            if planned_meaning {
                "a nominal Meaning use needs an original application or selection equation"
            } else {
                "selected operation dependencies require independent closure transport"
            },
        ));
    }
    lower.compiler.charge(
        &key_name.0,
        decl.span,
        result.tree_size().nodes.saturating_mul(2),
    )?;
    let mut quantum_outputs = Vec::new();
    let mut classical_outputs = Vec::new();
    result.outputs(
        &lower.raw.registers,
        &mut quantum_outputs,
        &mut classical_outputs,
    );
    let raw = RawProgram {
        quantum_inputs,
        classical_inputs,
        operations: std::mem::take(&mut lower.raw.operations),
        quantum_outputs,
        classical_outputs,
        declared_effect: lower.effect,
    };
    // Unused nominal actuals still belong to the original signature. In
    // particular, global dormant checking must not erase them when it runs
    // outside the selected root's smaller producer limits.
    let static_basis_cost =
        lower
            .compiler
            .concrete_context
            .current
            .as_ref()
            .map_or(0, |instance| {
                total_size(
                    instance
                        .interface
                        .bases
                        .values()
                        .map(|ty| ty.tree_size().nodes),
                )
            });
    lower
        .compiler
        .charge(&key_name.0, decl.span, static_basis_cost)?;
    let nominal_actuals = lower
        .compiler
        .concrete_context
        .current
        .as_ref()
        .is_some_and(|instance| instance.interface.bases.values().any(ordinary::has_nominal));
    let needs_typed_root = lower.compiler.force_typed_root
        || qmatch.is_some()
        || nominal_actuals
        || !lower.nominal_modules.borrow().is_empty()
        || ordinary::has_nominal(&result.ty())
        || params.iter().any(ordinary::has_nominal);
    if lower.compiler.force_typed_root {
        super::selected::check_raw_capacity(lower.compiler, &key_name.0, decl.span, &raw)?;
    }
    if qmatch.is_some() {
        lower.check_recursive_compute_profile(&raw)?;
        lower.check_parked_branch_profile(&raw)?;
    }
    let accepted = if needs_typed_root {
        if let Some(inputs) = runtime_inputs.filter(|_| runtime_interface || qmatch.is_some()) {
            runtime::accept(
                &mut lower,
                key,
                &params,
                inputs,
                &result,
                &raw,
                qmatch.as_deref(),
            )
        } else {
            ordinary::accept(&mut lower, key, &params, input_storage, &result, &raw)
        }
    } else {
        // As for ordinary and typed runtime roots, debit the fresh receipt
        // before returning the program and keep the refused increment.
        lower.compiler.kernel.accept_raw(raw).and_then(|checked| {
            lower
                .compiler
                .charge_native_root(checked.native_exact_work())?;
            Ok(checked)
        })
    };
    let typed_site = lower.typed_site.take();
    let program = accepted.map_err(|mut failure| {
        let limit = failure.code == "limit";
        if limit && failure.message.contains("--ordinary-root-check") {
            if let Some(TypedSite { construct, live_qubits: Some(live), .. }) = &typed_site {
                failure.message.push_str(&format!(
                    ". The typed root includes {construct} with {live} live qubits at its source site. Exact work can grow exponentially with live width"
                ));
            }
        }
        verification_error(
            lower.compiler,
            &lower.operation_sources,
            &key_name.0,
            decl.span,
            failure,
            limit,
        )
    })?;
    if mixed_access && program.source_body_scope().is_none() {
        return Err(lower.error(
            &key_name.0,
            decl.span,
            ErrorCode::InvalidIr,
            "mixed quantum access checker returned no original source scope",
        ));
    }
    if let Some(context) = qmatch
        .as_deref()
        .filter(|_| program.source_body_scope().is_some())
    {
        quantum_match::nominal::retain_checked_calls(
            lower.compiler,
            &key_name.0,
            decl.span,
            context,
        )?;
    }
    let mut labels = BTreeMap::new();
    let mut library_labels = BTreeMap::<Key, Arc<str>>::new();
    let mut resolve = |site: OperationSite| {
        let instance = site.instance?;
        let label = labels
            .entry(instance)
            .or_insert_with(|| lower.compiler.specialization_label(instance));
        Some((site.module, site.span, Arc::clone(label)))
    };
    let specialization_origins = if key_name.0 == "main" && key_name.1 == "main" {
        lower
            .operation_sources
            .into_iter()
            .filter_map(|(path, source)| {
                let [index] = path.as_slice() else {
                    return None;
                };
                let (operation, ordinary) = if source.site.instance.is_some() {
                    (resolve(source.site), None)
                } else {
                    (None, Some((source.site.module, source.site.span)))
                };
                let library_call = source.library_call.map(|(caller, span, target)| {
                    let label = library_labels.entry(target).or_insert_with(|| {
                        Arc::from(lower.compiler.source.resolution.path(target))
                    });
                    (caller, span, Arc::clone(label))
                });
                let steps: BTreeMap<_, _> = source.circuit.map_or_else(BTreeMap::new, |circuit| {
                    circuit
                        .into_iter()
                        .filter_map(|(index, site)| Some((index, resolve(site)?)))
                        .collect()
                });
                Some((
                    *index,
                    crate::interchange::native::SpecializationSource {
                        operation,
                        ordinary,
                        library_call,
                        steps,
                    },
                ))
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    Ok(program
        .retain_source_origins(
            specialization_origins,
            typed_site.map(|site| (site.module, site.span, Arc::from(site.construct))),
        )
        .retain_source_context(lower.source_context)
        .retain_instrument_calls(lower.instrument_calls))
}
