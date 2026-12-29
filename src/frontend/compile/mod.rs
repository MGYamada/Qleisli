//! Source checking, explicit specialization, and lowering to independently verified IR.
//!
//! Project inputs and explicit module collections share the common frontend.
//! `ParsedProgram` retains checked source preparation; instantiation and proposal
//! generation do not by themselves confer independent native acceptance.
//!
//! The former `frontend::sized` namespace was removed in 0.3.0. Import its
//! preparation and binding types from this module instead.
//! ```compile_fail,E0432
//! use qleisli::frontend::sized::ParsedProgram;
//! ```

mod basis;
mod calls;
mod carriers;
mod circuit;
mod dormant;
mod instances;
mod interfaces;
mod lower;
mod naturals;
mod nominal_values;
mod operations;
mod originals;
mod profile;
mod report;
pub(super) mod selected;
mod sources;
mod types;
mod work;

use types::finite_type;

pub use report::ProjectCheckReport;
pub use selected::{SelectedOrdinaryProgram, SelectedRuntimeProgram};

pub use super::specialize::{
    BasisBinding, CheckedSourceCarrier, CheckedSourceMeanings, ElaboratedProgram, Error, FramePort,
    HierarchyEligibility, HierarchyProposal, InitializationMove, Instantiation, OperationBinding,
    ParsedProgram, PreparationValidation, QpeBindingProposal, RawSourceProposal, SourceDefinition,
    SourceEvent, SourceMeaningCheck, SourceOperation, SourceStep, SourceType, SourceValue, Span,
};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::ast::*;
use super::check::{self, Interface, SourceError, SourceLimits, StaticKind};
use super::diagnostic::{Diagnostic, DiagnosticWithRelated, SourceLocation, coordinates};
use super::project::{Project, SourcePolicy};
use super::resolve::{DefId, PrimitiveId, Target, locals::NodeId};
use crate::AcceptedProgram;

const MAX_BITS: usize = 12;
const MAX_WORK: usize = 1_000_000;
// Source work for lowering one selected root, before the remaining
// declaration checks continue under MAX_WORK.
const MAX_SELECTED_WORK: usize = 100_000;
const MAX_DEPTH: usize = 64;
const MAX_TREE_NODES: usize = 4096;
const MAX_TREE_DEPTH: usize = 64;
type Key = DefId;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum MeaningCacheKey {
    Declaration(Key),
    Primitive(PrimitiveId, String),
}

/// Stable categories for consumers; `message` is explanatory text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ErrorCode {
    Project,
    UnknownName,
    RecursiveCall,
    TypeMismatch,
    Arity,
    Ownership,
    Effect,
    InvalidEntry,
    Unsupported,
    Limit,
    InvalidIr,
    Capability,
    Contract,
}

impl ErrorCode {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            ErrorCode::Project => "project",
            ErrorCode::UnknownName => "unknown_name",
            ErrorCode::RecursiveCall => "recursive_call",
            ErrorCode::TypeMismatch => "type_mismatch",
            ErrorCode::Arity => "arity",
            ErrorCode::Ownership => "ownership",
            ErrorCode::Effect => "effect",
            ErrorCode::InvalidEntry => "invalid_entry",
            ErrorCode::Unsupported => "unsupported",
            ErrorCode::Limit => "limit",
            ErrorCode::InvalidIr => "invalid_ir",
            ErrorCode::Capability => "capability",
            ErrorCode::Contract => "contract",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileError {
    pub code: ErrorCode,
    pub path: PathBuf,
    pub span: Span,
    /// One-based Unicode character coordinates, or zero when unavailable.
    /// The span remains byte based.
    pub line: usize,
    pub column: usize,
    pub message: String,
    /// Exact equation detail, when bounded reconstruction found a mismatch.
    pub counterexample: Option<Box<crate::contract::EquationCounterexample>>,
    /// The source rule explained by this diagnostic, when one was identified.
    pub boundary: Option<super::diagnostic::DiagnosticBoundary>,
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.path.display())?;
        if self.line != 0 && self.column != 0 {
            write!(f, ":{}:{}", self.line, self.column)?;
        }
        write!(f, ": {:?}: {}", self.code, self.message)
    }
}

impl std::error::Error for CompileError {}

use super::types::{Kind, Stage, TreeSize};
// Closed sizes retain their exact unsigned representation. Admitting a source
// form remains the profile's separate decision; this representation grants no
// generic binding, conversion or accepted handle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RegisterWidthError {
    Unresolved,
    Capacity,
}

trait FiniteRegisterSize {
    fn finite_width(&self) -> Result<u32, RegisterWidthError>;
}
impl FiniteRegisterSize for u32 {
    fn finite_width(&self) -> Result<u32, RegisterWidthError> {
        Ok(*self)
    }
}
impl FiniteRegisterSize for check::Linear {
    fn finite_width(&self) -> Result<u32, RegisterWidthError> {
        if !self.terms.is_empty() {
            return Err(RegisterWidthError::Unresolved);
        }
        u32::try_from(self.constant).map_err(|_| RegisterWidthError::Capacity)
    }
}

type Ty = super::types::Type<u32>;

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.display(Stage::Basis).fmt(f)
    }
}
impl Ty {
    fn basis_bits(&self) -> Option<usize> {
        match &self.kind {
            Kind::Unit => Some(0),
            Kind::Bit => Some(1),
            Kind::Bits(size) => usize::try_from(*size).ok(),
            Kind::Tuple(fields) => fields
                .iter()
                .try_fold(0usize, |bits, field| bits.checked_add(field.basis_bits()?)),
            Kind::Q(_) | Kind::Parameter(_) | Kind::Nominal(_) => None,
        }
    }
    fn classical(&self) -> bool {
        !self.linear()
    }
    fn runtime(&self) -> super::types::DisplayType<'_, u32> {
        self.display(Stage::Runtime)
    }
    fn empty_bits() -> Self {
        Self::bits(0)
    }
}

fn total_size(sizes: impl IntoIterator<Item = usize>) -> usize {
    sizes.into_iter().fold(0, usize::saturating_add)
}

#[derive(Clone, Debug)]
enum Callee {
    User(Key),
    Primitive(PrimitiveId),
}

#[derive(Clone)]
struct BasisFunction {
    params: Vec<Ty>,
    result: Ty,
    table: Vec<u16>,
}

impl BasisFunction {
    fn signature_size(&self) -> usize {
        total_size(
            self.params
                .iter()
                .chain([&self.result])
                .map(|ty| ty.tree_size().nodes),
        )
    }
}

use super::resolve::locals::{BinderKey, Forest, Lookup, OccurrencesForest, ResolvedUse};
use originals::Originals;

struct Compiler<'a> {
    kernel: crate::interchange::native::Kernel,
    originals: Originals<'a>,
    // Retain the single complete judgment over the original loaded source.
    // Adapters borrow its facts; they neither reconstruct nor replace them.
    source: check::CheckedProgram,
    // Captured and independently associated while the original indices and
    // checked helper templates were still available. Normalized sizes cannot
    // replace the ordinary Nat expression's intermediate checks.
    interface_naturals: BTreeMap<Key, check::plans::InterfaceNaturals>,
    locals: Forest<'a>,
    declarations: BTreeMap<Key, &'a Decl>,
    force_typed_root: bool,
    // Diagnostic metadata only, outside the checked program and its evidence.
    schedule_sites: selected::ScheduleSites,
    // The selected root's own source work ceiling. None shares MAX_WORK with
    // the declaration checks that follow, as a project check does.
    selected_work: Option<usize>,
    selected_entry: Option<Key>,
    selected_calls: usize,
    checked_static_calls: BTreeMap<(String, usize), BTreeSet<usize>>,
    checked_mixed_control_calls: BTreeSet<(String, usize)>,
    basis: BTreeMap<Key, BasisFunction>,
    // Ordinary nominal calls use bodies; physical label tables stay unavailable.
    deferred_nominal_tables: BTreeSet<Key>,
    nominal_basis_roots: BTreeSet<Key>,
    nominal_meaning_roots: BTreeSet<Key>,
    checked: BTreeMap<Key, AcceptedProgram>,
    // Closed nongeneric type copies within this immutable source judgment.
    // The producer profile is part of the key; effects/evidence are not cached.
    runtime_signatures: BTreeMap<(Key, bool), (Vec<Ty>, Ty)>,
    carrier_descriptions: Vec<(Ty, Vec<crate::interchange::carrier::Atom>)>,
    // Private to this immutable loaded project. Dependencies are checked once
    // in topological order and never replaced, so a cache hit keeps its exact
    // source/raw binding without rescanning those frozen snapshots.
    function_evidence: BTreeMap<(Key, Key), Arc<crate::contract::FunctionEvidence>>,
    instrument_evidence: BTreeMap<
        (Key, Key, Key, Option<usize>),
        Arc<crate::contract::instrument::InstrumentEvidence>,
    >,
    // Complete original module rows are copied once; each receipt retains its
    // relevant lexical/evidence closure without coupling unrelated modules.
    source_rows: BTreeMap<String, Arc<(String, String)>>,
    source_sets: BTreeMap<Vec<String>, crate::contract::function::SourceRows>,
    pure_equations: Vec<Arc<crate::interchange::pure_leaf::SourcePureEquation>>,
    computed_normalizations: Vec<Arc<crate::interchange::finite_leaf::SourceUnitaryEquation>>,
    meanings: BTreeMap<Key, operations::DeclaredMeaning>,
    // The retained Raw/ordinary/runtime root representation belongs to cache
    // identity too; fresh native artifacts from different modes cannot match.
    providers: BTreeMap<
        (
            Key,
            Option<Key>,
            crate::ir::Effect,
            operations::ProviderRoot,
        ),
        operations::CachedProvider,
    >,
    instances: Vec<instances::Record>,
    concrete_context: instances::Context,
    dormant_static_spans: BTreeMap<NodeId, Span>,
    dormant_sites_by_owner: Option<BTreeMap<Key, Arc<dormant::DormantSites>>>,
    work: usize,
    checking: Option<Key>,
    exact_work: crate::contract::exact::Budget,
    closed_meanings: BTreeMap<MeaningCacheKey, crate::contract::exact::Matrix>,
}

impl<'a> Compiler<'a> {
    // Occurrence addresses borrow the original AST while authoritative tables
    // remain in the checked collection. The view copies no table or map.
    fn locals(&self) -> Lookup<'_, 'a> {
        self.locals.lookup(&self.source.lexical)
    }

    // Source eligibility follows the original caller and callee modules, even
    // when concrete lowering later inlines the callee's checked body.
    fn effect_in_module(&self, module: &str, callee: Key) -> Option<crate::ir::Effect> {
        let module = self.source.resolution.module(module)?;
        super::effects::effect_at(
            &self.source.resolution,
            &self.source.effects,
            super::effects::EffectContext::Module(module),
            callee,
        )
    }

    fn error(
        &self,
        module: &str,
        span: Span,
        code: ErrorCode,
        message: impl Into<String>,
    ) -> CompileError {
        let source = self.originals.module(module).expect("original module");
        let (line, column) = coordinates(source.source, span).unwrap_or((0, 0));
        CompileError {
            counterexample: None,
            boundary: None,
            code,
            path: source
                .path
                .map_or_else(|| PathBuf::from(module), Path::to_path_buf),
            span,
            line,
            column,
            message: super::diagnostic::without_repeated_category(code.as_str(), message.into()),
        }
    }

    fn tick(&mut self, module: &str, span: Span) -> Result<(), CompileError> {
        self.charge(module, span, 1)
    }

    fn work_frame(&self, key: Key) -> Option<super::work::Frame> {
        super::work::enter(key, || {
            let name = &self.source.resolution.declaration(key).name;
            (
                name,
                self.originals
                    .module(&name.0)
                    .expect("original module")
                    .source,
                self.declarations[&key].span,
            )
        })
    }

    fn charge(&mut self, module: &str, span: Span, amount: usize) -> Result<(), CompileError> {
        let mut work = self.work;
        self.charge_at(&mut work, module, span, amount)?;
        self.work = work;
        Ok(())
    }

    // Original module rows and catalogue lookups include unrelated code by
    // design. Keep those checks bounded without assigning the bytes of every
    // declaration in the file to each expansion of a selected call.
    fn charge_snapshot(
        &mut self,
        module: &str,
        span: Span,
        amount: usize,
    ) -> Result<(), CompileError> {
        let mut work = self.work;
        self.charge_snapshot_at(&mut work, module, span, amount)?;
        self.work = work;
        Ok(())
    }

    fn charge_snapshot_at(
        &self,
        work: &mut usize,
        module: &str,
        span: Span,
        amount: usize,
    ) -> Result<(), CompileError> {
        if !self.concrete_context.entry_only {
            return self.charge_at(work, module, span, amount);
        }
        let meter = &self.concrete_context.snapshot_work;
        let used = meter.get();
        let ceiling = self
            .selected_work
            .filter(|_| self.force_typed_root)
            .unwrap_or(MAX_WORK);
        let name = if self.selected_work.is_some() && !self.force_typed_root {
            "source_snapshot_with_evidence"
        } else {
            "source_snapshot"
        };
        super::work::shared(name, "work_units", ceiling, used, amount);
        if amount > ceiling.saturating_sub(used) {
            return Err(self.error(
                module, span, ErrorCode::Limit,
                format!("project source snapshot exceeds the work limit of {ceiling}. Used {used} units, requested {amount}"),
            ));
        }
        meter.set(used + amount);
        Ok(())
    }

    // The type and interface callbacks include complete original byte
    // comparisons for source-bound types. Those validations are part of
    // the source snapshot. Built-in types have no source identity.
    fn charge_type_at(
        &self,
        work: &mut usize,
        module: &str,
        span: Span,
        amount: usize,
    ) -> Result<(), CompileError> {
        if self.source.nominals.is_empty() {
            self.charge_at(work, module, span, amount)
        } else {
            self.charge_snapshot_at(work, module, span, amount)
        }
    }

    fn charge_with_identity(
        &mut self,
        module: &str,
        span: Span,
        nodes: usize,
        identity: usize,
    ) -> Result<(), CompileError> {
        if self.concrete_context.entry_only && identity != 0 {
            self.charge_snapshot(module, span, identity)?;
            self.charge(module, span, nodes)
        } else {
            self.charge(module, span, nodes.saturating_add(identity))
        }
    }

    fn charge_at(
        &self,
        work: &mut usize,
        module: &str,
        span: Span,
        amount: usize,
    ) -> Result<(), CompileError> {
        let (scope, ceiling) = match self.selected_work.filter(|_| self.force_typed_root) {
            Some(ceiling) => ("selected-entry producer", ceiling),
            None if self.concrete_context.entry_only => ("entry", MAX_WORK),
            None => ("project-wide", MAX_WORK),
        };
        let name = if self.selected_work.is_some() && !self.force_typed_root {
            "source_with_evidence"
        } else {
            "source_expansion"
        };
        super::work::charge(name, "work_units", ceiling, *work, amount);
        if amount > ceiling.saturating_sub(*work) {
            let root = self
                .concrete_context
                .body_work
                .active
                .map(|(key, _)| key)
                .or(self.checking);
            let (primary, details, show_site) = self.work_diagnostic(*work, root, module);
            let (context, requested_at) = if show_site {
                let request_site = coordinates(
                    self.originals
                        .module(module)
                        .expect("original module")
                        .source,
                    span,
                )
                .map_or_else(
                    || module.to_owned(),
                    |(line, column)| format!("{module}:{line}:{column}"),
                );
                let mut context = root.map_or_else(String::new, |key| {
                    format!(" while checking {}", self.source.resolution.path(key))
                });
                context.push(';');
                if let Some(key) = self.checking.filter(|key| Some(*key) != root) {
                    use std::fmt::Write;
                    write!(context, " expanding {};", self.source.resolution.path(key)).unwrap();
                }
                (context, format!(" at {request_site}"))
            } else {
                (
                    ";".into(),
                    " during checks outside the entry's source dependencies".into(),
                )
            };
            let (owner, location) = match &primary {
                Some(key) => (
                    self.source.resolution.declaration(*key).name.0.as_str(),
                    self.declarations[key].span,
                ),
                None => (module, span),
            };
            return Err(self.error(
                owner,
                location,
                ErrorCode::Limit,
                format!(
                    "source expansion exceeds the {scope} work limit of {ceiling}{context} \
                    {} units used, {amount} requested{requested_at}; \
                    each declaration and call counts toward the limit{details}",
                    *work
                ),
            ));
        }
        *work += amount;
        Ok(())
    }

    fn check_tree(&mut self, module: &str, span: Span, size: TreeSize) -> Result<(), CompileError> {
        if size.nodes > MAX_TREE_NODES || size.depth > MAX_TREE_DEPTH {
            return Err(self.error(
                module,
                span,
                ErrorCode::Limit,
                format!("internal value or type exceeds the initial {MAX_TREE_NODES}-node / {MAX_TREE_DEPTH}-level limit"),
            ));
        }
        self.charge(module, span, size.nodes)
    }

    fn resolve(&self, module: &str, name: &Ident) -> Result<Callee, CompileError> {
        match self.locals().usage(name).target {
            ResolvedUse::Global(Target::Declaration(id)) => Ok(Callee::User(id)),
            ResolvedUse::Global(Target::Primitive(id)) => Ok(Callee::Primitive(id)),
            ResolvedUse::Global(Target::Type(_)) => Err(self.error(
                module,name.span,ErrorCode::TypeMismatch,
                "a type declaration is not a function",
            )),
            ResolvedUse::Local(_) | ResolvedUse::Unresolved => Err(self.error(
                module,
                name.span,
                ErrorCode::UnknownName,
                format!(
                    "unknown function `{}`; ordinary library definitions require an explicit import",
                    name.text
                ),
            )),
        }
    }

    fn signature(&mut self, key: &Key) -> Result<(Vec<Ty>, Ty), CompileError> {
        let decl = self.declarations[key];
        let eligible = decl.static_params.is_empty()
            && matches!(
                decl.kind,
                FnKind::Inferred | FnKind::Unitary | FnKind::Isometry | FnKind::Observe
            );
        let cache = (*key, self.force_typed_root);
        let module = self.source.resolution.declaration(*key).name.0.clone();
        let copy_cost = |parameters: &[Ty], result: &Ty| {
            parameters
                .iter()
                .map(operations::port_copy_nodes)
                .sum::<usize>()
                + operations::port_copy_nodes(result)
                + parameters.len()
                + 1
        };
        if eligible {
            self.charge(&module, decl.span, self.runtime_signatures.len() + 1)?;
            if let Some((parameters, result)) = self.runtime_signatures.get(&cache) {
                let cost = copy_cost(parameters, result);
                self.charge(&module, decl.span, cost)?;
                return Ok(self.runtime_signatures[&cache].clone());
            }
        }
        let value = self.uncached_signature(key)?;
        if eligible {
            self.charge(&module, decl.span, copy_cost(&value.0, &value.1))?;
            self.runtime_signatures.insert(cache, value.clone());
        }
        Ok(value)
    }

    fn uncached_signature(&mut self, key: &Key) -> Result<(Vec<Ty>, Ty), CompileError> {
        let decl = self.declarations[key];
        let module = self.dormant_module(*key, decl.span)?;
        let interface = &self.source.interfaces[key];
        assert_eq!(interface.module, module, "checked interface module");
        assert_eq!(interface.kind, decl.kind, "checked declaration kind");
        assert_eq!(
            interface.params.len(),
            decl.params.len(),
            "checked parameter count"
        );
        assert_eq!(
            interface.statics.len(),
            decl.static_params.len(),
            "checked static count"
        );
        let stage = if decl.kind == FnKind::Classical {
            Stage::Basis
        } else {
            Stage::Runtime
        };
        // Meaning has a distinct domain/result contract, not a runtime
        // interface. Runtime and classical functions share exact closure with
        // selected-source lowering. The existing whole-source finite profile
        // still refuses Basis/Nat declarations before this adapter is reached.
        let closed = if decl.kind == FnKind::Meaning {
            None
        } else {
            Some(self.closed_runtime_interface(*key, decl.span)?)
        };
        let interface = &self.source.interfaces[key];
        let mut work = self.work;
        let result: Result<(Vec<Ty>, Ty), CompileError> = (|| {
            let mut params = Vec::new();
            for (ordinal, parameter) in decl.params.iter().enumerate() {
                let ty = match &closed {
                    Some(closed) => finite_type(
                        self,
                        &mut work,
                        &module,
                        &parameter.ty,
                        &closed.parameters[ordinal],
                        stage,
                    ),
                    None => finite_type(
                        self,
                        &mut work,
                        &module,
                        &parameter.ty,
                        &interface.params[ordinal],
                        stage,
                    ),
                }?;
                params.push(ty);
            }
            let result = match &closed {
                Some(closed) => finite_type(
                    self,
                    &mut work,
                    &module,
                    &decl.return_type,
                    &closed.result,
                    stage,
                ),
                None => finite_type(
                    self,
                    &mut work,
                    &module,
                    &decl.return_type,
                    &interface.result,
                    stage,
                ),
            }?;
            Ok((params, result))
        })();
        self.work = work;
        let (params, result) = result?;
        if decl.kind == FnKind::Classical {
            for (ordinal, parameter) in decl.params.iter().enumerate() {
                if !matches!(parameter.pattern.kind, PatternKind::Name(_)) {
                    // Concrete labels still use the actual finite pattern/label binder.
                    self.bind_basis_pattern(&module, &parameter.pattern, &params[ordinal], 0)?;
                }
            }
        }
        Ok((params, result))
    }

    /// Close only already eligible finite runtime interfaces. Empty Basis/Nat
    /// maps are deliberate: this connection enables no generic instance. All
    /// Op ports are closed too, but actual provider/access/Meaning obligations
    /// remain at their existing concrete evidence gates.
    fn closed_runtime_interface(
        &mut self,
        definition: Key,
        span: Span,
    ) -> Result<super::closed::ClosedInterface, CompileError> {
        let module = self.dormant_module(definition, span)?;
        let current = self
            .concrete_context
            .current
            .as_ref()
            .filter(|instance| instance.definition == definition);
        let mut work = self.work;
        let bindings: Result<_, CompileError> = (|| {
            if let Some(instance) = current {
                for (key, ty) in &instance.interface.bases {
                    self.charge_at(
                        &mut work,
                        &module,
                        span,
                        key.name.len() + ty.tree_size().nodes + 1,
                    )?;
                }
                for key in instance.interface.naturals.keys() {
                    self.charge_at(&mut work, &module, span, key.name.len() + 2)?;
                }
                Ok((
                    instance.interface.bases.clone(),
                    instance.interface.naturals.clone(),
                ))
            } else {
                Ok((BTreeMap::new(), BTreeMap::new()))
            }
        })();
        self.work = work;
        let (bases, naturals) = bindings?;
        let typed = self.source.interfaces[&definition]
            .statics
            .iter()
            .all(|formal| !matches!(formal.kind, StaticKind::Operation { .. }));
        self.close_instance_interface(definition, bases, naturals, span, typed)
    }

    fn close_instance_interface(
        &mut self,
        definition: Key,
        bases: BTreeMap<BinderKey, super::types::Type<u32>>,
        naturals: BTreeMap<BinderKey, u32>,
        span: Span,
        typed: bool,
    ) -> Result<super::closed::ClosedInterface, CompileError> {
        let module = self.dormant_module(definition, span)?;
        let work = std::cell::Cell::new(self.work);
        let charge_error = std::cell::RefCell::new(None);
        let result = (|| {
            // Preserve the adapter's original located work-limit diagnostic.
            // A temporary source error only propagates out of the closer; the
            // actual CompileError is returned below, without conversion loss.
            let charge = |span, cells| {
                let mut used = work.get();
                let result = self
                    .charge_type_at(&mut used, &module, span, cells)
                    .map_err(|error| {
                        *charge_error.borrow_mut() = Some(error);
                        SourceError::new("limit", span, "finite closed-interface work limit")
                    });
                work.set(used);
                result
            };
            for basis in bases.values() {
                if typed {
                    types::typed_basis_capacity(basis, span, &mut |span, cells| {
                        charge(span, cells)
                    })?;
                } else {
                    types::closed_basis_capacity(basis, span, &mut |span, cells| {
                        charge(span, cells)
                    })?;
                }
            }
            let checked = super::closed::CheckedInterface::original(
                &self.source,
                definition,
                span,
                &mut |span, cells| charge(span, cells),
            )?;
            let substitution = super::closed::ClosedSubstitution::binders_budgeted(
                checked,
                bases,
                naturals,
                "finite runtime function",
                &mut |span, cells| charge(span, cells),
            )?;
            // The bounded finite copy below still applies this adapter's exact
            // constructor, tree and width limits. This callback grants nothing.
            super::closed::close_interface_budgeted(
                substitution,
                "finite runtime function",
                &mut |span, cells| charge(span, cells),
                |ty, span| types::closed_capacity(ty, span, &mut |span, cells| charge(span, cells)),
            )
        })();
        self.work = work.get();
        if let Some(error) = charge_error.into_inner() {
            return Err(error);
        }
        let closed = result.map_err(|error| self.originals.error(error.in_module(&module)))?;
        self.validate_interface_naturals(definition, &closed, span)?;
        Ok(closed)
    }
}

/// Load and check every declaration, lower `main::main`, then independently
/// verify the generated IR. Public, mutable AST/import records are not trusted
/// inputs to this API; compilation always starts from the source root.
pub fn compile_project(root: &Path) -> Result<AcceptedProgram, CompileError> {
    Ok(process_project(root, true)?.expect("required entry was compiled"))
}

/// Check every declaration in a source root, including library roots with no
/// entry function. Quantum function bodies are independently IR verified.
pub fn check_project(root: &Path) -> Result<(), CompileError> {
    process_project(root, false).map(|_| ())
}

fn process_project(
    root: &Path,
    require_entry: bool,
) -> Result<Option<AcceptedProgram>, CompileError> {
    let project = Project::load_detailed(root).map_err(|failure| {
        let (line, column) = failure.diagnostic_coordinates().unwrap_or((0, 0));
        CompileError {
            counterexample: None,
            boundary: None,
            code: ErrorCode::Project,
            path: failure.error.path,
            span: failure.error.span,
            line,
            column,
            message: failure.error.message,
        }
    })?;
    process_loaded_project(root, &project, require_entry)
}

/// Check source and IR with structured parse/load categories and optional locations.
/// The existing `check_project` error API remains unchanged.
pub fn check_project_diagnostic(root: &Path) -> Result<(), Diagnostic> {
    process_project_diagnostic(root, false).map(|_| ())
}

/// Compile through the same source and independent IR checks as `compile_project`,
/// retaining structured diagnostics without interpreting human-readable messages.
pub fn compile_project_diagnostic(root: &Path) -> Result<AcceptedProgram, Diagnostic> {
    Ok(process_project_diagnostic(root, true)?.expect("required entry was compiled"))
}

fn process_project_diagnostic(
    root: &Path,
    require_entry: bool,
) -> Result<Option<AcceptedProgram>, Diagnostic> {
    process_project_with_policy(root, require_entry, SourcePolicy::Legacy)
}

/// Check all declarations using an explicit pre-tokenization byte policy.
pub fn check_project_with_policy(root: &Path, policy: SourcePolicy) -> Result<(), Diagnostic> {
    process_project_with_policy(root, false, policy).map(|_| ())
}

/// Compile and independently verify using an explicit source-loading policy.
pub fn compile_project_with_policy(
    root: &Path,
    policy: SourcePolicy,
) -> Result<AcceptedProgram, Diagnostic> {
    Ok(process_project_with_policy(root, true, policy)?.expect("required entry was compiled"))
}

/// Check all executable declarations through the selected native kernel,
/// including libraries without `main`.
/// Symbolic generic declarations remain frontend checks until instantiated.
pub fn check_project_with_kernel(
    root: &Path,
    policy: SourcePolicy,
    kernel: &crate::interchange::native::Kernel,
) -> Result<(), Diagnostic> {
    check_project_report_with_kernel(root, policy, kernel).map(|_| ())
}

/// Check every declaration and report the actual successful native decisions.
/// An independent contract for one body does not establish entry or whole-source
/// preservation. Libraries without an entry remain valid check inputs.
pub fn check_project_report_with_kernel(
    root: &Path,
    policy: SourcePolicy,
    kernel: &crate::interchange::native::Kernel,
) -> Result<ProjectCheckReport, Diagnostic> {
    let project = Project::load_detailed_with_policy(root, policy)
        .map_err(|failure| failure.into_diagnostic())?;
    let (kernel, decisions) = kernel.recording();
    let result = process_loaded_project_details(root, &project, false, Some(&kernel))
        .map_err(Diagnostic::from_compile)?;
    Ok(ProjectCheckReport::new(result, decisions.summary()))
}

/// Compile after native checking every concrete function, including unused
/// declarations. The returned entry is reconstructed from accepted bytes.
pub fn compile_project_with_kernel(
    root: &Path,
    policy: SourcePolicy,
    kernel: &crate::interchange::native::Kernel,
) -> Result<AcceptedProgram, Diagnostic> {
    Ok(process_project_with_kernel(root, true, policy, kernel)?
        .expect("required entry was compiled"))
}

fn process_project_with_kernel(
    root: &Path,
    require_entry: bool,
    policy: SourcePolicy,
    kernel: &crate::interchange::native::Kernel,
) -> Result<Option<AcceptedProgram>, Diagnostic> {
    let project = Project::load_detailed_with_policy(root, policy)
        .map_err(|failure| failure.into_diagnostic())?;
    process_loaded_project_with_kernel(root, &project, require_entry, Some(kernel))
        .map_err(Diagnostic::from_compile)
}

fn process_project_with_policy(
    root: &Path,
    require_entry: bool,
    policy: SourcePolicy,
) -> Result<Option<AcceptedProgram>, Diagnostic> {
    let project = Project::load_detailed_with_policy(root, policy)
        .map_err(|failure| failure.into_diagnostic())?;
    process_loaded_project(root, &project, require_entry).map_err(Diagnostic::from_compile)
}

impl super::project::QrateSource {
    /// Selected native checking retains this qrate's pinned source identity.
    pub fn check_with_kernel(
        &self,
        policy: SourcePolicy,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<(), Diagnostic> {
        self.check_report_with_kernel(policy, kernel).map(|_| ())
    }

    /// Retain the selected directory identity and report successful native checks.
    /// The report is diagnostic metadata, not a reusable acceptance handle.
    pub fn check_report_with_kernel(
        &self,
        policy: SourcePolicy,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<ProjectCheckReport, Diagnostic> {
        let project = self.load_with_policy(policy)?;
        let (kernel, decisions) = kernel.recording();
        let result = process_loaded_project_details(self.path(), &project, false, Some(&kernel))
            .map_err(Diagnostic::from_compile)?;
        Ok(ProjectCheckReport::new(result, decisions.summary()))
    }

    /// Compile every concrete declaration through the selected kernel.
    pub fn compile_with_kernel(
        &self,
        policy: SourcePolicy,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<AcceptedProgram, Diagnostic> {
        let project = self.load_with_policy(policy)?;
        Ok(
            process_loaded_project_with_kernel(self.path(), &project, true, Some(kernel))
                .map_err(Diagnostic::from_compile)?
                .expect("required entry was compiled"),
        )
    }

    /// Check every declaration in the selected qrate, retaining its root identity.
    pub fn check_with_policy(&self, policy: SourcePolicy) -> Result<(), Diagnostic> {
        let project = self.load_with_policy(policy)?;
        process_loaded_project(self.path(), &project, false)
            .map(|_| ())
            .map_err(Diagnostic::from_compile)
    }

    /// Compile the selected qrate through the same independent source/IR checks.
    pub fn compile_with_policy(&self, policy: SourcePolicy) -> Result<AcceptedProgram, Diagnostic> {
        let project = self.load_with_policy(policy)?;
        Ok(process_loaded_project(self.path(), &project, true)
            .map_err(Diagnostic::from_compile)?
            .expect("required entry was compiled"))
    }
}

impl Project {
    /// Check the already captured source and edition without rereading its files.
    pub fn check_report_with_kernel(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<ProjectCheckReport, Diagnostic> {
        self.check_report_with_related(kernel)
            .map_err(|failure| failure.diagnostic)
    }

    /// Check the project and retain declaration locations for source diagnostics.
    pub fn check_report_with_related(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<ProjectCheckReport, DiagnosticWithRelated> {
        let (kernel, decisions) = kernel.recording();
        let result = self.prepare_for_command(CheckScope::Project, &kernel)?;
        Ok(ProjectCheckReport::new(result, decisions.summary()))
    }

    /// Check all original source, then concrete roots needed by main only.
    /// This does not check unrelated concrete obligations or accept a library.
    pub fn check_entry_with_related(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<ProjectCheckReport, DiagnosticWithRelated> {
        let (kernel, decisions) = kernel.recording();
        let result = self.prepare_for_command(CheckScope::Entry, &kernel)?;
        Ok(ProjectCheckReport::new(result, decisions.summary()))
    }

    /// Compile the same captured project with its explicit, matching native context.
    pub fn compile_with_kernel(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<AcceptedProgram, Diagnostic> {
        self.compile_with_related(kernel)
            .map_err(|failure| failure.diagnostic)
    }

    /// Compile the project and retain declaration locations for source diagnostics.
    pub fn compile_with_related(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<AcceptedProgram, DiagnosticWithRelated> {
        Ok(self
            .prepare_for_command(CheckScope::ExecutableProject, kernel)?
            .entry
            .expect("required entry was compiled"))
    }

    /// Compile main and its concrete dependencies after full source checks.
    pub fn compile_entry_with_related(
        &self,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<AcceptedProgram, DiagnosticWithRelated> {
        Ok(self
            .prepare_for_command(CheckScope::Entry, kernel)?
            .entry
            .expect("required entry was compiled"))
    }

    fn prepare_for_command(
        &self,
        scope: CheckScope,
        kernel: &crate::interchange::native::Kernel,
    ) -> Result<ProjectResult, DiagnosticWithRelated> {
        let mut declaration = None;
        process_loaded_project_recording(&self.root, self, scope, Some(kernel), &mut declaration)
            .map_err(|error| DiagnosticWithRelated {
                diagnostic: Diagnostic::from_compile(error),
                declaration,
            })
    }
}

fn process_loaded_project(
    root: &Path,
    project: &Project,
    require_entry: bool,
) -> Result<Option<AcceptedProgram>, CompileError> {
    process_loaded_project_with_kernel(root, project, require_entry, None)
}

fn process_loaded_project_with_kernel(
    root: &Path,
    project: &Project,
    require_entry: bool,
    kernel: Option<&crate::interchange::native::Kernel>,
) -> Result<Option<AcceptedProgram>, CompileError> {
    process_loaded_project_details(root, project, require_entry, kernel).map(|result| result.entry)
}

#[derive(Clone, Copy, PartialEq)]
enum CheckScope {
    Project,
    ExecutableProject,
    Entry,
}

struct ProjectResult {
    entry_only: bool,
    entry: Option<AcceptedProgram>,
    effects: BTreeMap<String, super::effects::FunctionEffect>,
    concrete_local_roots: usize,
    concrete_bundled_roots: usize,
}

/// Immutable interface facts bound to the source collection actually checked.
/// These facts grant no execution handle, arbitrary Meaning or access evidence.
#[derive(Clone, Debug)]
pub struct ProjectEffects {
    project: Project,
    functions: BTreeMap<String, super::effects::FunctionEffect>,
}

impl ProjectEffects {
    /// Inspect the implementation principal, assertion and checked public effect.
    /// `inferred()` is diagnostic/internal information; external callers and
    /// host-selected public providers must use `public_effect()` for eligibility.
    /// These facts confer no native acceptance, Meaning or operation access.
    pub fn function_effect(&self, path: &str) -> Option<super::effects::FunctionEffect> {
        self.functions.get(path).copied()
    }

    /// The checked exported effect of a public source declaration.
    /// Private, absent or unchecked declarations have no exported contract.
    /// This grants no inverse/control, Meaning, cleanup or execution evidence.
    pub fn public_function_effect(&self, path: &str) -> Option<crate::ir::Effect> {
        self.function_effect(path)?.public_effect()
    }

    /// Render checked public contracts and private inferred diagnostics from
    /// the retained source. Basis/Meaning declarations have no quantum fact.
    pub fn documentation(&self, module: &str) -> Option<Result<String, super::parser::ParseError>> {
        self.project.modules.get(module).map(|source| {
            super::documentation::render_checked_markdown(&source.source, |name| {
                self.function_effect(&format!("{module}::{name}"))
            })
        })
    }
}

/// Derive interface facts through the same whole-project source checks and
/// native verification of concrete functions as `check_project_with_kernel`.
/// Generic body facts remain conditional on their checked source premises.
pub fn project_effects_with_kernel(
    root: &Path,
    policy: SourcePolicy,
    kernel: &crate::interchange::native::Kernel,
) -> Result<ProjectEffects, Diagnostic> {
    let project = Project::load_detailed_with_policy(root, policy)
        .map_err(|failure| failure.into_diagnostic())?;
    let result = process_loaded_project_details(root, &project, false, Some(kernel))
        .map_err(Diagnostic::from_compile)?;
    Ok(ProjectEffects {
        project,
        functions: result.effects,
    })
}

struct PreparedSource<'ast> {
    checked: check::CheckedProgram,
    occurrences: OccurrencesForest<'ast>,
    interface_naturals: BTreeMap<Key, check::plans::InterfaceNaturals>,
}

fn validate_original_edition(project: &Project) -> Result<(), CompileError> {
    project.validate_edition_context().map_err(|failure| {
        let (line, column) = failure.diagnostic_coordinates().unwrap_or((0, 0));
        CompileError {
            counterexample: None,
            boundary: None,
            code: ErrorCode::Project,
            path: failure.error.path,
            span: failure.error.span,
            line,
            column,
            message: failure.error.message,
        }
    })
}

fn capture_original_plans<'ast>(
    originals: Originals<'ast>,
    resolution: &super::resolve::Resolution,
    interfaces: &BTreeMap<Key, Interface>,
    helpers: &check::StaticHelpers,
    indices: &mut BTreeMap<Key, super::resolve::locals::Index<'ast>>,
    budget: &check::Budget,
    nominals: &check::NominalTypes,
) -> check::Result<(
    OccurrencesForest<'ast>,
    BTreeMap<Key, check::plans::InterfaceNaturals>,
)> {
    let mut interface_naturals = BTreeMap::new();
    // Capture every signature before moving any original occurrence
    // association out of the common checker's indices.
    budget.charge(Span::default(), interfaces.len())?;
    for id in interfaces.keys() {
        let record = resolution.declaration(*id);
        let declaration = &originals
            .module(&record.name.0)
            .expect("original module")
            .ast
            .decls[record.ast_index];
        let original = check::plans::capture_interface_naturals_budgeted(
            check::plans::InterfaceNaturalContext {
                owner: *id,
                declaration,
                resolution,
                interfaces,
                indices,
                helpers,
                budget,
                nominals,
            },
        )
        .map_err(|error| error.in_module(&record.name.0))?;
        budget
            .charge(declaration.span, 1)
            .map_err(|error| error.in_module(&record.name.0))?;
        interface_naturals.insert(*id, original);
    }
    let mut occurrences = OccurrencesForest::default();
    for (id, index) in indices {
        let declaration = resolution.declaration(*id);
        let span = originals
            .module(&declaration.name.0)
            .expect("original module")
            .ast
            .decls[declaration.ast_index]
            .span;
        occurrences
            .insert_budgeted(index.take_occurrences(), span, &mut |span, cells| {
                budget.charge(span, cells)
            })
            .map_err(|error| error.in_module(&declaration.name.0))?;
    }
    Ok((occurrences, interface_naturals))
}

/// Test-only original-source preparation for inspecting an untrusted producer.
/// It retains the full common judgment and original occurrence plans, and
/// grants no native acceptance. Production preparation keeps its own gate.
#[cfg(test)]
fn prepare_untrusted_source_test<'ast>(
    root: &Path,
    project: &'ast Project,
) -> Result<PreparedSource<'ast>, CompileError> {
    validate_original_edition(project)?;
    let (checked, (occurrences, interface_naturals)) = check::program_with_sources(
        project
            .modules
            .iter()
            .map(|(name, module)| (name.as_str(), &module.ast))
            .collect(),
        project
            .modules
            .iter()
            .map(|(name, module)| (name.as_str(), module.source.as_str()))
            .collect(),
        SourceLimits::finite(),
        |resolution, interfaces, helpers, _, _, indices, budget, nominals| {
            capture_original_plans(
                project.into(),
                resolution,
                interfaces,
                helpers,
                indices,
                budget,
                nominals,
            )
        },
    )
    .map_err(|error| source_error(project, root, error))?;
    Ok(PreparedSource {
        checked,
        occurrences,
        interface_naturals,
    })
}

#[cfg(test)]
fn prepare_original_source<'ast>(
    root: &Path,
    project: &'ast Project,
) -> Result<PreparedSource<'ast>, CompileError> {
    prepare_original_source_recording(root, project, &mut None)
}

fn prepare_original_source_recording<'ast>(
    root: &Path,
    project: &'ast Project,
    related: &mut Option<Box<SourceLocation>>,
) -> Result<PreparedSource<'ast>, CompileError> {
    validate_original_edition(project)?;
    // Public Project fields can be mutated by a caller. Reconstruct the entire
    // original judgment and occurrence association on every operation.
    prepare_borrowed_originals_recording(project.into(), SourceLimits::finite(), related).map_err(
        |mut error| {
            if error.path == project.root {
                error.path = root.to_owned();
            }
            error
        },
    )
}

fn prepare_borrowed_originals(
    originals: Originals<'_>,
    limits: SourceLimits,
) -> Result<PreparedSource<'_>, CompileError> {
    prepare_borrowed_originals_recording(originals, limits, &mut None)
}

fn prepare_borrowed_originals_recording<'ast>(
    originals: Originals<'ast>,
    limits: SourceLimits,
    related: &mut Option<Box<SourceLocation>>,
) -> Result<PreparedSource<'ast>, CompileError> {
    let (source, (occurrences, interface_naturals)) = check::program_with_sources(
        originals
            .modules()
            .map(|(name, module)| (name, module.ast))
            .collect(),
        originals
            .modules()
            .map(|(name, module)| (name, module.source))
            .collect(),
        limits,
        |resolution, interfaces, helpers, _, _, indices, budget, nominals| {
            capture_original_plans(
                originals, resolution, interfaces, helpers, indices, budget, nominals,
            )
        },
    )
    .map_err(|error| {
        *related = error
            .related_declaration
            .as_deref()
            .and_then(|(name, span)| {
                let module = originals.module(name)?;
                let path = module.path?.to_path_buf();
                let (line, column) = coordinates(module.source, *span)?;
                Some(Box::new(SourceLocation {
                    path,
                    span: *span,
                    line,
                    column,
                }))
            });
        originals.error(error)
    })?;
    Ok(PreparedSource {
        checked: source,
        occurrences,
        interface_naturals,
    })
}

fn process_loaded_project_details(
    root: &Path,
    project: &Project,
    require_entry: bool,
    kernel: Option<&crate::interchange::native::Kernel>,
) -> Result<ProjectResult, CompileError> {
    let scope = if require_entry {
        CheckScope::ExecutableProject
    } else {
        CheckScope::Project
    };
    process_loaded_project_recording(root, project, scope, kernel, &mut None)
}

fn process_loaded_project_recording(
    root: &Path,
    project: &Project,
    scope: CheckScope,
    kernel: Option<&crate::interchange::native::Kernel>,
    related: &mut Option<Box<SourceLocation>>,
) -> Result<ProjectResult, CompileError> {
    let PreparedSource {
        checked: mut source,
        occurrences,
        interface_naturals,
    } = prepare_original_source_recording(root, project, related)?;
    let entry = source.resolution.qualified("main::main").ok();
    let entry_only = scope == CheckScope::Entry;
    let closure = entry_only.then(|| source.entry_closure(entry, []));
    if let Some(closure) = &closure {
        source.select_concrete(closure);
    }
    let declarations: BTreeMap<_, _> = source
        .resolution
        .declarations()
        .filter(|(id, _)| {
            closure
                .as_ref()
                .is_none_or(|scope| scope.declarations.contains(id))
        })
        .map(|(id, declaration)| {
            (
                id,
                &project.modules[&declaration.name.0].ast.decls[declaration.ast_index],
            )
        })
        .collect();
    // These are located pending concrete obligations, not proof discharges.
    // Concrete lowering/evidence gates remain responsible when instantiated.
    for (id, declaration) in &declarations {
        if declaration.kind == FnKind::Static {
            continue;
        }
        if let Err((span, message)) = profile::check(declaration, &source.interfaces[id]) {
            return Err(source_error(
                project,
                root,
                SourceError::new("unsupported", span, message)
                    .in_module(&source.resolution.declaration(*id).name.0),
            ));
        }
    }
    let locals = Forest::from_occurrences(occurrences);
    let kernel = kernel
        .cloned()
        .map(Ok)
        .unwrap_or_else(|| crate::interchange::native::Kernel::selected(project.edition()))
        .map_err(|error| CompileError {
            counterexample: None,
            boundary: None,
            code: ErrorCode::Project,
            path: root.into(),
            span: Span::default(),
            line: 1,
            column: 1,
            message: error.to_string(),
        })?;
    if kernel.edition() != project.edition() {
        return Err(CompileError {
            counterexample: None,
            boundary: None,
            code: ErrorCode::Project,
            path: root.into(),
            span: Span::default(),
            line: 1,
            column: 1,
            message: "selected native kernel edition differs from the captured project edition"
                .into(),
        });
    }
    let mut compiler = Compiler {
        kernel,
        originals: project.into(),
        source,
        interface_naturals,
        declarations,
        force_typed_root: false,
        schedule_sites: Default::default(),
        selected_work: None,
        selected_entry: None,
        selected_calls: 0,
        checked_static_calls: BTreeMap::new(),
        checked_mixed_control_calls: BTreeSet::new(),
        locals,
        basis: BTreeMap::new(),
        deferred_nominal_tables: BTreeSet::new(),
        nominal_basis_roots: BTreeSet::new(),
        nominal_meaning_roots: BTreeSet::new(),
        checked: BTreeMap::new(),
        runtime_signatures: BTreeMap::new(),
        carrier_descriptions: Vec::new(),
        function_evidence: BTreeMap::new(),
        instrument_evidence: BTreeMap::new(),
        source_rows: BTreeMap::new(),
        source_sets: BTreeMap::new(),
        pure_equations: Vec::new(),
        computed_normalizations: Vec::new(),
        meanings: BTreeMap::new(),
        providers: BTreeMap::new(),
        instances: vec![],
        concrete_context: instances::Context::new(entry_only),
        dormant_static_spans: BTreeMap::new(),
        dormant_sites_by_owner: None,
        work: 0,
        checking: None,
        exact_work: crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK)
            .for_entry_checks(entry_only),
        closed_meanings: BTreeMap::new(),
    };
    if let Some((entry, decl)) =
        entry.and_then(|id| compiler.declarations.get(&id).map(|decl| (id, *decl)))
    {
        if decl.kind == FnKind::Static {
            return Err(compiler.error(
                "main",
                decl.span,
                ErrorCode::InvalidEntry,
                "a static Nat helper cannot be a runtime entry",
            ));
        }
        let (_, result) = compiler.signature(&entry)?;
        if matches!(decl.kind, FnKind::Classical | FnKind::Meaning)
            || !decl.params.is_empty()
            || !decl.static_params.is_empty()
            || !result.classical()
        {
            return Err(compiler.error(
                "main",
                decl.span,
                ErrorCode::InvalidEntry,
                "main must be an ordinary fn main() with a closed classical result",
            ));
        }
    } else if scope != CheckScope::Project {
        return Err(CompileError {
            counterexample: None,
            boundary: None,
            code: ErrorCode::InvalidEntry,
            path: root.join("main.qli"),
            span: Span::default(),
            line: 1,
            column: 1,
            message: format!(
                "expected ordinary fn main() with a closed classical result{}",
                project
                    .qrate_directory_hint("main", super::project::RootCommand::Source)
                    .unwrap_or_default()
            ),
        });
    }
    // All original classical bodies have been checked. Only finite-table
    // consumers need to enumerate their domains.
    let requests = compiler.kernel.project_requests();
    let mut exact_checks = work::BodyWork::default();
    let main =
        check_project_bodies(&mut compiler, entry, &mut exact_checks).map_err(|mut failure| {
            if let Some(error) = requests
                .transport_error()
                .filter(|_| failure.code != ErrorCode::Project)
            {
                failure.code = ErrorCode::Project;
                failure.message = error.to_string();
            }
            if failure.code == ErrorCode::Limit {
                *related = compiler.concrete_context.expansion_site.take();
                exact_checks.describe_exact_limit(&compiler, &mut failure);
            }
            failure
        })?;
    let effects = compiler
        .source
        .effects
        .iter()
        .map(|(key, fact)| (compiler.source.resolution.path(*key), *fact))
        .collect();
    compiler.charge("main", Span::default(), compiler.instrument_evidence.len())?;
    requests.finish().map_err(|error| {
        compiler.error(
            "main",
            Span::default(),
            ErrorCode::Project,
            error.to_string(),
        )
    })?;
    let (concrete_local_roots, concrete_bundled_roots) =
        compiler
            .checked
            .keys()
            .fold((0, 0), |(local, bundled), key| {
                let module = &compiler.source.resolution.declaration(*key).name.0;
                match project.modules[module].origin {
                    super::project::ModuleOrigin::Local => (local + 1, bundled),
                    super::project::ModuleOrigin::Bundled => (local, bundled + 1),
                }
            });
    Ok(ProjectResult {
        entry_only,
        entry: main.map(|program| {
            program
                .retain_instruments(compiler.instrument_evidence.into_values().collect())
                .retain_pure_equations(compiler.pure_equations)
                .retain_computed_normalizations(compiler.computed_normalizations)
        }),
        effects,
        concrete_local_roots,
        concrete_bundled_roots,
    })
}

fn check_project_bodies(
    compiler: &mut Compiler<'_>,
    entry: Option<Key>,
    exact_checks: &mut work::BodyWork,
) -> Result<Option<AcceptedProgram>, CompileError> {
    compiler.classify_classical_definitions(None)?;
    compiler.plan_original_tables(None)?;
    let mut main = None;
    for ordinal in 0..compiler.source.dependency_order.len() {
        let key = compiler.source.dependency_order[ordinal];
        compiler.checking = Some(key);
        let _frame = compiler.work_frame(key);
        if compiler.declarations[&key].kind == FnKind::Meaning {
            compiler.concrete_context.body_work.active = Some((key, compiler.work));
            let before = compiler.exact_work.remaining();
            let result = compiler.compile_meaning(&key);
            exact_checks.record_exact(compiler, key, before, result.is_ok());
            compiler.concrete_context.body_work.finish(compiler.work);
            result?;
            continue;
        }
        if compiler.declarations[&key].static_params.is_empty()
            && !matches!(
                compiler.declarations[&key].kind,
                FnKind::Classical | FnKind::Meaning
            )
        {
            compiler.concrete_context.body_work.active = Some((key, compiler.work));
            let before = compiler.exact_work.remaining();
            let result = lower::lower_function(compiler, &key);
            exact_checks.record_exact(compiler, key, before, result.is_ok());
            compiler.concrete_context.body_work.finish(compiler.work);
            let program = result?;
            if Some(key) == entry {
                main = Some(program.clone());
            }
            compiler.checked.insert(key, program);
        }
    }
    compiler.checking = None;
    compiler.check_dormant_operations()?;
    compiler.check_dormant_controls()?;
    compiler.check_dormant_function_contracts()?;
    compiler.drain_decreasing_calls()?;
    Ok(main)
}

fn source_error<'a>(
    originals: impl Into<Originals<'a>>,
    root: &Path,
    error: SourceError,
) -> CompileError {
    let originals = originals.into();
    let code = match error.code {
        "name" => ErrorCode::UnknownName,
        "cycle" => ErrorCode::RecursiveCall,
        "arity" | "static-arity" => ErrorCode::Arity,
        "type" | "size" | "static" | "shadow" => ErrorCode::TypeMismatch,
        "ownership" | "binding" => ErrorCode::Ownership,
        "effect" => ErrorCode::Effect,
        "access" => ErrorCode::Capability,
        "contract" => ErrorCode::Contract,
        "unsupported" => ErrorCode::Unsupported,
        "limit" => ErrorCode::Limit,
        _ => ErrorCode::Project,
    };
    let (path, line, column) = error
        .module
        .as_ref()
        .and_then(|name| originals.module(name).map(|module| (name, module)))
        .map_or_else(
            || (root.to_path_buf(), 1, 1),
            |(name, module)| {
                let (line, column) = coordinates(module.source, error.span).unwrap_or((0, 0));
                (
                    module
                        .path
                        .map_or_else(|| PathBuf::from(name), Path::to_path_buf),
                    line,
                    column,
                )
            },
        );
    CompileError {
        counterexample: None,
        boundary: error.boundary,
        code,
        path,
        span: error.span,
        line,
        column,
        message: error.message,
    }
}

#[cfg(test)]
mod empty_register_tests {
    use super::*;
    use crate::contract::instrument::ResultAtom;

    #[test]
    fn complete_instrument_result_schema_preserves_empty_register_unit_and_owner_tags() {
        let input = Ty::quantum(Ty::empty_bits());
        let output = Ty::tuple(vec![
            Ty::empty_bits(),
            Ty::bit(),
            Ty::unit(),
            Ty::quantum(Ty::empty_bits()),
        ]);
        let signature = crate::frontend::instrument::signature(
            &[input],
            &output,
            |_| Some(0),
            &mut crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK),
        )
        .unwrap();
        assert_eq!(signature.input, crate::contract::BasisType::Bits(0));
        assert_eq!(
            signature.result,
            vec![
                ResultAtom::Tuple(4),
                ResultAtom::Bits(0),
                ResultAtom::Bit,
                ResultAtom::Unit,
                ResultAtom::Quantum(crate::contract::BasisType::Bits(0)),
            ]
        );
        assert_ne!(Ty::empty_bits(), Ty::unit());
        assert_eq!(Ty::empty_bits().to_string(), "Bits<0>");
        assert_eq!(
            Ty::quantum(Ty::empty_bits()).runtime().to_string(),
            "Q<Bits<0>>"
        );
    }
}

#[cfg(test)]
mod snapshot_tests {
    use super::*;
    use crate::frontend::project::{ModuleOrigin, SourceModule};

    #[test]
    fn source_preparation_rejects_a_substituted_edition_inventory() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/bell");
        let original = Project::load_with_policy(&root, SourcePolicy::default()).unwrap();
        assert!(prepare_original_source(&root, &original).is_ok());
        for mutation in 0..5 {
            let mut changed = original.clone();
            match mutation {
                0 => changed.root.push("replacement"),
                1 => changed
                    .modules
                    .get_mut("main")
                    .unwrap()
                    .path
                    .push("replacement"),
                2 => changed.modules.get_mut("main").unwrap().origin = ModuleOrigin::Bundled,
                3 => {
                    changed.modules.remove("std::transform");
                }
                _ => {
                    changed
                        .modules
                        .insert("other".into(), changed.modules["main"].clone());
                }
            }
            let failure = prepare_original_source(&root, &changed).err().unwrap();
            assert_eq!(failure.code, ErrorCode::Project);
            assert!(
                failure.message.contains("captured edition context"),
                "{failure}"
            );
            assert!(changed.module_manifest("main").is_none() || mutation >= 3);
        }
    }

    fn project(extra: usize) -> Project {
        let mut modules = BTreeMap::new();
        for (name, bytes) in [("main", 100_000), ("unrelated", extra)] {
            let source = "p".repeat(bytes);
            modules.insert(
                name.into(),
                SourceModule {
                    name: name.into(),
                    path: PathBuf::from(format!("{name}.qli")),
                    source,
                    ast: Module {
                        no_implicit_prelude: false,
                        type_decls: vec![],
                        uses: vec![],
                        decls: vec![],
                        span: Span::default(),
                    },
                    imports: BTreeMap::new(),
                    origin: ModuleOrigin::Local,
                },
            );
        }
        Project {
            edition_context: crate::frontend::project::ProjectEdition::Explicit(
                crate::edition::Edition::E2026,
            ),
            root: PathBuf::new(),
            modules,
        }
    }

    pub(super) fn compiler(project: &Project) -> Compiler<'_> {
        let PreparedSource {
            checked: source,
            occurrences,
            interface_naturals,
        } = prepare_original_source(Path::new("main.qli"), project)
            .expect("valid test source judgment");
        let declarations = source
            .resolution
            .declarations()
            .map(|(id, record)| {
                (
                    id,
                    &project.modules[&record.name.0].ast.decls[record.ast_index],
                )
            })
            .collect();
        Compiler {
            kernel: crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026)
                .expect("explicit test kernel"),
            originals: project.into(),
            source,
            interface_naturals,
            declarations,
            force_typed_root: false,
            schedule_sites: Default::default(),
            selected_work: None,
            selected_entry: None,
            selected_calls: 0,
            checked_static_calls: BTreeMap::new(),
            checked_mixed_control_calls: BTreeSet::new(),
            locals: Forest::from_occurrences(occurrences),
            basis: BTreeMap::new(),
            deferred_nominal_tables: BTreeSet::new(),
            nominal_basis_roots: BTreeSet::new(),
            nominal_meaning_roots: BTreeSet::new(),
            checked: BTreeMap::new(),
            runtime_signatures: BTreeMap::new(),
            carrier_descriptions: Vec::new(),
            function_evidence: BTreeMap::new(),
            instrument_evidence: BTreeMap::new(),
            source_rows: BTreeMap::new(),
            source_sets: BTreeMap::new(),
            pure_equations: Vec::new(),
            computed_normalizations: Vec::new(),
            meanings: BTreeMap::new(),
            providers: BTreeMap::new(),
            instances: vec![],
            concrete_context: instances::Context::default(),
            dormant_static_spans: BTreeMap::new(),
            dormant_sites_by_owner: None,
            work: 0,
            checking: None,
            exact_work: crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK),
            closed_meanings: BTreeMap::new(),
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn constructed_ordinary_parameter_patterns_use_runtime_binding_rules() {
        let source = "unitary fn keep(u: Unit) -> Unit { () }";
        for kind in [PatternKind::Tuple(vec![]), PatternKind::Wildcard] {
            let mut project = project(0);
            let module = project.modules.get_mut("main").unwrap();
            module.source = source.into();
            module.ast = crate::frontend::parser::parse_module(source).unwrap();
            let parameter = &mut module.ast.decls[0].params[0];
            parameter.pattern.kind = kind;
            assert!(
                process_loaded_project(Path::new("main.qli"), &project, false)
                    .expect("constructed ordinary Unit pattern")
                    .is_none()
            );
        }
        let source = "unitary fn keep(q: Q<Bit>) -> Q<Bit> { q }";
        for (kind, code, message) in [
            (
                PatternKind::Tuple(vec![]),
                ErrorCode::TypeMismatch,
                "empty pattern requires ordinary Unit",
            ),
            (
                PatternKind::Wildcard,
                ErrorCode::Ownership,
                "wildcard would discard quantum ownership",
            ),
        ] {
            let mut project = project(0);
            let module = project.modules.get_mut("main").unwrap();
            module.source = source.into();
            module.ast = crate::frontend::parser::parse_module(source).unwrap();
            let parameter = &mut module.ast.decls[0].params[0];
            let span = parameter.pattern.span;
            parameter.pattern.kind = kind;
            let error = process_loaded_project(Path::new("main.qli"), &project, false)
                .expect_err("constructed pattern cannot eliminate a quantum owner");
            assert_eq!(error.code, code);
            assert_eq!(error.path, PathBuf::from("main.qli"));
            assert_eq!(error.span, span);
            assert!(error.message.contains(message));
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn ir_narrowing_reports_overflow_at_the_original_source_without_wrapping() {
        let project = project(0);
        let compiler = compiler(&project);
        let span = Span::new(10, 12);
        for field in ["input width", "split width", "phase label"] {
            for value in [256, 65536, usize::MAX] {
                let error = compiler.narrow_u8("main", span, value, field).unwrap_err();
                assert_eq!(error.code, ErrorCode::Limit);
                assert_eq!(error.span, span);
                assert!(error.message.contains(field));
                assert!(error.message.contains(&value.to_string()));
                assert!(error.message.contains("no truncation"));
            }
            for value in [0, 12, 255] {
                assert_eq!(
                    usize::from(compiler.narrow_u8("main", span, value, field).unwrap()),
                    value
                );
            }
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn retained_source_bytes_are_charged_once_for_256_receipts() {
        for extra in [0, 25_003] {
            let project = project(extra);
            let mut compiler = compiler(&project);
            let mut snapshots = Vec::new();
            for i in 0..256 {
                // Different closures share the exact same interned main record.
                let names = if i % 2 == 0 {
                    vec!["main".to_owned()]
                } else {
                    vec!["main".to_owned(), "unrelated".to_owned()]
                };
                snapshots.push(
                    compiler
                        .retain_source_modules("main", Span::default(), names)
                        .unwrap(),
                );
            }
            assert!(
                compiler.work < 150_000 + extra,
                "source bytes were recopied across closures"
            );
            assert!(
                snapshots
                    .iter()
                    .all(|source| Arc::ptr_eq(&source[0], &snapshots[0][0]))
            );
            assert_eq!(snapshots[0][0].1, project.modules["main"].source);
            assert_ne!(
                snapshots[0][0].1.as_ptr(),
                project.modules["main"].source.as_ptr()
            );
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn the_initial_snapshot_is_bounded_before_copying_even_at_the_work_boundary() {
        let project = project(25_003);
        let names = vec!["main".to_owned(), "unrelated".to_owned()];
        let mut probe = compiler(&project);
        probe
            .retain_source_modules("main", Span::default(), names.clone())
            .unwrap();
        let required = probe.work;
        let mut accepted = compiler(&project);
        accepted.work = MAX_WORK - required;
        accepted
            .retain_source_modules("main", Span::default(), names.clone())
            .unwrap();
        assert_eq!(accepted.work, MAX_WORK);
        let mut rejected = compiler(&project);
        rejected.work = MAX_WORK - required + 1;
        let error = rejected
            .retain_source_modules("main", Span::default(), names)
            .unwrap_err();
        assert_eq!(error.code, ErrorCode::Limit);
        assert!(error.message.contains("charged once"));
        assert!(rejected.source_rows.is_empty());
        assert!(rejected.source_sets.is_empty());
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn metadata_storage_limits_are_preflighted_before_the_source_copy() {
        // Keep each constructed source collection within the common judgment's
        // work budget, while exceeding the independent snapshot metadata bound.
        // In the aggregate case, names alone must not exhaust source checking
        // before retained_sources can exercise its complete-byte preflight.
        for (count, name_bytes, extra_source, message) in [
            (127, 4, 0, "at most 128 source modules"),
            (1, 4097, 0, "4096-byte limit"),
            (100, 4096, 550_000, "1 MiB including module names"),
        ] {
            let mut project = project(extra_source);
            let mut empty = project.modules["main"].clone();
            empty.source.clear();
            for index in 0..count {
                let name = format!("{index:03}{}", "n".repeat(name_bytes - 3));
                project.modules.insert(name, empty.clone());
            }
            let mut compiler = compiler(&project);
            let names = project.modules.keys().cloned().collect();
            let error = compiler
                .retain_source_modules("main", Span::default(), names)
                .unwrap_err();
            assert_eq!(error.code, ErrorCode::Limit);
            assert!(error.message.contains(message), "{error}");
            assert!(compiler.source_rows.is_empty());
            assert!(compiler.source_sets.is_empty());
        }
    }
}
