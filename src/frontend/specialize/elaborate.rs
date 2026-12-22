//! Untrusted concrete, source-order ownership proposal. No verified IR is made.
use super::ast::{self, *};
use super::primitive::{Primitive, Size, TypeRule, TypeShape, dependent_output};
use super::{BasisBinding, Error, Instantiation, ParsedProgram, Result, Span};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CALLS: usize = 1_024;
const MAX_FOLDS: usize = 1_024;
const MAX_DEPTH: usize = 16;
const MAX_STEPS: usize = 10_000;
const MAX_CELLS: usize = 100_000;
// Label evaluation of all coherent tables in one proposal. Each table row
// also has its own MAX_STEPS allowance.
const MAX_BASIS_STEPS: usize = 1_000_000;

/// A call view borrows resolved source occurrences without cloning their trees.
struct RuntimeCall<'a> {
    name: &'a Reference,
    arguments: &'a [Argument],
    inputs: RuntimeInputs<'a>,
    span: Span,
}

enum RuntimeInputs<'a> {
    Expressions(&'a [Expr]),
    Values(Vec<SourceValue>),
}
impl RuntimeInputs<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Expressions(v) => v.len(),
            Self::Values(v) => v.len(),
        }
    }
    fn evaluate(
        self,
        builder: &mut Builder<'_>,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Vec<SourceValue>> {
        match self {
            Self::Expressions(inputs) => inputs
                .iter()
                .map(|e| builder.expr(e, scope, frame, depth))
                .collect(),
            Self::Values(values) => Ok(values),
        }
    }
}

mod basis;
mod places;

/// A typed untrusted adapter step, implemented only by existing structural IR.
/// `start..end` refers to the current ordered parent, not physical addresses.
#[derive(Clone, Copy, Debug)]
pub(super) struct PlacePartition {
    pub(super) taking: bool,
    pub(super) width: u32,
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) bit: bool,
}
impl PlacePartition {
    fn selected_type(self) -> SourceType {
        SourceType::quantum(if self.bit {
            SourceType::bit()
        } else {
            SourceType::bits(self.end - self.start)
        })
    }
}

use crate::frontend::effects::{EffectContext, effect_at};
use crate::frontend::resolve::{DefId, Target};
use crate::frontend::types::Kind as TypeKind;
use std::sync::Arc;

pub(super) const OBSERVING_CONTRACT_PROFILE: &str = "the native observing function-contract profile requires actual Observe bodies with observation history for both functions; a conservative public Observe bound cannot reclassify Unitary/Isometry Raw artifacts";

/// Concrete exact source tree. Unit/Bit/Bits kind tags are shared by ordinary and
/// quantum leaves; `is_quantum` retains their distinct ownership category.
/// Its private shared representation makes Q explicit; no constructor is public.
pub type SourceType = crate::frontend::types::Type<u32>;
impl SourceType {
    fn value_cells(&self) -> usize {
        self.cells() + 1 + self.fields().iter().map(Self::value_cells).sum::<usize>()
    }
    pub fn kind(&self) -> &'static str {
        match &self.kind {
            TypeKind::Q(basis) => match basis.kind {
                TypeKind::Unit => "unit",
                TypeKind::Bit => "bit",
                TypeKind::Bits(_) => "bits",
                TypeKind::Tuple(_) => "tuple",
                TypeKind::Q(_) => unreachable!("nested Q is not a basis"),
                TypeKind::Parameter(_) => "unresolved",
                TypeKind::Nominal(_) => "nominal",
            },
            TypeKind::Bit => "bit",
            TypeKind::Bits(_) => "bits",
            TypeKind::Tuple(_) => "tuple",
            TypeKind::Unit => "unit",
            TypeKind::Parameter(_) => "unresolved",
            TypeKind::Nominal(_) => "nominal",
        }
    }
    pub fn width(&self) -> Option<u32> {
        match &self.kind {
            TypeKind::Bit => Some(1),
            TypeKind::Bits(n) => Some(*n),
            TypeKind::Q(basis) => basis.basis_width(),
            TypeKind::Tuple(_) => None,
            TypeKind::Unit => Some(0),
            TypeKind::Parameter(_) | TypeKind::Nominal(_) => None,
        }
    }
    pub fn fields(&self) -> &[SourceType] {
        self.tuple_fields().unwrap_or(&[])
    }
    pub fn is_quantum(&self) -> bool {
        self.is_quantum_owner()
    }
    fn quantum_width(&self) -> usize {
        if self.is_quantum() {
            self.width().unwrap() as usize
        } else {
            self.fields().iter().map(Self::quantum_width).sum()
        }
    }
    fn cells(&self) -> usize {
        self.owner_shape_size()
            .nodes
            .max(self.storage_size(4096, 64).map_or(4097, |size| size.nodes))
    }
}
fn bit() -> SourceType {
    SourceType::quantum(SourceType::bit())
}
fn tuple(fields: Vec<SourceType>) -> SourceType {
    SourceType::tuple(fields)
}

/// Quantum owner or copyable classical value in one definition's local namespace.
/// Tuples retain ordered fields and do not introduce a further owner identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceValue {
    ty: SourceType,
    identity: Option<u32>,
    fields: Vec<SourceValue>,
}
impl SourceValue {
    fn cells(&self) -> usize {
        self.ty.cells() + 1 + self.fields.iter().map(Self::cells).sum::<usize>()
    }
    pub fn ty(&self) -> &SourceType {
        &self.ty
    }
    pub fn identity(&self) -> Option<u32> {
        self.identity
    }
    pub fn fields(&self) -> &[SourceValue] {
        &self.fields
    }
    fn unit() -> Self {
        Self {
            ty: SourceType::unit(),
            identity: None,
            fields: Vec::new(),
        }
    }
    fn tuple(fields: Vec<Self>) -> Self {
        Self {
            ty: tuple(fields.iter().map(|v| v.ty.clone()).collect()),
            identity: None,
            fields,
        }
    }
}

/// A retained transparent provider or immutable ordered operation tree.
#[derive(Clone, Debug)]
pub struct SourceOperation {
    kind: OperationKind,
    // Source eligibility is captured where the provider is selected. Actual
    // body effects below remain independent artifact classification.
    source_effect: Effect,
    pub(super) meanings: Arc<[ExplicitMeaning]>,
    module: String,
    span: Span,
    repetitions: u32,
    // Expanded constructor cells bound key/replay traversal even when the
    // immutable representation shares a subtree through multiple arguments.
    constructor_cells: usize,
}
#[derive(Clone, Debug)]
pub(super) struct ExplicitMeaning {
    pub id: DefId,
    pub span: Span,
    pub module: String,
}
#[derive(Clone, Debug)]
enum OperationKind {
    Definition(usize),
    Repeat(u32, Box<SourceOperation>),
    Constructed(Arc<ConstructedOperation>),
}
#[derive(Clone, Debug)]
pub(super) struct OperationPorts {
    pub input: SourceType,
    pub output: SourceType,
    pub effect: Effect,
    pub peak: usize,
}
#[derive(Clone, Debug)]
struct ConstructedOperation {
    constructor: OperationConstructor,
    children: Vec<SourceOperation>,
    ports: OperationPorts,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum OperationKey {
    Definition(usize),
    Repeat(u32, Box<OperationKey>),
    Constructed(OperationConstructor, Vec<OperationKey>),
    Requested(Vec<DefId>, Box<OperationKey>),
    SourceEffect(Effect, Box<OperationKey>),
}
impl SourceOperation {
    pub fn definition(&self) -> Option<usize> {
        match self.kind {
            OperationKind::Definition(id) => Some(id),
            _ => None,
        }
    }
    pub fn repeat_count(&self) -> Option<u32> {
        match self.kind {
            OperationKind::Repeat(n, _) => Some(n),
            _ => None,
        }
    }
    pub fn child(&self) -> Option<&Self> {
        match &self.kind {
            OperationKind::Repeat(_, child) => Some(child),
            _ => None,
        }
    }
    pub fn module(&self) -> &str {
        &self.module
    }
    pub fn span(&self) -> Span {
        self.span
    }
    fn target(&self) -> Option<usize> {
        match &self.kind {
            OperationKind::Definition(id) => Some(*id),
            OperationKind::Repeat(_, child) => child.target(),
            OperationKind::Constructed(_) => None,
        }
    }
    pub(super) fn constructed(
        &self,
    ) -> Option<(OperationConstructor, &[SourceOperation], &OperationPorts)> {
        match &self.kind {
            OperationKind::Constructed(op) => Some((op.constructor, &op.children, &op.ports)),
            _ => None,
        }
    }
    pub(super) fn children(&self) -> &[SourceOperation] {
        match &self.kind {
            OperationKind::Definition(_) => &[],
            OperationKind::Repeat(_, child) => std::slice::from_ref(child),
            OperationKind::Constructed(op) => &op.children,
        }
    }
    pub(super) fn has_constructed(&self) -> bool {
        self.constructed().is_some() || self.children().iter().any(Self::has_constructed)
    }
    pub(super) fn expanded_key_cells(&self) -> usize {
        let action = if self.constructor_cells != 0 {
            self.constructor_cells
        } else {
            match &self.kind {
                OperationKind::Definition(_) => 1,
                OperationKind::Repeat(_, child) => 1 + child.expanded_key_cells(),
                OperationKind::Constructed(_) => {
                    unreachable!("constructor has retained cell count")
                }
            }
        };
        action
            + 1 // retained caller-visible effect in each specialization key
            + if self.meanings.is_empty() {
                0
            } else {
                self.meanings.len() + 1
            }
    }
    pub(super) fn key(&self) -> OperationKey {
        let action = match &self.kind {
            OperationKind::Definition(id) => OperationKey::Definition(*id),
            OperationKind::Repeat(n, child) => OperationKey::Repeat(*n, Box::new(child.key())),
            OperationKind::Constructed(op) => OperationKey::Constructed(
                op.constructor,
                op.children.iter().map(Self::key).collect(),
            ),
        };
        let requested = if self.meanings.is_empty() {
            action
        } else {
            OperationKey::Requested(
                self.meanings.iter().map(|m| m.id).collect(),
                Box::new(action),
            )
        };
        OperationKey::SourceEffect(self.source_effect, Box::new(requested))
    }
    fn has_meanings(&self) -> bool {
        !self.meanings.is_empty() || self.children().iter().any(Self::has_meanings)
    }
}

pub(super) fn operation_signature<'a>(
    operation: &'a SourceOperation,
    definitions: &'a [SourceDefinition],
    span: Span,
) -> Result<(
    crate::frontend::types::UnaryInterface<'a, u32>,
    Effect,
    usize,
)> {
    if let Some((_, _, ports)) = operation.constructed() {
        return Ok((
            crate::frontend::types::UnaryInterface {
                input: &ports.input,
                output: &ports.output,
            },
            ports.effect,
            ports.peak,
        ));
    }
    if let Some(child) = operation.child() {
        return operation_signature(child, definitions, span);
    }
    let definition = &definitions[operation.definition().expect("retained operation leaf")];
    let [input] = definition.inputs.as_slice() else {
        return Err(error(
            "type",
            span,
            "pure operation requires one quantum input",
        ));
    };
    if !input.ty.is_quantum_owner()
        || !definition.output.ty.is_quantum_owner()
        || definition.effect > Effect::Isometry
    {
        return Err(error(
            "type",
            span,
            "pure operation requires quantum ports and effect at most Isometry",
        ));
    }
    Ok((
        crate::frontend::types::UnaryInterface {
            input: &input.ty,
            output: &definition.output.ty,
        },
        definition.effect,
        definition.peak_quantum,
    ))
}

/// One ordered source operation. Names are exact primitive identities or step
/// categories; call/provider references always select retained actual definitions.
#[derive(Clone, Debug)]
pub struct SourceStep {
    module: String,
    span: Span,
    kind: StepKind,
    inputs: Vec<SourceValue>,
    output: SourceValue,
    effect: Effect,
    // Original ordered call roles; ordinary calls have no access annotation.
    accesses: Vec<crate::frontend::ast::QuantumAccess>,
}
#[derive(Clone, Debug)]
enum StepKind {
    Partition(PlacePartition),
    Boolean(Boolean),
    Primitive(Primitive, Vec<u32>),
    Call {
        definition: usize,
        operations: BTreeMap<String, SourceOperation>,
        instrument: Option<(DefId, DefId)>,
    },
    Apply(SourceOperation),
    Contract(DefId, DefId),
    Adjoint(SourceOperation),
    Controlled(SourceOperation),
    // Shared immutable storage avoids uncharged table copies when the retained
    // source graph is cloned for transport/contract checking.
    LiftBasis(Arc<Vec<u16>>),
}
impl SourceStep {
    pub(super) fn access_roles(&self) -> &[crate::frontend::ast::QuantumAccess] {
        &self.accesses
    }

    pub(super) fn needs_control_check(&self) -> bool {
        self.accesses
            .contains(&crate::frontend::ast::QuantumAccess::Ctrl)
    }

    // A retained role is a checking obligation, never evidence of preservation.
    // Both transport profiles must inspect it before generating a proposal.
    pub(super) fn check_access_contract(&self) -> Result<()> {
        use crate::frontend::ast::QuantumAccess;
        if self.accesses.is_empty() {
            return Ok(());
        }
        let error = |code, message| Error::new(code, self.span, message).in_module(&self.module);
        if self.accesses.contains(&QuantumAccess::Ctrl) {
            return Err(error(
                "unsupported",
                "ctrl source access requires independently bound basis-sector evidence; source lowering is not yet supported",
            ));
        }
        self.check_access_shape()
    }

    pub(super) fn check_access_shape(&self) -> Result<()> {
        if self.accesses.is_empty() {
            return Ok(());
        }
        let error = |code, message| Error::new(code, self.span, message).in_module(&self.module);
        let outputs = if self.inputs.len() == 1 {
            std::slice::from_ref(&self.output)
        } else {
            &self.output.fields
        };
        if self.accesses.len() > 64
            || self.accesses.len() != self.inputs.len()
            || outputs.len() != self.inputs.len()
            || self
                .inputs
                .iter()
                .zip(outputs)
                .any(|(input, output)| !input.ty.is_quantum_owner() || input.ty != output.ty)
        {
            return Err(error(
                "preservation",
                "access call differs from its exact ordered quantum owner interface",
            ));
        }
        if self.effect != Effect::Unitary {
            return Err(error(
                "effect",
                "access call requires an actual Unitary effect",
            ));
        }
        Ok(())
    }

    pub fn kind(&self) -> &'static str {
        match self.kind {
            StepKind::Partition(_) => "partition",
            StepKind::Boolean(_) => "boolean",
            StepKind::Primitive(..) => "primitive",
            StepKind::Call { .. } => "call",
            StepKind::Apply(_) => "apply",
            StepKind::Contract(..) => "contract",
            StepKind::Adjoint(_) => "adjoint",
            StepKind::Controlled(_) => "controlled",
            StepKind::LiftBasis(_) => "lift_basis",
        }
    }
    pub(super) fn partition(&self) -> Option<PlacePartition> {
        match self.kind {
            StepKind::Partition(partition) => Some(partition),
            _ => None,
        }
    }
    pub fn primitive_identity(&self) -> Option<crate::frontend::core::PrimitiveId> {
        match &self.kind {
            StepKind::Primitive(operation, _) => operation.language_identity(),
            _ => None,
        }
    }
    pub fn primitive(&self) -> Option<&str> {
        self.primitive_identity()
            .map(crate::frontend::core::PrimitiveId::spelling)
    }
    /// Complete coefficient-+1 label map from the original checked basis body.
    /// This is untrusted source data, not native acceptance or source-meaning evidence.
    pub fn basis_table(&self) -> Option<&[u16]> {
        match &self.kind {
            StepKind::LiftBasis(table) => Some(table.as_slice()),
            _ => None,
        }
    }
    pub(super) fn boolean(&self) -> Option<Boolean> {
        match self.kind {
            StepKind::Boolean(operation) => Some(operation),
            _ => None,
        }
    }
    /// Ordinary Boolean source operation, without exposing internal SSA IDs.
    pub fn boolean_operator(&self) -> Option<&'static str> {
        self.boolean().map(Boolean::operator)
    }
    /// Source literal value, present only for a Boolean constant step.
    pub fn boolean_literal(&self) -> Option<bool> {
        match self.boolean() {
            Some(Boolean::Constant(value)) => Some(value),
            _ => None,
        }
    }
    pub(super) fn primitive_kind(&self) -> Option<Primitive> {
        match self.kind {
            StepKind::Primitive(name, _) => Some(name),
            _ => None,
        }
    }
    pub fn natural_arguments(&self) -> &[u32] {
        match &self.kind {
            StepKind::Primitive(_, ns) => ns,
            _ => &[],
        }
    }
    pub fn called_definition(&self) -> Option<usize> {
        match self.kind {
            StepKind::Call { definition, .. } => Some(definition),
            _ => None,
        }
    }
    pub fn operation(&self) -> Option<&SourceOperation> {
        match &self.kind {
            StepKind::Apply(op) | StepKind::Adjoint(op) | StepKind::Controlled(op) => Some(op),
            _ => None,
        }
    }
    pub(super) fn instrument_contract(&self) -> Option<(DefId, DefId)> {
        match self.kind {
            StepKind::Call { instrument, .. } => instrument,
            _ => None,
        }
    }
    pub(super) fn contract(&self) -> Option<(DefId, DefId)> {
        match self.kind {
            StepKind::Contract(implementation, specification) => {
                Some((implementation, specification))
            }
            _ => None,
        }
    }
    pub fn operation_bindings(&self) -> Option<&BTreeMap<String, SourceOperation>> {
        match &self.kind {
            StepKind::Call { operations, .. } => Some(operations),
            _ => None,
        }
    }
    pub fn inputs(&self) -> &[SourceValue] {
        &self.inputs
    }
    pub fn output(&self) -> &SourceValue {
        &self.output
    }
    pub fn module(&self) -> &str {
        &self.module
    }
    pub fn span(&self) -> Span {
        self.span
    }
    /// Actual retained operation classification, not an exported source contract.
    /// Inspecting this value grants no source capability beyond the public effect.
    pub fn effect(&self) -> &'static str {
        effect_name(self.effect)
    }
}

/// One specialized source function, with a sequential body and local identities.
#[derive(Clone, Debug)]
pub struct SourceDefinition {
    pub(super) original: DefId,
    path: String,
    types: BTreeMap<String, BasisBinding>,
    naturals: BTreeMap<String, u32>,
    operations: BTreeMap<String, SourceOperation>,
    inputs: Vec<SourceValue>,
    output: SourceValue,
    steps: Vec<SourceStep>,
    pub(super) empty_fold_bodies: Vec<(usize, usize)>,
    effect: Effect,
    span: Span,
    peak_quantum: usize,
}
impl SourceDefinition {
    pub fn path(&self) -> &str {
        &self.path
    }
    pub fn naturals(&self) -> &BTreeMap<String, u32> {
        &self.naturals
    }
    pub fn types(&self) -> &BTreeMap<String, BasisBinding> {
        &self.types
    }
    pub fn operations(&self) -> &BTreeMap<String, SourceOperation> {
        &self.operations
    }
    pub fn inputs(&self) -> &[SourceValue] {
        &self.inputs
    }
    pub fn output(&self) -> &SourceValue {
        &self.output
    }
    pub fn steps(&self) -> &[SourceStep] {
        &self.steps
    }
    /// Actual retained operation classification, not an exported source contract.
    /// Inspecting this value grants no source capability beyond the public effect.
    pub fn effect(&self) -> &'static str {
        effect_name(self.effect)
    }
    pub fn span(&self) -> Span {
        self.span
    }
    /// Diagnostic peak for this bounded source-order proposal, not a proved
    /// runtime/resource-safety certificate.
    pub fn peak_quantum_width(&self) -> usize {
        self.peak_quantum
    }
}

/// Opaque concrete source proposal. Neither this type nor its inspection views
/// authorizes execution or claims a source-preservation theorem.
#[derive(Clone, Debug)]
pub struct ElaboratedProgram {
    instance: Instantiation,
    phase_limit: u32,
    definitions: Arc<[SourceDefinition]>,
    root: usize,
    calls: usize,
    folds: usize,
    pub(super) contracts: BTreeMap<(DefId, DefId), Arc<super::raw::contracts::CheckedContract>>,
    pub(super) instruments:
        BTreeMap<(DefId, DefId), Arc<crate::contract::instrument::InstrumentEvidence>>,
    pub(super) meaning_artifacts: BTreeMap<DefId, Arc<super::raw::contracts::CheckedTarget>>,
}

/// Preflight admission to the hierarchical transport profile, not acceptance
/// evidence or a promise that body lowering and native checking will succeed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HierarchyEligibility {
    Eligible,
    /// An explicit root signature, effect or ordinary Boolean-step mismatch.
    Ineligible(Error),
}

impl ElaboratedProgram {
    pub fn edition(&self) -> crate::edition::Edition {
        self.instance.program.edition()
    }

    pub(super) fn require_edition(&self, edition: crate::edition::Edition) -> Result<()> {
        if edition != self.edition() {
            return Err(error(
                "edition",
                Span::default(),
                "checker context differs from the captured source edition",
            ));
        }
        Ok(())
    }

    /// Immutable original collection identity, not semantic acceptance.
    pub(super) fn same_witness_source(&self, other: &Self) -> bool {
        self.edition() == other.edition()
            && Arc::ptr_eq(
                &self.instance.program.manifests,
                &other.instance.program.manifests,
            )
            && Arc::ptr_eq(&self.definitions, &other.definitions)
            && Arc::ptr_eq(
                &self.instance.program.sources,
                &other.instance.program.sources,
            )
            && Arc::ptr_eq(
                &self.instance.program.checked,
                &other.instance.program.checked,
            )
            && Arc::ptr_eq(
                &self.instance.program.projections,
                &other.instance.program.projections,
            )
            && Arc::ptr_eq(
                &self.instance.program.meaning_targets,
                &other.instance.program.meaning_targets,
            )
            && self.root == other.root
            && self.contracts.len() == other.contracts.len()
            && self.contracts.iter().all(|(key, value)| {
                other
                    .contracts
                    .get(key)
                    .is_some_and(|other| Arc::ptr_eq(value, other))
            })
            && self.instruments.len() == other.instruments.len()
            && self.instruments.iter().all(|(key, value)| {
                other
                    .instruments
                    .get(key)
                    .is_some_and(|other| Arc::ptr_eq(value, other))
            })
            && self.meaning_artifacts.len() == other.meaning_artifacts.len()
            && self.meaning_artifacts.iter().all(|(key, value)| {
                other
                    .meaning_artifacts
                    .get(key)
                    .is_some_and(|other| Arc::ptr_eq(value, other))
            })
    }
    /// Charge the copied shell; original sources/definitions/evidence remain shared.
    pub(super) fn witness_clone_cells(&self) -> usize {
        let types = |values: &BTreeMap<String, BasisBinding>| {
            values.iter().fold(0usize, |n, (key, value)| {
                n.saturating_add(key.len())
                    .saturating_add(value.ty.cells())
                    .saturating_add(2)
            })
        };
        let naturals = |values: &BTreeMap<String, u32>| {
            values.keys().fold(0usize, |n, key| {
                n.saturating_add(key.len()).saturating_add(2)
            })
        };
        let instance = &self.instance;
        let mut cells = 32usize
            .saturating_add(instance.entry.len())
            .saturating_add(types(&instance.types))
            .saturating_add(naturals(&instance.naturals));
        for key in instance.operation_ids.keys() {
            cells = cells.saturating_add(key.len()).saturating_add(2);
        }
        for (key, value) in &instance.operations {
            cells = cells
                .saturating_add(key.len())
                .saturating_add(value.definition.len())
                .saturating_add(types(&value.types))
                .saturating_add(naturals(&value.naturals))
                .saturating_add(4);
        }
        cells.saturating_add(
            4usize.saturating_mul(
                self.contracts
                    .len()
                    .saturating_add(self.instruments.len())
                    .saturating_add(self.meaning_artifacts.len()),
            ),
        )
    }
    /// Original equality and reference-artifact obligations in this selection.
    pub fn has_function_contracts(&self) -> bool {
        self.instance
            .targets()
            .any(|(_, target)| !target.references().is_empty())
            || self.instance.obligations().any(|obligation| {
                matches!(
                    obligation.kind,
                    crate::frontend::check::ObligationKind::FunctionEquality { .. }
                )
            })
    }
    /// Bind every original closed pair to fresh native evidence in this immutable preparation.
    pub fn check_function_contracts(
        &self,
        kernel: &crate::interchange::native::Kernel,
        budget: &mut crate::contract::exact::Budget,
    ) -> Result<Self> {
        super::raw::contracts::check(self, kernel, budget)
    }
    pub(super) fn require_function_contracts(&self) -> Result<()> {
        for (id, target) in self.instance.targets() {
            if !target.references().is_empty() && !self.meaning_artifacts.contains_key(id) {
                return Err(error(
                    "meaning",
                    Span::default(),
                    "original reference Meanings require fresh native artifact checking before lowering",
                ));
            }
        }
        for obligation in self.instance.obligations() {
            if let crate::frontend::check::ObligationKind::FunctionEquality {
                implementation,
                specification,
            } = obligation.kind
            {
                if !self
                    .contracts
                    .contains_key(&(implementation, specification))
                    && !self
                        .instruments
                        .contains_key(&(implementation, specification))
                {
                    return Err(error(
                        "contract",
                        obligation.span,
                        "original function contracts require fresh native checking before lowering",
                    )
                    .in_module(
                        &self
                            .instance
                            .program
                            .checked
                            .resolution
                            .declaration(obligation.definition)
                            .name
                            .0,
                    ));
                }
            }
        }
        Ok(())
    }
    /// Whether any retained actual specialization has an original Meaning
    /// obligation, including unused operation bindings.
    pub fn has_operation_meanings(&self) -> bool {
        self.definitions.iter().any(|definition| {
            definition
                .operations
                .values()
                .any(SourceOperation::has_meanings)
                || definition
                    .steps
                    .iter()
                    .filter_map(SourceStep::operation)
                    .any(SourceOperation::has_meanings)
                || self
                    .instance
                    .program
                    .checked
                    .interface(definition.original)
                    .statics
                    .iter()
                    .any(|formal| {
                        matches!(
                            formal.kind,
                            crate::frontend::check::StaticKind::Operation {
                                meaning: Some(_),
                                ..
                            }
                        )
                    })
        })
    }
    pub(super) fn require_unrefined(&self) -> Result<()> {
        self.require_function_contracts()?;
        if self.has_operation_meanings() {
            return Err(error(
                "meaning",
                self.definitions[self.root].span,
                "original operation Meanings require checking every binding before lowering; use the checked Meaning collection",
            ));
        }
        Ok(())
    }
    /// Whether the selected source contains pending control-sector obligations,
    /// including inactive calls in its original declarations.
    /// This is source metadata, not evidence that a control call is valid.
    pub fn has_control_obligations(&self) -> bool {
        self.instance.obligations().any(|obligation| {
            matches!(
                obligation.kind,
                crate::frontend::check::ObligationKind::ControlSectors
            )
        })
    }
    pub(super) fn require_control_evidence(&self) -> Result<()> {
        let checked = &self.instance.program.checked;
        if let Some(obligation) = self.instance.obligations().find(|obligation| {
            matches!(
                obligation.kind,
                crate::frontend::check::ObligationKind::ControlSectors
            )
        }) {
            let original = checked.resolution.declaration(obligation.definition);
            return Err(Error::new(
                "unsupported",
                obligation.span,
                "ctrl source access requires independently bound basis-sector evidence; source lowering is not yet supported",
            )
            .in_module(&original.name.0));
        }
        Ok(())
    }
    /// Check every original Meaning against its actual closed provider, using
    /// fresh native finite equations and one aggregate exact-work budget.
    pub fn check_operation_meanings<'a>(
        &'a self,
        kernel: &crate::interchange::native::Kernel,
        budget: &mut crate::contract::exact::Budget,
    ) -> Result<super::CheckedSourceMeanings<'a>> {
        super::raw::check_operation_meanings(self, kernel, budget)
    }
    /// Classify explicit hierarchical profile mismatches without treating other
    /// failures as a reason to select another target. Any checking error is
    /// returned separately; eligible bodies still require full lowering checks.
    pub fn hierarchy_eligibility(&self) -> Result<HierarchyEligibility> {
        super::lower::hierarchy_eligibility(self)
    }
    /// Preflight the root signature, public contract and actual body against
    /// the selected hierarchical transport profile, including Boolean steps.
    /// A supported public Isometry root may have an actually Unitary body;
    /// transport selection does not rewrite its source-step or Raw effects.
    /// Generic source checking is separate;
    /// `lower` performs body and operation-specific capability checks before
    /// generating a proposal. This preflight issues no acceptance evidence.
    pub fn check_lowering_profile(&self) -> Result<()> {
        super::lower::check_profile(self)
    }
    /// Check the root profile, body and operation capabilities, then produce
    /// bounded untrusted hierarchical transport. This performs no native
    /// acceptance and retains this source-order program for preservation checks.
    pub fn lower(&self) -> Result<super::HierarchyProposal> {
        super::lower::lower(self)
    }
    /// Prepare a pure hierarchy for a mandatory native source-control check.
    /// The proposal grants no acceptance or execution authority.
    pub fn lower_hierarchy_with_controls(&self) -> Result<super::HierarchyProposal> {
        super::lower::lower_with_controls(self)
    }

    /// Prepare an ordinary composition from the retained typed source.
    /// When requested, include the explicit native source-control obligations.
    pub fn lower_composition_hierarchy(
        &self,
        check_controls: bool,
    ) -> Result<super::HierarchyProposal> {
        super::lower::lower_composition(self, check_controls)
    }

    /// Produce a bounded Raw proposal from this retained specialization.
    /// This performs no native acceptance or source-preservation proof.
    pub fn lower_raw(&self) -> Result<super::RawSourceProposal> {
        super::raw::lower(self)
    }
    /// Check whole-owner control calls against their actual emitted intervals,
    /// including closed unused bodies discovered from original resolution,
    /// using fresh native decisions and one aggregate work budget.
    /// Original obligations without a concrete call remain unsupported. The
    /// returned proposal still requires native acceptance and source replay;
    /// this is neither a source-preservation theorem nor an accepted handle.
    pub fn lower_raw_with_kernel(
        &self,
        kernel: &crate::interchange::native::Kernel,
        budget: &mut crate::contract::exact::Budget,
    ) -> Result<super::RawSourceProposal> {
        super::raw::lower_with_kernel(self, kernel, budget)
    }
    /// Propose the actual closed definition bound to an entry operation.
    /// Keep the original caller instance and an explicit leaf subject. This
    /// neither accepts the caller nor automatically checks every binding.
    pub fn lower_raw_operation(&self, name: &str) -> Result<super::RawSourceProposal> {
        self.lower_raw_operation_at(self.root, name)
    }
    /// Select an original binding in any retained instantiated definition.
    /// Repetition is part of the subject, never replaced by its base provider.
    /// This is preparation only, not mandatory generic Meaning enforcement.
    pub fn lower_raw_operation_at(
        &self,
        caller: usize,
        name: &str,
    ) -> Result<super::RawSourceProposal> {
        super::raw::lower_operation(self, caller, name)
    }
    pub fn instantiation(&self) -> &Instantiation {
        &self.instance
    }
    pub fn definitions(&self) -> &[SourceDefinition] {
        &self.definitions
    }
    pub fn root(&self) -> usize {
        self.root
    }
    pub fn call_instances(&self) -> usize {
        self.calls
    }
    pub fn fold_iterations(&self) -> usize {
        self.folds
    }
}
fn effect_name(effect: Effect) -> &'static str {
    match effect {
        Effect::Unitary => "unitary",
        Effect::Isometry => "iso",
        Effect::Observe => "observe",
    }
}
fn error(code: &'static str, span: Span, message: impl Into<String>) -> Error {
    Error::new(code, span, message)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    definition: DefId,
    types: BTreeMap<String, String>,
    naturals: BTreeMap<String, u32>,
    operations: BTreeMap<String, OperationKey>,
}
struct Builder<'a> {
    program: &'a ParsedProgram,
    phase_limit: u32,
    definitions: Vec<SourceDefinition>,
    cache: BTreeMap<Key, usize>,
    active: BTreeSet<Key>,
    calls: usize,
    folds: usize,
    steps: usize,
    cells: usize,
    active_frames: usize,
    // Innermost runtime call, for depth diagnostics only. The owner of
    // the original call span can be in a different module than its callee.
    active_call: Option<(DefId, DefId, Span)>,
    // Label steps of the table row being evaluated, and of all rows so far.
    basis_work: usize,
    basis_total: usize,
}
#[derive(Clone)]
struct Binding {
    identity: usize,
    value: SourceValue,
}
#[derive(Clone)]
struct Scope {
    naturals: BTreeMap<BinderKey, u32>,
    bases: BTreeMap<BinderKey, SourceType>,
    operations: BTreeMap<BinderKey, SourceOperation>,
    values: BTreeMap<BinderKey, Binding>,
    moved: BTreeSet<usize>,
}
type ClosedArguments = (
    BTreeMap<String, BasisBinding>,
    BTreeMap<String, u32>,
    BTreeMap<String, SourceOperation>,
);
struct Frame {
    module: String,
    lexical: Arc<Table>,
    effect: Effect,
    steps: Vec<SourceStep>,
    fold_body_empty: BTreeMap<(usize, usize), bool>,
    next_value: u32,
    next_binding: usize,
    live_quantum: BTreeMap<u32, usize>,
    peak: usize,
}

pub(super) fn elaborate(instance: &Instantiation, phase_limit: u32) -> Result<ElaboratedProgram> {
    build_profile(instance, &[], false, phase_limit).map(|(source, _)| source)
}

// The only caller immediately emits and independently checks a sealed typed
// carrier request. Never return this preparation through an ordinary API.
pub(super) fn carrier_preparation(instance: &Instantiation) -> Result<(ElaboratedProgram, usize)> {
    build_profile(instance, &[], true, 8)
}

/// Rebuild the same selected graph first, then append closed original bodies
/// whose resolved dependencies can reach a control obligation. This changes no
/// public entry or static argument and supplies proposals, never acceptance.
pub(super) fn with_control_roots(
    source: &ElaboratedProgram,
    budget: &mut crate::contract::exact::Budget,
) -> Result<Option<ElaboratedProgram>> {
    use crate::frontend::{check::ObligationKind, resolve::locals::ResolvedUse};
    let checked = &source.instance.program.checked;
    let span = source.definitions[source.root].span;
    let mut cells = 0;
    let mut charge = |at, amount| {
        charge_cells_for("control_dependencies", &mut cells, amount, at)?;
        budget
            .charge(amount)
            .map_err(|e| error("limit", at, e.to_string()))
    };
    // Resolved identities discover potential roots. They do not assert a
    // dynamic call, control-sector property or source-preservation theorem.
    let mut reverse = BTreeMap::<DefId, Vec<DefId>>::new();
    for (&caller, table) in &checked.lexical {
        if !source.instance.includes(caller) {
            continue;
        }
        charge(span, 1)?;
        for usage in table.resolved_uses() {
            charge(usage.span, 1)?;
            if let ResolvedUse::Global(Target::Declaration(callee)) = usage.target {
                reverse.entry(callee).or_default().push(caller);
            }
        }
    }
    let mut relevant = BTreeSet::new();
    let mut pending = Vec::new();
    for obligation in source.instance.obligations() {
        charge(obligation.span, 1)?;
        if matches!(obligation.kind, ObligationKind::ControlSectors)
            && relevant.insert(obligation.definition)
        {
            pending.push(obligation.definition);
        }
    }
    while let Some(callee) = pending.pop() {
        for &caller in reverse.get(&callee).into_iter().flatten() {
            charge(span, 1)?;
            if relevant.insert(caller) {
                pending.push(caller);
            }
        }
    }
    let mut retained = BTreeSet::new();
    for definition in source.definitions.iter() {
        charge(definition.span, 1)?;
        retained.insert(definition.original);
    }
    let mut roots = Vec::new();
    for id in relevant {
        charge(span, 1)?;
        if !retained.contains(&id) && checked.interface(id).statics.is_empty() {
            roots.push(id);
        }
    }
    if roots.is_empty() {
        return Ok(None);
    }
    let (audited, work) = build_profile(&source.instance, &roots, false, source.phase_limit)?;
    budget
        .charge(work)
        .map_err(|e| error("limit", span, e.to_string()))?;
    Ok(Some(audited))
}

fn build_profile(
    instance: &Instantiation,
    extra_roots: &[DefId],
    carrier: bool,
    phase_limit: u32,
) -> Result<(ElaboratedProgram, usize)> {
    let mut cells = 0;
    if !carrier {
        let charge = |span, amount| {
            charge_retained_cells(&mut cells, amount, span)
                .map_err(crate::frontend::check::SourceError::from)
        };
        if let Some(scope) = &instance.closure {
            let selected = scope.types.iter().map(|&id| {
                let record = instance.program.checked.resolution.type_declaration(id);
                let name = &record.name.0;
                let module = instance.program.syntax(name).expect("original type owner");
                let declaration = &module.type_decls[record.ast_index];
                (
                    name.as_str(),
                    declaration.span,
                    std::slice::from_ref(declaration),
                )
            });
            crate::frontend::check::require_nominal_transport(selected, charge)?;
        } else {
            let all = instance.program.sources.iter().map(|(name, source)| {
                let module = source.syntax();
                (name, module.span, module.type_decls.as_slice())
            });
            crate::frontend::check::require_nominal_transport(all, charge)?;
        }
    }
    let mut builder = Builder {
        program: &instance.program,
        phase_limit,
        definitions: Vec::new(),
        cache: BTreeMap::new(),
        active: BTreeSet::new(),
        calls: 0,
        folds: 0,
        steps: 0,
        cells,
        active_frames: 0,
        active_call: None,
        basis_work: 0,
        basis_total: 0,
    };
    let mut operations = BTreeMap::new();
    // Eager validation prevents an unused entry operation from concealing an
    // invalid concrete source body, even if no executable step invokes it.
    for (name, binding) in &instance.operations {
        let source_effect = super::bindings::host_provider_effect(
            &instance.program,
            instance.entry_id,
            instance.operation_ids[name],
            Span::default(),
        )?;
        let id = builder.function(
            instance.operation_ids[name],
            binding.types.clone(),
            binding.naturals.clone(),
            BTreeMap::new(),
            0,
        )?;
        builder.pure_provider_interface(id, source_effect, Span::default())?;
        operations.insert(
            name.clone(),
            SourceOperation {
                kind: OperationKind::Definition(id),
                source_effect,
                meanings: Arc::from([]),
                module: instance
                    .program
                    .checked
                    .resolution
                    .declaration(instance.entry_id)
                    .name
                    .0
                    .clone(),
                span: Span::default(),
                repetitions: 1,
                constructor_cells: 0,
            },
        );
    }
    let root = builder.function(
        instance.entry_id,
        instance.types.clone(),
        instance.naturals.clone(),
        operations,
        0,
    )?;
    for &id in extra_roots {
        builder.function(id, BTreeMap::new(), BTreeMap::new(), BTreeMap::new(), 0)?;
    }
    for (_, target) in instance.targets() {
        for id in target.references() {
            builder.function(id, BTreeMap::new(), BTreeMap::new(), BTreeMap::new(), 0)?;
        }
    }
    // Keep closed equality obligations in generic and zero-count regions.
    for obligation in instance.obligations() {
        if let crate::frontend::check::ObligationKind::FunctionEquality {
            implementation,
            specification,
        } = obligation.kind
        {
            builder.function(
                implementation,
                BTreeMap::new(),
                BTreeMap::new(),
                BTreeMap::new(),
                0,
            )?;
            if instance.program.checked.interface(specification).kind
                != crate::frontend::ast::FnKind::Meaning
            {
                builder.function(
                    specification,
                    BTreeMap::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                    0,
                )?;
            }
        }
    }
    let work = builder.cells + builder.steps + builder.calls + builder.folds;
    Ok((
        ElaboratedProgram {
            instance: instance.clone(),
            phase_limit,
            definitions: builder.definitions.into(),
            root,
            calls: builder.calls,
            folds: builder.folds,
            contracts: BTreeMap::new(),
            instruments: BTreeMap::new(),
            meaning_artifacts: BTreeMap::new(),
        },
        work,
    ))
}

fn natural(
    n: &Natural,
    values: &BTreeMap<BinderKey, u32>,
    cells: &mut usize,
    calls: &mut usize,
) -> Result<u32> {
    charge_retained_cells(cells, 1, n.span)?;
    let fail = || {
        error(
            "limit",
            n.span,
            "concrete natural arithmetic exceeds u32 or has negative subtraction",
        )
    };
    match &n.kind {
        NatKind::Helper {
            template,
            arguments,
        } => {
            crate::frontend::work::charge("selected_calls", "calls", MAX_CALLS, *calls, 1);
            *calls = calls
                .checked_add(1)
                .ok_or_else(|| error("limit", n.span, "static helper call accounting overflow"))?;
            if *calls > MAX_CALLS {
                return Err(error(
                    "limit",
                    n.span,
                    "concrete source exceeds 1024 combined runtime and Nat helper calls",
                ));
            }
            let mut actual = BTreeMap::new();
            for (key, argument) in template.parameters.iter().zip(arguments) {
                let value = natural(argument, values, cells, calls)?;
                charge_retained_cells(cells, 2 + key.name.len(), n.span)?;
                actual.insert(key, value);
            }
            let mut result = template.result.constant;
            for (key, coefficient) in &template.result.terms {
                charge_retained_cells(cells, 1, n.span)?;
                let value = actual.get(key).ok_or_else(|| {
                    error("static", n.span, "missing original Nat helper binding")
                })?;
                let scaled = coefficient
                    .checked_mul(i128::from(*value))
                    .ok_or_else(fail)?;
                result = result.checked_add(scaled).ok_or_else(fail)?;
            }
            u32::try_from(result).map_err(|_| fail())
        }
        NatKind::Number(n) => u32::try_from(*n).map_err(|_| fail()),
        NatKind::Name(name) => name
            .get(values)
            .copied()
            .ok_or_else(|| error("static", n.span, format!("missing concrete natural {name}"))),
        NatKind::Add(a, b) => natural(a, values, cells, calls)?
            .checked_add(natural(b, values, cells, calls)?)
            .ok_or_else(fail),
        NatKind::Sub(a, b) => natural(a, values, cells, calls)?
            .checked_sub(natural(b, values, cells, calls)?)
            .ok_or_else(fail),
        NatKind::Mul(a, b) => natural(a, values, cells, calls)?
            .checked_mul(natural(b, values, cells, calls)?)
            .ok_or_else(fail),
    }
}

fn predicate(
    p: &Predicate,
    values: &BTreeMap<BinderKey, u32>,
    cells: &mut usize,
    calls: &mut usize,
) -> Result<bool> {
    let a = natural(&p.left, values, cells, calls)?;
    let b = natural(&p.right, values, cells, calls)?;
    Ok(match p.comparison {
        Compare::Eq => a == b,
        Compare::Ne => a != b,
        Compare::Lt => a < b,
        Compare::Le => a <= b,
        Compare::Gt => a > b,
        Compare::Ge => a >= b,
    })
}
fn concrete_basis_binding(
    t: &ast::Type,
    values: &BTreeMap<BinderKey, u32>,
    bases: &BTreeMap<BinderKey, SourceType>,
    span: Span,
    cells: &mut usize,
    calls: &mut usize,
) -> Result<BasisBinding> {
    t.storage_size(4096, 64).ok_or_else(|| {
        error(
            "limit",
            span,
            "concrete type exceeds 4096 cells or depth 64",
        )
    })?;
    // Resolve opaque bases before allocation and check the expanded exact tree.
    // Each referenced binding is already bounded, but repeated substitutions
    // must also respect the aggregate shape and quantum width limits.
    let mut expanded_nodes = 0usize;
    let mut pending = vec![(t, 1usize)];
    while let Some((node, depth)) = pending.pop() {
        match &node.kind {
            TypeKind::Parameter(parameter) => {
                let replacement = parameter
                    .key
                    .as_ref()
                    .and_then(|key| bases.get(key))
                    .ok_or_else(|| {
                        error("static", parameter.span, "missing concrete Basis binding")
                    })?;
                let size = replacement.storage_size(4096, 64).ok_or_else(|| {
                    error("limit", span, "concrete Basis exceeds storage capacity")
                })?;
                expanded_nodes = expanded_nodes.saturating_add(size.nodes);
                if depth.saturating_add(size.depth).saturating_sub(1) > 64 {
                    return Err(error("limit", span, "substituted Basis exceeds depth 64"));
                }
            }
            TypeKind::Q(child) => pending.push((child, depth)),
            TypeKind::Tuple(fields) => {
                expanded_nodes = expanded_nodes.saturating_add(1);
                pending.extend(fields.iter().rev().map(|child| (child, depth + 1)));
            }
            TypeKind::Nominal(nominal) => {
                charge_retained_cells(cells, nominal.metadata_cells(), span)?;
                expanded_nodes = expanded_nodes.saturating_add(1);
                pending.extend(nominal.fields().rev().map(|child| (child, depth + 1)));
            }
            _ => expanded_nodes = expanded_nodes.saturating_add(1),
        }
        if expanded_nodes > 4096 {
            return Err(error(
                "limit",
                span,
                "substituted Basis exceeds 4096 type nodes",
            ));
        }
    }
    let mut sizes = Vec::new();
    let mut pending = vec![t];
    while let Some(node) = pending.pop() {
        match &node.kind {
            TypeKind::Bits(n) => {
                sizes.push(natural(n, values, cells, calls)?);
            }
            TypeKind::Q(basis) => pending.push(basis),
            TypeKind::Tuple(fields) => pending.extend(fields.iter().rev()),
            TypeKind::Nominal(nominal) => pending.extend(nominal.fields().rev()),
            _ => {}
        }
    }
    // Width sums are checked on borrowed symbolic trees before allocating the
    // concrete representation. Each ordinary tuple remains a value product.
    fn widths(
        t: &ast::Type,
        sizes: &mut impl Iterator<Item = u32>,
        bases: &BTreeMap<BinderKey, SourceType>,
        span: Span,
    ) -> Result<u32> {
        match &t.kind {
            TypeKind::Nominal(nominal) => match &nominal.body {
                crate::frontend::types::nominal::Body::Enum(variants) => {
                    let cardinality = u32::try_from(variants.len())
                        .map_err(|_| error("limit", span, "nominal cardinality exceeds u32"))?;
                    if cardinality == 0 {
                        return Err(error("type", span, "nominal enum has no variants"));
                    }
                    Ok(u32::BITS - (cardinality - 1).leading_zeros())
                }
                crate::frontend::types::nominal::Body::Record(_) => {
                    nominal.fields().try_fold(0u32, |n, field| {
                        n.checked_add(widths(field, sizes, bases, span)?)
                            .ok_or_else(|| error("limit", span, "concrete record width overflow"))
                    })
                }
            },
            TypeKind::Unit => Ok(0),
            TypeKind::Bit => Ok(1),
            TypeKind::Bits(_) => Ok(sizes.next().expect("one resolved size per occurrence")),
            TypeKind::Parameter(parameter) => parameter
                .key
                .as_ref()
                .and_then(|key| bases.get(key))
                .and_then(SourceType::basis_width)
                .ok_or_else(|| error("static", parameter.span, "missing closed ordinary Basis")),
            TypeKind::Tuple(fields) => fields.iter().try_fold(0u32, |n, field| {
                n.checked_add(widths(field, sizes, bases, span)?)
                    .ok_or_else(|| error("limit", span, "concrete basis width overflow"))
            }),
            TypeKind::Q(basis) => {
                let width = widths(basis, sizes, bases, span)?;
                if width > super::MAX_LIVE_QUBITS as u32 {
                    return Err(error(
                        "limit",
                        span,
                        "selected quantum owner exceeds the 16 live-wire capacity",
                    ));
                }
                Ok(0)
            }
        }
    }
    widths(t, &mut sizes.iter().copied(), bases, span)?;
    let mut sizes = sizes.into_iter();
    let closed = t.map_parts(
        &mut |_| Ok::<_, Error>(sizes.next().expect("resolved source size")),
        &mut |parameter| {
            parameter
                .key
                .as_ref()
                .and_then(|key| bases.get(key))
                .cloned()
                .ok_or_else(|| error("static", parameter.span, "missing concrete Basis"))
        },
    )?;
    BasisBinding::checked(closed, span)
}
pub(super) fn concrete_capacity(ty: &SourceType, span: Span) -> Result<()> {
    ty.storage_size(4096, 64).ok_or_else(|| {
        error(
            "limit",
            span,
            "concrete type exceeds 4096 cells or depth 64",
        )
    })?;
    let mut pending = vec![(ty, false)];
    while let Some((node, in_basis)) = pending.pop() {
        match &node.kind {
            TypeKind::Q(basis) => {
                if basis
                    .basis_width()
                    .is_none_or(|width| width > super::MAX_LIVE_QUBITS as u32)
                {
                    return Err(error(
                        "limit",
                        span,
                        "selected quantum owner exceeds the 16 live-wire capacity",
                    ));
                }
                pending.push((basis, true));
            }
            TypeKind::Bits(n) if !in_basis && *n > 8 => {
                return Err(error(
                    "limit",
                    span,
                    "selected ordinary word exceeds eight bits",
                ));
            }
            TypeKind::Tuple(fields) => {
                if in_basis && fields.len() < 2 {
                    return Err(error(
                        "unsupported",
                        span,
                        "concrete quantum Basis tuples require at least two fields",
                    ));
                }
                pending.extend(fields.iter().map(|field| (field, in_basis)));
            }
            TypeKind::Nominal(nominal) => {
                pending.extend(nominal.fields().map(|field| (field, in_basis)))
            }
            TypeKind::Parameter(parameter) => {
                return Err(error(
                    "static",
                    parameter.span,
                    "unresolved Basis in concrete type",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}
fn expected(value: &SourceValue, ty: &SourceType, span: Span) -> Result<()> {
    if &value.ty == ty {
        Ok(())
    } else {
        Err(error(
            "type",
            span,
            "concrete type/size or tuple shape mismatch",
        ))
    }
}

fn charge_retained_cells(cells: &mut usize, n: usize, span: Span) -> Result<()> {
    charge_cells_for("source_expansion", cells, n, span)
}

fn charge_cells_for(name: &'static str, cells: &mut usize, n: usize, span: Span) -> Result<()> {
    crate::frontend::work::charge(name, "retained_cells", MAX_CELLS, *cells, n);
    *cells = cells
        .checked_add(n)
        .ok_or_else(|| error("limit", span, "source value accounting overflow"))?;
    if *cells > MAX_CELLS {
        return Err(error(
            "limit",
            span,
            "source proposal exceeds 100000 retained value cells",
        ));
    }
    Ok(())
}

impl Builder<'_> {
    fn expansion_limit(&self, fallback: Span, message: &str) -> Error {
        let Some((caller, callee, span)) = self.active_call else {
            return error("limit", fallback, message);
        };
        let resolution = &self.program.checked.resolution;
        let module = &resolution.declaration(caller).name.0;
        error(
            "limit",
            span,
            format!("{message} while expanding {}", resolution.path(callee)),
        )
        .in_module(module)
        .with_location(self.program.source_location(module, span))
    }

    fn enter(&mut self, span: Span) -> Result<()> {
        if self.active_frames >= 64 {
            return Err(self.expansion_limit(span, "combined concrete traversal depth exceeds 64"));
        }
        self.active_frames += 1;
        Ok(())
    }
    fn charge_cells(&mut self, n: usize, span: Span) -> Result<()> {
        charge_retained_cells(&mut self.cells, n, span)
    }
    fn declaration(&self, id: DefId) -> Result<(String, Arc<Function>)> {
        let (module, function) = self.program.definition(id)?;
        Ok((module.into(), Arc::clone(function)))
    }
    fn source_effect(&self, definition: DefId, frame: &Frame, span: Span) -> Result<Effect> {
        let resolution = &self.program.checked.resolution;
        let module = resolution
            .module(&frame.module)
            .expect("retained caller module");
        effect_at(
            resolution,
            &self.program.checked.effects,
            EffectContext::Module(module),
            definition,
        )
        .ok_or_else(|| {
            error(
                "effect",
                span,
                "callee has no visible checked source effect",
            )
        })
    }
    fn require_effect(&self, effect: Effect, frame: &Frame, span: Span) -> Result<()> {
        if effect > frame.effect {
            return Err(error(
                "effect",
                span,
                "caller-visible operation exceeds the checked source effect",
            ));
        }
        Ok(())
    }
    fn function(
        &mut self,
        definition: DefId,
        types: BTreeMap<String, BasisBinding>,
        naturals: BTreeMap<String, u32>,
        operations: BTreeMap<String, SourceOperation>,
        depth: usize,
    ) -> Result<usize> {
        self.enter(Span::default())?;
        let _frame = self.program.work_frame(definition);
        let result = self.function_inner(definition, types, naturals, operations, depth);
        self.active_frames -= 1;
        result
    }
    fn function_inner(
        &mut self,
        definition: DefId,
        types: BTreeMap<String, BasisBinding>,
        naturals: BTreeMap<String, u32>,
        operations: BTreeMap<String, SourceOperation>,
        depth: usize,
    ) -> Result<usize> {
        crate::frontend::work::charge("selected_calls", "calls", MAX_CALLS, self.calls, 1);
        self.calls = self
            .calls
            .checked_add(1)
            .ok_or_else(|| error("limit", Span::default(), "call accounting overflow"))?;
        if self.calls > MAX_CALLS || depth > MAX_DEPTH {
            return Err(self.expansion_limit(
                Span::default(),
                "concrete source exceeds 1024 calls or depth 16",
            ));
        }
        let type_cells = types.values().try_fold(0usize, |total, basis| {
            let size = basis.ty.storage_size(4096, 64).ok_or_else(|| {
                error(
                    "limit",
                    Span::default(),
                    "closed Basis exceeds type storage capacity",
                )
            })?;
            total
                .checked_add(size.nodes.saturating_add(basis.named_key_cells()))
                .ok_or_else(|| error("limit", Span::default(), "type binding accounting overflow"))
        })?;
        // Include keys, retained definition substitutions and lexical scope
        // copies in the existing aggregate budget, even for unused parameters.
        self.charge_cells(type_cells.saturating_mul(4), Span::default())?;
        // Every operation key retains its source-effect wrapper, including
        // ordinary leaves and repeats. Account for the lookup key and its
        // active/cache/definition copies before allocating any of them, even
        // when this invocation will hit an existing specialization.
        let operation_key_cells = operations.iter().try_fold(0usize, |total, (name, op)| {
            total
                .checked_add(name.len())
                .and_then(|cells| cells.checked_add(op.expanded_key_cells()))
                .ok_or_else(|| {
                    error(
                        "limit",
                        Span::default(),
                        "operation key accounting overflow",
                    )
                })
        })?;
        let operation_key_cells = operation_key_cells.checked_mul(4).ok_or_else(|| {
            error(
                "limit",
                Span::default(),
                "operation key copy accounting overflow",
            )
        })?;
        self.charge_cells(operation_key_cells, Span::default())?;
        let key = Key {
            definition,
            types: types
                .iter()
                .map(|(name, ty)| (name.clone(), ty.key()))
                .collect(),
            naturals: naturals.clone(),
            operations: operations
                .iter()
                .map(|(name, op)| (name.clone(), op.key()))
                .collect(),
        };
        // Check source capability before a specialization cache can return a
        // body whose actual effect is sharper than this provider's contract.
        for formal in &self.program.checked.interface(definition).statics {
            if let crate::frontend::check::StaticKind::Operation {
                codomain, access, ..
            } = &formal.kind
            {
                let ceiling = if codomain.is_some() && !access[1] && !access[2] {
                    Effect::Isometry
                } else {
                    Effect::Unitary
                };
                if operations
                    .get(&formal.key.name)
                    .is_some_and(|op| op.source_effect > ceiling)
                {
                    return Err(error(
                        "effect",
                        Span::default(),
                        "concrete provider's caller-visible effect exceeds the operation ceiling",
                    ));
                }
            }
        }
        if let Some(id) = self.cache.get(&key) {
            return Ok(*id);
        }
        if !self.active.insert(key.clone()) {
            return Err(error(
                "cycle",
                Span::default(),
                "concrete source recursion does not decrease",
            ));
        }
        let (module, function) = self.declaration(definition)?;
        let path = self.program.checked.resolution.path(definition);
        let result = (|| {
            let interface = self.program.checked.interface(definition);
            let expected_operations: BTreeSet<_> = interface
                .statics
                .iter()
                .filter_map(|formal| {
                    matches!(
                        formal.kind,
                        crate::frontend::check::StaticKind::Operation { .. }
                    )
                    .then_some(&formal.key.name)
                })
                .collect();
            if operations.keys().collect::<BTreeSet<_>>() != expected_operations {
                return Err(error(
                    "static",
                    function.span,
                    "concrete operation bindings do not match declaration",
                ));
            }
            let program = self.program;
            let closed = super::bindings::closed_interface_budgeted(
                program,
                definition,
                &types,
                &naturals,
                &format!("function {path}"),
                function.span,
                |span, cells| self.charge_cells(cells, span),
            )?;
            let resolved_naturals = closed.naturals;
            let resolved_bases = closed.bases;
            for (key, required) in &closed.operations {
                let operation = &operations[&key.name];
                let (ports, effect, _) =
                    operation_signature(operation, &self.definitions, function.span)?;
                if operation.source_effect > required.ceiling()
                    || effect > required.ceiling()
                    || ports.input != &required.input
                    || ports.output != required.output()
                {
                    return Err(error(
                        "type",
                        function.span,
                        "concrete provider width/type mismatch",
                    ));
                }
                self.charge_cells(interface.statics.len(), function.span)?;
                if let Some(id) = required.meaning {
                    let target = &program.meaning_targets[&id];
                    self.charge_cells(target.cells(), function.span)?;
                    // The provider check above retained both exact ports. No
                    // owned output-only type stands in for this signature.
                    let (ports, _, _) =
                        operation_signature(operation, &self.definitions, function.span)?;
                    if ports.input.quantum_basis() != Some(&target.basis)
                        || ports.output.quantum_basis() != Some(&target.codomain)
                    {
                        return Err(error(
                            "type",
                            function.span,
                            "provider and original Meaning have different exact basis trees",
                        ));
                    }
                }
            }
            let mut frame = Frame {
                module: module.clone(),
                lexical: Arc::clone(&function.lexical),
                effect: function.effect,
                steps: Vec::new(),
                fold_body_empty: BTreeMap::new(),
                next_value: 0,
                next_binding: 0,
                live_quantum: BTreeMap::new(),
                peak: 0,
            };
            let mut scope = Scope {
                naturals: resolved_naturals,
                bases: resolved_bases,
                operations: interface
                    .statics
                    .iter()
                    .filter(|formal| {
                        matches!(
                            formal.kind,
                            crate::frontend::check::StaticKind::Operation { .. }
                        )
                    })
                    .map(|formal| (formal.key.clone(), operations[&formal.key.name].clone()))
                    .collect(),
                values: BTreeMap::new(),
                moved: BTreeSet::new(),
            };
            let mut inputs = Vec::new();
            assert_eq!(
                function.arguments.len(),
                closed.parameters.len(),
                "post-judgment projection retains every original parameter"
            );
            for ((pattern, span), ty) in function.arguments.iter().zip(&closed.parameters) {
                let value = frame.fresh(ty, *span)?;
                // Destructuring binds the value's fields, but the declared
                // argument and its exact input interface remain whole.
                bind(pattern, value.clone(), &mut scope, &mut frame)?;
                inputs.push(value);
            }
            self.charge_cells(inputs.iter().map(SourceValue::cells).sum(), function.span)?;
            let output = self.block(&function.body, &mut scope, &mut frame, depth)?;
            expected(&output, &closed.result, function.body.span)?;
            if scope.values.values().any(|b| b.value.ty.linear()) {
                return Err(error(
                    "ownership",
                    function.body.span,
                    "concrete function leaves live quantum bindings",
                ));
            }
            let output_owners = quantum_ids(&output);
            if frame.live_quantum.keys().copied().collect::<BTreeSet<_>>() != output_owners {
                return Err(error(
                    "ownership",
                    function.body.span,
                    "concrete function output does not contain every live owner",
                ));
            }
            self.charge_cells(output.cells(), function.span)?;
            let definition = SourceDefinition {
                original: definition,
                path,
                types,
                naturals,
                operations,
                inputs,
                output,
                // A selected static branch or zero-count fold can emit fewer
                // effects than its fully checked source body. Record the actual
                // operations only; source eligibility still uses the immutable
                // common facts and captured provider contracts above.
                effect: frame
                    .steps
                    .iter()
                    .fold(Effect::Unitary, |effect, step| effect.max(step.effect)),
                steps: frame.steps,
                empty_fold_bodies: frame
                    .fold_body_empty
                    .into_iter()
                    .filter_map(|(body, empty)| empty.then_some(body))
                    .collect(),
                span: function.span,
                peak_quantum: frame.peak,
            };
            let id = self.definitions.len();
            self.definitions.push(definition);
            self.cache.insert(key.clone(), id);
            Ok(id)
        })();
        self.active.remove(&key);
        result.map_err(|e| e.in_module(&module))
    }
    fn pure_provider_interface(
        &self,
        id: usize,
        source_effect: Effect,
        span: Span,
    ) -> Result<crate::frontend::types::UnaryInterface<'_, u32>> {
        let definition = &self.definitions[id];
        let [input] = definition.inputs.as_slice() else {
            return Err(error(
                "type",
                span,
                "pure operation provider requires exactly one quantum input",
            ));
        };
        if source_effect > Effect::Isometry
            || definition.effect > Effect::Isometry
            || !input.ty.is_quantum_owner()
            || !definition.output.ty.is_quantum_owner()
        {
            return Err(error(
                "type",
                span,
                "pure operation provider requires quantum input/output and caller-visible effect at most Isometry",
            ));
        }
        Ok(crate::frontend::types::UnaryInterface {
            input: &input.ty,
            output: &definition.output.ty,
        })
    }
    fn runtime_provider_type(
        &mut self,
        id: usize,
        source_effect: Effect,
        span: Span,
    ) -> Result<SourceType> {
        fn preflight(ty: &SourceType, cells: &mut usize, span: Span) -> Result<(usize, usize)> {
            let before = *cells;
            let size = crate::frontend::check::type_size_budgeted(
                ty,
                4096,
                64,
                false,
                span,
                &mut |span, n| {
                    charge_retained_cells(cells, n, span)
                        .map_err(crate::frontend::check::SourceError::from)
                },
            )
            .map_err(Error::from)?;
            // This charged work includes every original node, including Q,
            // and stack entries; it bounds later comparison and copy work.
            Ok((size.nodes, *cells - before))
        }
        let definition = &self.definitions[id];
        let cells = &mut self.cells;
        let (output_nodes, output_work) = preflight(&definition.output.ty, cells, span)?;
        for input in &definition.inputs {
            let (_, input_work) = preflight(&input.ty, cells, span)?;
            charge_retained_cells(cells, input_work, span)?;
        }
        let mut charge = |span, n| charge_retained_cells(cells, n, span);
        // Preflight above charges stack entries and visits before allocation.
        // Compare borrowed types; no aggregate type or packed owner is made.
        charge(span, output_work + 1)?;
        let preserves_group = match definition.inputs.as_slice() {
            [input] => input.ty == definition.output.ty,
            inputs if !inputs.is_empty() => match &definition.output.ty.kind {
                TypeKind::Tuple(fields) if fields.len() == inputs.len() => inputs
                    .iter()
                    .zip(fields)
                    .all(|(input, field)| &input.ty == field),
                _ => false,
            },
            _ => false,
        };
        charge(span, output_nodes)?;
        let mut pending = Vec::with_capacity(output_nodes);
        pending.push(&definition.output.ty);
        let mut quantum_group = true;
        while let Some(ty) = pending.pop() {
            charge(span, 1)?;
            match &ty.kind {
                TypeKind::Q(_) => {}
                TypeKind::Tuple(fields) if !fields.is_empty() => pending.extend(fields),
                _ => {
                    quantum_group = false;
                    break;
                }
            }
        }
        if source_effect != Effect::Unitary
            || definition.effect != Effect::Unitary
            || !preserves_group
            || !quantum_group
        {
            return Err(error(
                "type",
                span,
                "provider must be unitary and preserve its complete quantum input group",
            ));
        }
        charge(span, output_work)?;
        Ok(definition.output.ty.clone())
    }
    fn resolve(
        &self,
        name: &Reference,
        _scope: &Scope,
        frame: &Frame,
        span: Span,
    ) -> Result<Target> {
        match name.target(&frame.lexical) {
            ResolvedUse::Local(_) => Err(error(
                "name",
                span,
                "concrete function name is lexically shadowed",
            )),
            ResolvedUse::Global(target) => Ok(target),
            ResolvedUse::Unresolved => Err(error("name", span, "unresolved concrete function")),
        }
    }
    fn arguments(
        &mut self,
        definition: DefId,
        arguments: &[Argument],
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<ClosedArguments> {
        self.enter(span)?;
        let result = self.arguments_inner(definition, arguments, scope, frame, depth, span);
        self.active_frames -= 1;
        result
    }
    fn arguments_inner(
        &mut self,
        definition: DefId,
        arguments: &[Argument],
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<ClosedArguments> {
        let interface = self.program.checked.interface(definition);
        if arguments.len() != interface.statics.len() {
            return Err(error(
                "static",
                span,
                "concrete static argument arity mismatch",
            ));
        }
        let mut naturals = BTreeMap::new();
        let mut types = BTreeMap::new();
        let mut operations = BTreeMap::new();
        for (formal, a) in interface.statics.iter().zip(arguments) {
            let name = &formal.key.name;
            match &formal.kind {
                crate::frontend::check::StaticKind::Basis => {
                    let binding = match a {
                        Argument::Basis(basis, at) => concrete_basis_binding(
                            basis,
                            &scope.naturals,
                            &scope.bases,
                            *at,
                            &mut self.cells,
                            &mut self.calls,
                        )?,
                        Argument::Natural(Natural {
                            kind: NatKind::Name(reference),
                            ..
                        }) => {
                            let ty = reference.get(&scope.bases).cloned().ok_or_else(|| {
                                error("static", span, "expected a concrete Basis argument")
                            })?;
                            BasisBinding::checked(ty, span)?
                        }
                        _ => {
                            return Err(error(
                                "static",
                                span,
                                "expected a concrete Basis argument",
                            ));
                        }
                    };
                    types.insert(name.clone(), binding);
                }
                crate::frontend::check::StaticKind::Natural => {
                    let Argument::Natural(n) = a else {
                        return Err(error("static", span, "expected concrete natural"));
                    };
                    naturals.insert(
                        name.clone(),
                        natural(n, &scope.naturals, &mut self.cells, &mut self.calls)?,
                    );
                }
                crate::frontend::check::StaticKind::Operation { .. } => {
                    operations.insert(name.clone(), self.operation(a, scope, frame, depth, span)?);
                }
            }
        }
        Ok((types, naturals, operations))
    }
    fn operation(
        &mut self,
        argument: &Argument,
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceOperation> {
        self.enter(span)?;
        let result = self.operation_inner(argument, scope, frame, depth, span);
        self.active_frames -= 1;
        result
    }
    fn operation_inner(
        &mut self,
        argument: &Argument,
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceOperation> {
        match argument {
            Argument::Natural(Natural {
                kind: NatKind::Name(name),
                ..
            }) if name.get(&scope.operations).is_some() => {
                let operation = name.get(&scope.operations).unwrap();
                if operation.constructor_cells != 0 {
                    self.charge_cells(operation.expanded_key_cells() * 2, span)?;
                }
                Ok(operation.clone())
            }
            Argument::Natural(Natural {
                kind: NatKind::Name(name),
                span,
                ..
            }) => self.provider(name, &[], scope, frame, depth, *span),
            Argument::Definition(name, arguments, span) => {
                self.provider(name, arguments, scope, frame, depth, *span)
            }
            Argument::Checked(implementation, meaning, span) => {
                let argument = Argument::Natural(Natural {
                    kind: NatKind::Name(implementation.clone()),
                    span: *span,
                });
                let mut operation = self.operation(&argument, scope, frame, depth, *span)?;
                let Target::Declaration(id) = self.resolve(meaning, scope, frame, *span)? else {
                    return Err(error(
                        "meaning",
                        *span,
                        "checked_op requires an original Meaning declaration",
                    ));
                };
                let target = self.program.meaning_targets.get(&id).ok_or_else(|| {
                    error(
                        "meaning",
                        *span,
                        "checked_op requires an original finite Meaning",
                    )
                })?;
                let (ports, effect, _) = operation_signature(&operation, &self.definitions, *span)?;
                if operation.source_effect > Effect::Isometry || effect > Effect::Isometry {
                    return Err(error(
                        "effect",
                        *span,
                        "checked_op requires a pure provider",
                    ));
                }
                if ports.input.quantum_basis() != Some(&target.basis)
                    || ports.output.quantum_basis() != Some(&target.codomain)
                {
                    return Err(error(
                        "type",
                        *span,
                        "checked_op provider and Meaning have different exact basis trees",
                    ));
                }
                self.charge_cells(
                    target.cells() + operation.meanings.len() + frame.module.len() + 1,
                    *span,
                )?;
                let mut meanings = operation.meanings.to_vec();
                meanings.push(ExplicitMeaning {
                    id,
                    span: *span,
                    module: frame.module.clone(),
                });
                operation.meanings = meanings.into();
                Ok(operation)
            }
            Argument::Repeat(count, child, span) => {
                let child = self.operation(child, scope, frame, depth, *span)?;
                if child.target().is_none_or(|id| {
                    self.definitions[id].inputs.len() == 1
                        && self.definitions[id].inputs[0].ty.is_quantum_owner()
                        && self.definitions[id].output.ty.is_quantum_owner()
                }) {
                    let (ports, _, _) = operation_signature(&child, &self.definitions, *span)?;
                    if ports.input != ports.output {
                        return Err(error(
                            "type",
                            *span,
                            "operation repetition requires identical input and output type trees, including for zero repetitions",
                        ));
                    }
                }
                let count = match count {
                    Count::Natural(n) => {
                        natural(n, &scope.naturals, &mut self.cells, &mut self.calls)?
                    }
                    Count::Power(n) => {
                        let e = natural(n, &scope.naturals, &mut self.cells, &mut self.calls)?;
                        if e > 8 {
                            return Err(error("limit", *span, "repeat exponent exceeds eight"));
                        }
                        1u32 << e
                    }
                };
                let repetitions = count
                    .checked_mul(child.repetitions)
                    .ok_or_else(|| error("limit", *span, "repeat multiplicity overflow"))?;
                if count > 256 || repetitions > 256 {
                    return Err(error("limit", *span, "repeat count/product exceeds 256"));
                }
                let constructor_cells = if child.constructor_cells == 0 {
                    0
                } else {
                    self.charge_cells(2, *span)?;
                    child.expanded_key_cells() + 1
                };
                Ok(SourceOperation {
                    constructor_cells,
                    source_effect: child.source_effect,
                    kind: OperationKind::Repeat(count, Box::new(child)),
                    meanings: Arc::from([]),
                    module: frame.module.clone(),
                    span: *span,
                    repetitions,
                })
            }
            Argument::Constructed(constructor, arguments, span) => {
                self.construct_operation(*constructor, arguments, scope, frame, depth, *span)
            }
            _ => Err(error(
                "static",
                span,
                "expected concrete operation provider",
            )),
        }
    }
    fn construct_operation(
        &mut self,
        constructor: OperationConstructor,
        arguments: &[Argument],
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceOperation> {
        let arity = if matches!(
            constructor,
            OperationConstructor::Adjoint | OperationConstructor::Controlled
        ) {
            1
        } else {
            2
        };
        if arguments.len() != arity {
            return Err(error(
                "static",
                span,
                "operation constructor arity mismatch",
            ));
        }
        self.charge_cells(arity + 8, span)?;
        let children = arguments
            .iter()
            .map(|argument| self.operation(argument, scope, frame, depth, span))
            .collect::<Result<Vec<_>>>()?;
        self.finish_constructed_operation(constructor, children, frame, span)
    }
    /// Finish already-resolved children through the one constructor contract.
    /// Callers charge the child vector before allocation; source identities and
    /// original Meaning annotations remain on those children.
    fn finish_constructed_operation(
        &mut self,
        constructor: OperationConstructor,
        children: Vec<SourceOperation>,
        frame: &Frame,
        span: Span,
    ) -> Result<SourceOperation> {
        let source_effect = children.iter().fold(Effect::Unitary, |effect, child| {
            effect.max(child.source_effect)
        });
        if source_effect > Effect::Isometry
            || (matches!(
                constructor,
                OperationConstructor::Adjoint | OperationConstructor::Controlled
            ) && source_effect != Effect::Unitary)
            || (constructor == OperationConstructor::Conjugate
                && children[0].source_effect != Effect::Unitary)
        {
            return Err(error(
                "effect",
                span,
                "operation constructor exceeds its caller-visible source effect contract",
            ));
        }
        let signatures = children
            .iter()
            .map(|operation| operation_signature(operation, &self.definitions, span))
            .collect::<Result<Vec<_>>>()?;
        // Precharge every exact tree before constructing or cloning any new
        // interface. All old leaf/repetition paths retain their accounting.
        for (ports, _, _) in &signatures {
            for ty in [ports.input, ports.output] {
                crate::frontend::check::type_size_budgeted(
                    ty,
                    4096,
                    64,
                    false,
                    span,
                    &mut |span, cells| {
                        charge_retained_cells(&mut self.cells, cells, span)
                            .map_err(crate::frontend::check::SourceError::from)
                    },
                )
                .map_err(Error::from)?;
            }
        }
        let (a, effect, peak) = &signatures[0];
        let (input, output, effect, peak) = match constructor {
            OperationConstructor::Adjoint => {
                if *effect != Effect::Unitary {
                    return Err(error(
                        "effect",
                        span,
                        "adjoint requires a two-sided principal-Unitary operation",
                    ));
                }
                (a.output.clone(), a.input.clone(), *effect, *peak)
            }
            OperationConstructor::Controlled => {
                if *effect != Effect::Unitary || a.input != a.output {
                    return Err(error(
                        "type",
                        span,
                        "controlled operation requires an exact unitary endomorphism",
                    ));
                }
                let input = SourceType::quantum(SourceType::pair(
                    SourceType::bit(),
                    a.input
                        .quantum_basis()
                        .expect("checked quantum arrow")
                        .clone(),
                ));
                (input.clone(), input, *effect, peak + 1)
            }
            OperationConstructor::Then | OperationConstructor::Conjugate => {
                let (b, b_effect, b_peak) = &signatures[1];
                let conjugate = constructor == OperationConstructor::Conjugate;
                if (if conjugate { a.input } else { a.output }) != b.input {
                    return Err(error(
                        "type",
                        span,
                        "operation sequence middle type trees differ",
                    ));
                }
                if conjugate && (*effect != Effect::Unitary || b.input != b.output) {
                    return Err(error(
                        "type",
                        span,
                        "conjugation requires a two-sided outer arrow and endomorphic middle",
                    ));
                }
                (
                    if conjugate {
                        a.output.clone()
                    } else {
                        a.input.clone()
                    },
                    if conjugate {
                        a.output.clone()
                    } else {
                        b.output.clone()
                    },
                    (*effect).max(*b_effect),
                    (*peak).max(*b_peak),
                )
            }
            OperationConstructor::Tensor => {
                let (b, b_effect, b_peak) = &signatures[1];
                let basis =
                    |ty: &SourceType| ty.quantum_basis().expect("checked quantum arrow").clone();
                let input = SourceType::quantum(SourceType::pair(basis(a.input), basis(b.input)));
                let output =
                    SourceType::quantum(SourceType::pair(basis(a.output), basis(b.output)));
                let width = |ty: &SourceType| {
                    ty.quantum_basis()
                        .and_then(SourceType::basis_width)
                        .map(|n| n as usize)
                        .ok_or_else(|| {
                            error("limit", span, "operation basis width exceeds capacity")
                        })
                };
                let peak = (peak + width(b.input)?).max(b_peak + width(a.output)?);
                (input, output, (*effect).max(*b_effect), peak)
            }
        };
        if peak > super::MAX_LIVE_QUBITS {
            return Err(error(
                "limit",
                span,
                "operation constructor exceeds existing live-qubit capacity",
            ));
        }
        let constructor_cells = 1 + children
            .iter()
            .map(SourceOperation::expanded_key_cells)
            .sum::<usize>();
        // A constructor does not reset the nested repetition product of a
        // child. Keep the largest path so a subsequent power observes the
        // same existing per-path bound as directly nested repetitions.
        let repetitions = children
            .iter()
            .map(|operation| operation.repetitions)
            .max()
            .expect("operation constructor has checked nonzero arity");
        self.charge_cells(constructor_cells * 2, span)?;
        Ok(SourceOperation {
            constructor_cells,
            source_effect,
            kind: OperationKind::Constructed(Arc::new(ConstructedOperation {
                constructor,
                children,
                ports: OperationPorts {
                    input,
                    output,
                    effect,
                    peak,
                },
            })),
            meanings: Arc::from([]),
            module: frame.module.clone(),
            span,
            repetitions,
        })
    }
    fn provider(
        &mut self,
        name: &Reference,
        arguments: &[Argument],
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceOperation> {
        self.enter(span)?;
        let result = self.provider_inner(name, arguments, scope, frame, depth, span);
        self.active_frames -= 1;
        result
    }
    fn provider_inner(
        &mut self,
        name: &Reference,
        arguments: &[Argument],
        scope: &Scope,
        frame: &Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceOperation> {
        let Target::Declaration(definition) = self.resolve(name, scope, frame, span)? else {
            return Err(error(
                "unsupported",
                span,
                "primitive operation references are outside this preparation profile",
            ));
        };
        let source_effect = self.source_effect(definition, frame, span)?;
        if source_effect > Effect::Isometry {
            return Err(error(
                "effect",
                span,
                "operation provider's caller-visible effect must be pure",
            ));
        }
        let (types, naturals, operations) =
            self.arguments(definition, arguments, scope, frame, depth, span)?;
        let id = self.function(definition, types, naturals, operations, depth + 1)?;
        let definition = &self.definitions[id];
        if definition.inputs.len() == 1
            && definition.inputs[0].ty.is_quantum_owner()
            && definition.output.ty.is_quantum_owner()
        {
            self.pure_provider_interface(id, source_effect, span)?;
        } else {
            self.runtime_provider_type(id, source_effect, span)?;
        }
        Ok(SourceOperation {
            kind: OperationKind::Definition(id),
            source_effect,
            meanings: Arc::from([]),
            module: frame.module.clone(),
            span,
            repetitions: 1,
            constructor_cells: 0,
        })
    }
    fn block(
        &mut self,
        block: &Block,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        self.enter(block.span)?;
        let result = self.block_inner(block, scope, frame, depth);
        self.active_frames -= 1;
        result
    }
    fn block_inner(
        &mut self,
        block: &Block,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        let initial = scope.values.clone();
        let initial_ids: BTreeSet<_> = initial.values().map(|b| b.identity).collect();
        let mut local_naturals = Vec::new();
        for statement in &block.statements {
            match statement {
                Statement::StaticLet(name, value) => {
                    self.charge_cells(4 + 2 * name.name.len(), value.span)?;
                    let value = natural(value, &scope.naturals, &mut self.cells, &mut self.calls)?;
                    let key = name.key.clone();
                    scope.naturals.insert(key.clone(), value);
                    local_naturals.push(key);
                }
                Statement::Let(pattern, expr) => {
                    let value = self.expr(expr, scope, frame, depth)?;
                    bind(pattern, value, scope, frame)?;
                }
                Statement::Drop(expr) => {
                    if self.expr(expr, scope, frame, depth)?.ty.linear() {
                        return Err(error(
                            "ownership",
                            expr.span,
                            "concrete expression discards quantum owner",
                        ));
                    }
                }
            }
        }
        let result = self.expr(&block.result, scope, frame, depth)?;
        for key in local_naturals {
            scope.naturals.remove(&key);
        }
        if scope
            .values
            .values()
            .any(|b| !initial_ids.contains(&b.identity) && b.value.ty.linear())
        {
            return Err(error(
                "ownership",
                block.span,
                "concrete local quantum owner escapes its lexical block",
            ));
        }
        scope.values = initial
            .into_iter()
            .filter_map(|(key, original)| {
                if scope.moved.contains(&original.identity) {
                    return None;
                }
                if original.value.ty.linear() {
                    let current = scope.values.get(&key)?;
                    (current.identity == original.identity).then(|| (key, current.clone()))
                } else {
                    Some((key, original))
                }
            })
            .collect();
        Ok(result)
    }
    fn expr(
        &mut self,
        expr: &Expr,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        self.enter(expr.span)?;
        let result = self.expr_inner(expr, scope, frame, depth);
        self.active_frames -= 1;
        result
    }
    fn runtime_call(
        &mut self,
        call: RuntimeCall<'_>,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        let RuntimeCall {
            name,
            arguments,
            inputs,
            span,
        } = call;
        if let Some(op) = name.get(&scope.operations).cloned() {
            let values = inputs.evaluate(self, scope, frame, depth)?;
            return self.operation_step(StepKind::Apply(op), values, frame, span);
        }
        let target = self.resolve(name, scope, frame, span)?;
        if let Target::Primitive(id) = target {
            let kind = Primitive::from_language(id).ok_or_else(|| {
                error(
                    "unsupported",
                    span,
                    format!(
                        "selected concrete preparation does not support {}",
                        id.spelling()
                    ),
                )
            })?;
            let signature = kind.signature();
            // These contracts reject arity before evaluating the sole
            // argument; its complete work is then retained exactly once.
            if signature.types.dependent() || matches!(kind, Primitive::Unit | Primitive::Finish) {
                if arguments.len() != signature.natural_arity {
                    return Err(error(
                        "static",
                        span,
                        "concrete primitive natural arity mismatch",
                    ));
                }
                if inputs.len() != signature.types.runtime_arity() {
                    return Err(error("type", span, "concrete operation arity mismatch"));
                }
            }
            let naturals = arguments
                .iter()
                .map(|a| {
                    let Argument::Natural(n) = a else {
                        return Err(error(
                            "static",
                            span,
                            "primitive requires natural arguments",
                        ));
                    };
                    natural(n, &scope.naturals, &mut self.cells, &mut self.calls)
                })
                .collect::<Result<Vec<_>>>()?;
            let values = inputs.evaluate(self, scope, frame, depth)?;
            let (types, output, effect) = primitive(
                kind,
                &naturals,
                &values.iter().map(|value| &value.ty).collect::<Vec<_>>(),
                span,
                self.phase_limit,
            )?;
            self.step(
                StepKind::Primitive(kind, naturals),
                types,
                output,
                effect,
                values,
                frame,
                span,
                0,
            )
        } else {
            let Target::Declaration(definition) = target else {
                unreachable!("primitive handled above")
            };
            let source_effect = self.source_effect(definition, frame, span)?;
            self.require_effect(source_effect, frame, span)?;
            let (types, naturals, operations) =
                self.arguments(definition, arguments, scope, frame, depth, span)?;
            let outer = self
                .active_call
                .replace((name.site.definition(), definition, span));
            let result = self.function(definition, types, naturals, operations.clone(), depth + 1);
            self.active_call = outer;
            let id = result?;
            let definition = &self.definitions[id];
            let types = definition.inputs.iter().map(|v| v.ty.clone()).collect();
            let output = definition.output.ty.clone();
            let effect = definition.effect;
            let peak = definition.peak_quantum;
            let values = inputs.evaluate(self, scope, frame, depth)?;
            self.step(
                StepKind::Call {
                    definition: id,
                    operations,
                    instrument: None,
                },
                types,
                output,
                effect,
                values,
                frame,
                span,
                peak,
            )
        }
    }
    // Keep contract-lowering temporaries out of the recursive expression frame.
    #[inline(never)]
    fn apply_contract(
        &mut self,
        implementation: &Reference,
        specification: &Reference,
        value: SourceValue,
        frame: &mut Frame,
        depth: usize,
        span: Span,
    ) -> Result<SourceValue> {
        let resolve = |reference: &Reference| match reference.target(&frame.lexical) {
            ResolvedUse::Global(Target::Declaration(id)) => Ok(id),
            _ => Err(error(
                "type",
                span,
                "apply_contract requires original global declarations",
            )),
        };
        let implementation = resolve(implementation)?;
        let specification = resolve(specification)?;
        let source_effect = self.source_effect(implementation, frame, span)?;
        self.require_effect(source_effect, frame, span)?;
        let id = self.function(
            implementation,
            BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
            depth + 1,
        )?;
        if source_effect == Effect::Observe {
            if self.source_effect(specification, frame, span)? != Effect::Observe {
                return Err(error(
                    "effect",
                    span,
                    "observing contracts require two caller-visible Observe source effects",
                ));
            }
            if self.definitions[id].effect != Effect::Observe {
                return Err(error("unsupported", span, OBSERVING_CONTRACT_PROFILE));
            }
            let expected = self.function(
                specification,
                BTreeMap::new(),
                BTreeMap::new(),
                BTreeMap::new(),
                depth + 1,
            )?;
            if self.definitions[expected].effect != Effect::Observe {
                return Err(error("unsupported", span, OBSERVING_CONTRACT_PROFILE));
            }
            let definition = &self.definitions[id];
            let types = definition.inputs.iter().map(|v| v.ty.clone()).collect();
            let ty = definition.output.ty.clone();
            let peak = definition.peak_quantum;
            return self.step(
                StepKind::Call {
                    definition: id,
                    operations: BTreeMap::new(),
                    instrument: Some((implementation, specification)),
                },
                types,
                ty,
                Effect::Observe,
                vec![value],
                frame,
                span,
                peak,
            );
        }
        if source_effect != Effect::Unitary {
            return Err(error(
                "unsupported",
                span,
                "selected pure function-contract lowering requires caller-visible Unitary; a sharper implementation effect cannot replace the public contract",
            ));
        }
        if self.program.checked.interface(specification).kind
            != crate::frontend::ast::FnKind::Meaning
            && self.source_effect(specification, frame, span)? != Effect::Unitary
        {
            return Err(error(
                "effect",
                span,
                "pure function contracts require two caller-visible Unitary source effects",
            ));
        }
        let definition = &self.definitions[id];
        if definition.effect != Effect::Unitary
            || definition.inputs.len() != 1
            || definition.inputs[0].ty != definition.output.ty
            || definition.output.ty.quantum_basis().is_none()
        {
            return Err(error(
                "type",
                span,
                "function contracts require a closed principal-Unitary exact quantum endomorphism",
            ));
        }
        let ty = definition.output.ty.clone();
        let peak = definition.peak_quantum;
        self.step(
            StepKind::Contract(implementation, specification),
            vec![ty.clone()],
            ty,
            Effect::Unitary,
            vec![value],
            frame,
            span,
            peak,
        )
    }
    fn expr_inner(
        &mut self,
        expr: &Expr,
        scope: &mut Scope,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<SourceValue> {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Unit => Ok(SourceValue::unit()),
            ExprKind::CoherentLift { .. } => self.coherent_lift(expr, scope, frame, depth),
            ExprKind::Boolean(operation, operands) => {
                use crate::frontend::ordinary::{self, OperandFailure};
                let values = ordinary::evaluate(
                    *operation,
                    operands.iter(),
                    &mut (&mut *self, &mut *scope, &mut *frame),
                    |(builder, scope, frame), operand| builder.expr(operand, scope, frame, depth),
                    |value| value.ty.clone(),
                    |_, failure| match failure {
                        OperandFailure::Arity { expected, actual } => error(
                            "type",
                            span,
                            format!(
                                "Boolean operation requires {expected} operands, found {actual}"
                            ),
                        ),
                        OperandFailure::Type(ty) => error(
                            "type",
                            span,
                            format!(
                                "{} requires ordinary Bit operands, found {:?}",
                                operation.operator(),
                                ty.sized_debug()
                            ),
                        ),
                    },
                )?;
                self.step(
                    StepKind::Boolean(*operation),
                    vec![SourceType::bit(); operation.arity()],
                    operation.result_type(),
                    Effect::Unitary,
                    values,
                    frame,
                    span,
                    0,
                )
            }
            ExprKind::Name(name) => {
                let b = name.get(&scope.values).cloned().ok_or_else(|| {
                    error(
                        "ownership",
                        span,
                        "concrete binding is unavailable or moved",
                    )
                })?;
                if b.value.ty.linear() {
                    scope
                        .values
                        .remove(name.local.as_ref().expect("resolved runtime binding"));
                    scope.moved.insert(b.identity);
                }
                Ok(b.value)
            }
            ExprKind::Tuple(fields) => {
                let mut values = Vec::new();
                let mut cells = 2usize;
                for field in fields {
                    let value = self.expr(field, scope, frame, depth)?;
                    cells = cells
                        .saturating_add(value.cells())
                        .saturating_add(value.ty.cells());
                    if cells > 4096 {
                        return Err(error(
                            "limit",
                            span,
                            "inferred concrete value exceeds 4096 cells",
                        ));
                    }
                    values.push(value);
                }
                Ok(SourceValue::tuple(values))
            }
            ExprKind::AccessCall(name, arguments, inputs, accesses, selections) => {
                if selections.iter().any(Option::is_some) {
                    return self.place_call(
                        name, arguments, inputs, accesses, selections, scope, frame, depth, span,
                    );
                }
                self.charge_cells(inputs.len().saturating_mul(3), span)?;
                let mut owners = Vec::new();
                let mut seen = BTreeSet::new();
                for input in inputs {
                    let ExprKind::Name(owner) = &input.kind else {
                        return Err(error(
                            "unsupported",
                            input.span,
                            "exclusive access requires a lexical owner",
                        ));
                    };
                    let key = owner.local.as_ref().ok_or_else(|| {
                        error("ownership", input.span, "exclusive owner is unavailable")
                    })?;
                    let binding = scope.values.get(key).ok_or_else(|| {
                        error("ownership", input.span, "exclusive owner is consumed")
                    })?;
                    if !binding.value.ty.is_quantum_owner() || !seen.insert(binding.identity) {
                        return Err(error(
                            "ownership",
                            input.span,
                            "exclusive access requires distinct live Q<A> owners",
                        ));
                    }
                    self.charge_cells(key.name.len() + binding.value.cells(), input.span)?;
                    owners.push((key.clone(), binding.identity, binding.value.ty.clone()));
                }
                // Borrow the original projected references and arguments. No
                // occurrence is cloned or resolved again to adapt ownership.
                let first_step = frame.steps.len();
                let value = self.runtime_call(
                    RuntimeCall {
                        name,
                        arguments,
                        inputs: RuntimeInputs::Expressions(inputs),
                        span,
                    },
                    scope,
                    frame,
                    depth,
                )?;
                if frame.steps.len() != first_step + 1 {
                    return Err(error(
                        "preservation",
                        span,
                        "access call must retain one original ordered source step",
                    ));
                }
                frame.steps[first_step].accesses = accesses.clone();
                // Elaboration retains obligations; transport profiles must
                // discharge control sectors before claiming source acceptance.
                frame.steps[first_step].check_access_shape()?;
                let returned = if owners.len() == 1 {
                    vec![value]
                } else {
                    value.fields
                };
                if returned.len() != owners.len()
                    || returned
                        .iter()
                        .zip(&owners)
                        .any(|(value, (_, _, ty))| !value.ty.is_quantum_owner() || value.ty != *ty)
                {
                    return Err(error(
                        "type",
                        span,
                        "exclusive call must return the same exact ordered owner interface",
                    ));
                }
                for ((key, identity, _), value) in owners.into_iter().zip(returned) {
                    scope.moved.remove(&identity);
                    scope.values.insert(key, Binding { identity, value });
                }
                Ok(SourceValue::unit())
            }
            ExprKind::Call(name, arguments, inputs) => self.runtime_call(
                RuntimeCall {
                    name,
                    arguments,
                    inputs: RuntimeInputs::Expressions(inputs),
                    span,
                },
                scope,
                frame,
                depth,
            ),
            ExprKind::Apply(argument, input) => {
                let op = self.operation(argument, scope, frame, depth, span)?;
                let value = self.expr(input, scope, frame, depth)?;
                self.operation_step(StepKind::Apply(op), vec![value], frame, span)
            }
            ExprKind::ApplyContract(implementation, specification, input) => {
                let value = self.expr(input, scope, frame, depth)?;
                self.apply_contract(implementation, specification, value, frame, depth, span)
            }
            ExprKind::Adjoint(argument, input) => {
                let op = self.operation(argument, scope, frame, depth, span)?;
                let formal = matches!(argument, Argument::Natural(Natural {
                    kind: NatKind::Name(name), ..
                }) if name.get(&scope.operations).is_some());
                // Unary arrows exchange their exact ports under adjoint through
                // the same inverse constructor and source replay as opaque Ops.
                // Multi-owner runtime groups retain their endomorphic rule.
                let unary = op.target().is_none_or(|id| {
                    let definition = &self.definitions[id];
                    definition.inputs.len() == 1
                        && definition.inputs[0].ty.quantum_basis().is_some()
                        && definition.output.ty.quantum_basis().is_some()
                });
                let kind = if formal || unary {
                    let (ports, _, _) = operation_signature(&op, &self.definitions, span)?;
                    if ports.input != ports.output {
                        self.charge_cells(9, span)?;
                        StepKind::Apply(self.finish_constructed_operation(
                            OperationConstructor::Adjoint,
                            vec![op],
                            frame,
                            span,
                        )?)
                    } else {
                        StepKind::Adjoint(op)
                    }
                } else {
                    StepKind::Adjoint(op)
                };
                let value = self.expr(input, scope, frame, depth)?;
                self.operation_step(kind, vec![value], frame, span)
            }
            ExprKind::Controlled(argument, inputs) => {
                let op = self.operation(argument, scope, frame, depth, span)?;
                let values = inputs
                    .iter()
                    .map(|e| self.expr(e, scope, frame, depth))
                    .collect::<Result<_>>()?;
                self.operation_step(StepKind::Controlled(op), values, frame, span)
            }
            ExprKind::If(condition, yes, no) => {
                let branch =
                    if predicate(condition, &scope.naturals, &mut self.cells, &mut self.calls)? {
                        yes
                    } else {
                        no
                    };
                self.block(branch, scope, frame, depth)
            }
            ExprKind::Fold {
                index,
                start,
                end,
                carry,
                initial,
                body,
            } => {
                let start = natural(start, &scope.naturals, &mut self.cells, &mut self.calls)?;
                let end = natural(end, &scope.naturals, &mut self.cells, &mut self.calls)?;
                let count = end
                    .checked_sub(start)
                    .ok_or_else(|| error("size", span, "negative concrete fold range"))?;
                crate::frontend::work::charge(
                    "fold_iterations",
                    "iterations",
                    MAX_FOLDS,
                    self.folds,
                    count as usize,
                );
                self.folds = self
                    .folds
                    .checked_add(count as usize)
                    .ok_or_else(|| error("limit", span, "fold accounting overflow"))?;
                if self.folds > MAX_FOLDS {
                    return Err(error(
                        "limit",
                        span,
                        "concrete source exceeds 1024 aggregate fold iterations",
                    ));
                }
                self.charge_cells(1, body.span)?;
                frame
                    .fold_body_empty
                    .entry((body.span.start, body.span.end))
                    .and_modify(|empty| *empty &= count == 0)
                    .or_insert(count == 0);
                let mut value = self.expr(initial, scope, frame, depth)?;
                let carry_type = value.ty.clone();
                for index_value in start..end {
                    let mut inner = scope.clone();
                    inner.values.retain(|_, b| !b.value.ty.linear());
                    inner.naturals.insert(index.key().clone(), index_value);
                    bind(carry, value, &mut inner, frame)?;
                    value = self.block(body, &mut inner, frame, depth)?;
                    expected(&value, &carry_type, body.span)?;
                    if inner.values.values().any(|b| b.value.ty.linear()) {
                        return Err(error(
                            "ownership",
                            body.span,
                            "concrete fold leaves carry owner live",
                        ));
                    }
                }
                Ok(value)
            }
        }
    }
    fn operation_step(
        &mut self,
        kind: StepKind,
        inputs: Vec<SourceValue>,
        frame: &mut Frame,
        span: Span,
    ) -> Result<SourceValue> {
        let (op, controlled) = match &kind {
            StepKind::Apply(op) | StepKind::Adjoint(op) => (op, false),
            StepKind::Controlled(op) => (op, true),
            _ => unreachable!(),
        };
        self.require_effect(op.source_effect, frame, span)?;
        if !matches!(kind, StepKind::Apply(_)) && op.source_effect != Effect::Unitary {
            return Err(error(
                "effect",
                span,
                "operation transform requires caller-visible Unitary effect",
            ));
        }
        if op.target().is_none() {
            let (ports, effect, peak) = operation_signature(op, &self.definitions, span)?;
            if !matches!(kind, StepKind::Apply(_)) && effect != Effect::Unitary {
                return Err(error(
                    "effect",
                    span,
                    "operation transform requires principal Unitary effect",
                ));
            }
            if controlled && ports.input != ports.output {
                return Err(error(
                    "type",
                    span,
                    "controlled operation requires an exact endomorphism",
                ));
            }
            for ty in [ports.input, ports.output] {
                crate::frontend::check::type_size_budgeted(
                    ty,
                    4096,
                    64,
                    false,
                    span,
                    &mut |span, cells| {
                        charge_retained_cells(&mut self.cells, cells, span)
                            .map_err(crate::frontend::check::SourceError::from)
                    },
                )
                .map_err(Error::from)?;
            }
            let (input, output) = if matches!(kind, StepKind::Adjoint(_)) {
                (ports.output.clone(), ports.input.clone())
            } else {
                (ports.input.clone(), ports.output.clone())
            };
            let (types, output) = if controlled {
                (vec![bit(), input], tuple(vec![bit(), output]))
            } else {
                (vec![input], output)
            };
            return self.step(
                kind,
                types,
                output,
                effect,
                inputs,
                frame,
                span,
                peak + usize::from(controlled),
            );
        }
        let target_id = op.target().expect("checked original leaf provider");
        let definition = &self.definitions[target_id];
        if matches!(kind, StepKind::Apply(_))
            && definition.inputs.len() == 1
            && (op.source_effect != Effect::Unitary
                || definition.effect != Effect::Unitary
                || definition.inputs[0].ty != definition.output.ty)
        {
            self.pure_provider_interface(target_id, op.source_effect, span)?;
            let effect = definition.effect;
            let peak = definition.peak_quantum;
            for ty in [&definition.inputs[0].ty, &definition.output.ty] {
                crate::frontend::check::type_size_budgeted(
                    ty,
                    4096,
                    64,
                    false,
                    span,
                    &mut |span, cells| {
                        charge_retained_cells(&mut self.cells, cells, span)
                            .map_err(crate::frontend::check::SourceError::from)
                    },
                )
                .map_err(Error::from)?;
            }
            let input = definition.inputs[0].ty.clone();
            let output = definition.output.ty.clone();
            return self.step(kind, vec![input], output, effect, inputs, frame, span, peak);
        }
        let target = self.runtime_provider_type(target_id, op.source_effect, span)?;
        let (types, output) = if controlled {
            (vec![bit(), target.clone()], tuple(vec![bit(), target]))
        } else {
            (vec![target.clone()], target)
        };
        let peak = self.definitions[target_id].peak_quantum + usize::from(controlled);
        self.step(
            kind,
            types,
            output,
            Effect::Unitary,
            inputs,
            frame,
            span,
            peak,
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn step(
        &mut self,
        kind: StepKind,
        types: Vec<SourceType>,
        output_type: SourceType,
        effect: Effect,
        inputs: Vec<SourceValue>,
        frame: &mut Frame,
        span: Span,
        child_peak: usize,
    ) -> Result<SourceValue> {
        if effect > frame.effect {
            return Err(error(
                "effect",
                span,
                "concrete operation exceeds declared effect",
            ));
        }
        if inputs.len() != types.len() {
            return Err(error("type", span, "concrete operation arity mismatch"));
        }
        for (v, ty) in inputs.iter().zip(types) {
            expected(v, &ty, span)?;
        }
        let before: usize = frame.live_quantum.values().sum();
        let input_width: usize = inputs.iter().map(|v| v.ty.quantum_width()).sum();
        if child_peak > 0 {
            frame.observe_width(
                before
                    .checked_sub(input_width)
                    .and_then(|n| n.checked_add(child_peak))
                    .ok_or_else(|| error("limit", span, "concrete width accounting overflow"))?,
                span,
            )?;
        }
        let mut consumed = BTreeSet::new();
        for input in &inputs {
            for id in quantum_ids(input) {
                if !consumed.insert(id) || frame.live_quantum.remove(&id).is_none() {
                    return Err(error(
                        "ownership",
                        span,
                        "concrete source step aliases or consumes an unavailable owner",
                    ));
                }
            }
        }
        crate::frontend::work::charge("source_steps", "steps", MAX_STEPS, self.steps, 1);
        self.steps = self
            .steps
            .checked_add(1)
            .ok_or_else(|| error("limit", span, "source step count overflow"))?;
        if self.steps > MAX_STEPS {
            return Err(error(
                "limit",
                span,
                "source proposal exceeds 10000 ordered steps",
            ));
        }
        self.charge_cells(
            inputs
                .iter()
                .map(SourceValue::cells)
                .sum::<usize>()
                .checked_add(output_type.value_cells())
                .ok_or_else(|| error("limit", span, "value cell accounting overflow"))?,
            span,
        )?;
        let output = frame.fresh(&output_type, span)?;
        frame.steps.push(SourceStep {
            module: frame.module.clone(),
            span,
            kind,
            inputs,
            output: output.clone(),
            effect,
            accesses: Vec::new(),
        });
        Ok(output)
    }
}
impl Frame {
    fn observe_width(&mut self, width: usize, span: Span) -> Result<()> {
        if width > super::MAX_LIVE_QUBITS {
            return Err(error(
                "limit",
                span,
                "concrete source exceeds 16 live quantum wires",
            ));
        }
        self.peak = self.peak.max(width);
        Ok(())
    }
    fn fresh(&mut self, ty: &SourceType, span: Span) -> Result<SourceValue> {
        concrete_capacity(ty, span)?;
        if ty.value_cells() > 4096 {
            return Err(error("limit", span, "concrete value exceeds 4096 cells"));
        }
        if matches!(ty.kind, TypeKind::Unit) {
            return Ok(SourceValue::unit());
        }
        if let TypeKind::Tuple(fields) = &ty.kind {
            return Ok(SourceValue::tuple(
                fields
                    .iter()
                    .map(|t| self.fresh(t, span))
                    .collect::<Result<_>>()?,
            ));
        }
        let identity = self.next_value;
        self.next_value = identity
            .checked_add(1)
            .ok_or_else(|| error("limit", span, "source value identity exhausted"))?;
        if ty.is_quantum() {
            self.live_quantum.insert(identity, ty.quantum_width());
            self.observe_width(self.live_quantum.values().sum(), span)?;
        }
        Ok(SourceValue {
            ty: ty.clone(),
            identity: Some(identity),
            fields: Vec::new(),
        })
    }
}
fn quantum_ids(value: &SourceValue) -> BTreeSet<u32> {
    if value.ty.is_quantum() {
        BTreeSet::from([value.identity.unwrap()])
    } else {
        value.fields.iter().flat_map(quantum_ids).collect()
    }
}
fn bind_name(
    name: &BindingName,
    value: SourceValue,
    span: Span,
    scope: &mut Scope,
    frame: &mut Frame,
) -> Result<()> {
    let retained: usize = scope
        .values
        .iter()
        .filter(|(key, _)| name.shadowed.as_ref() != Some(*key))
        .map(|(_, b)| b.value.cells())
        .sum();
    if retained.saturating_add(value.cells()) > 16_384 {
        return Err(error(
            "limit",
            span,
            "concrete scope exceeds 16384 retained value cells",
        ));
    }
    if name.shadowed.as_ref().is_some_and(|key| {
        scope.naturals.contains_key(key)
            || scope.operations.contains_key(key)
            || scope.values.get(key).is_some_and(|b| b.value.ty.linear())
    }) {
        return Err(error(
            "ownership",
            span,
            "concrete binding shadows a static name or live quantum owner",
        ));
    }
    let identity = frame.next_binding;
    frame.next_binding = identity
        .checked_add(1)
        .ok_or_else(|| error("limit", span, "binding identity exhausted"))?;
    if let Some(previous) = &name.shadowed {
        scope.values.remove(previous);
    }
    scope
        .values
        .insert(name.key().clone(), Binding { identity, value });
    Ok(())
}
fn bind(pattern: &Pattern, value: SourceValue, scope: &mut Scope, frame: &mut Frame) -> Result<()> {
    match pattern {
        Pattern::Wildcard(span) => {
            if value.ty.linear() {
                return Err(error(
                    "ownership",
                    *span,
                    "wildcard would discard quantum ownership",
                ));
            }
            Ok(())
        }
        Pattern::Name(name, span) => bind_name(name, value, *span, scope, frame),
        Pattern::Tuple(patterns, span) => {
            if value.ty.pattern_fields(patterns.len()).is_none()
                || patterns.len() != value.fields.len()
            {
                return Err(error(
                    "type",
                    *span,
                    "concrete pattern does not preserve tuple shape",
                ));
            }
            for (p, v) in patterns.iter().zip(value.fields) {
                bind(p, v, scope, frame)?;
            }
            Ok(())
        }
    }
}
fn primitive(
    kind: Primitive,
    ns: &[u32],
    inputs: &[&SourceType],
    span: Span,
    phase_limit: u32,
) -> Result<(Vec<SourceType>, SourceType, Effect)> {
    let signature = kind.signature();
    if ns.len() != signature.natural_arity {
        return Err(error(
            "static",
            span,
            "concrete primitive natural arity mismatch",
        ));
    }
    if matches!(signature.guard, super::primitive::Guard::RegisterIndex) && ns[1] >= ns[0] {
        return Err(error("size", span, "register repartition requires k < n"));
    }
    let (inputs, output) = match signature.types {
        TypeRule::Fixed(inputs, output) => (inputs, output),
        rule @ (TypeRule::QuantumEndomorphism | TypeRule::Split | TypeRule::Join) => {
            // Reject an oversized joined owner before cloning its basis tree.
            if matches!(rule, TypeRule::Join) && inputs.len() == 2 {
                if let (Some(a), Some(b)) = (inputs[0].quantum_basis(), inputs[1].quantum_basis()) {
                    if a.basis_width()
                        .and_then(|a| b.basis_width().and_then(|b| a.checked_add(b)))
                        .is_none_or(|width| width > super::MAX_LIVE_QUBITS as u32)
                    {
                        return Err(error(
                            "limit",
                            span,
                            "selected joined owner exceeds the 16 live-wire capacity",
                        ));
                    }
                }
            }
            let output = dependent_output(rule, inputs, span)?;
            concrete_capacity(&output, span)?;
            return Ok((
                inputs.iter().map(|ty| (**ty).clone()).collect(),
                output,
                signature.effect,
            ));
        }
    };
    // These are concrete preparation capacities, not generic source premises.
    match kind {
        Primitive::Phase | Primitive::ControlledPhase => {
            let [numerator, exponent] = [ns[0], ns[1]];
            let numerator_bits = u32::BITS - numerator.leading_zeros();
            if exponent > phase_limit || numerator_bits > exponent {
                return Err(error(
                    "limit",
                    span,
                    format!("dyadic phase requires k <= {phase_limit} and j < 2^k"),
                ));
            }
        }
        Primitive::TakeBit | Primitive::PutBit => {
            if ns[0] > super::MAX_LIVE_QUBITS as u32 {
                return Err(error(
                    "limit",
                    span,
                    "selected register repartition exceeds the 16 live-wire capacity",
                ));
            }
        }
        Primitive::PrependBit => {
            if ns[0] >= 8 {
                return Err(error("limit", span, "classical pack exceeds eight bits"));
            }
        }
        Primitive::Unit
        | Primitive::Split
        | Primitive::Join
        | Primitive::Finish
        | Primitive::H
        | Primitive::X
        | Primitive::Z
        | Primitive::PhaseEighth
        | Primitive::Cnot
        | Primitive::Init0
        | Primitive::MeasureZ
        | Primitive::Empty
        | Primitive::ConsumeEmpty
        | Primitive::EmptyBits => {}
    }
    fn size(size: Size, ns: &[u32], span: Span) -> Result<u32> {
        match size {
            Size::Constant(n) => Ok(n),
            Size::Argument(index, offset) => ns[index]
                .checked_add_signed(i32::from(offset))
                .ok_or_else(|| error("limit", span, "concrete primitive register size overflow")),
        }
    }
    fn shape(t: TypeShape, ns: &[u32], span: Span) -> Result<SourceType> {
        Ok(SourceType {
            kind: match t {
                TypeShape::Unit => TypeKind::Unit,
                TypeShape::QUnit => TypeKind::Q(Box::new(SourceType::unit())),
                TypeShape::Bit => TypeKind::Q(Box::new(SourceType::bit())),
                TypeShape::CBit => TypeKind::Bit,
                TypeShape::Bits(n) => TypeKind::Q(Box::new(SourceType::bits(size(n, ns, span)?))),
                TypeShape::CBits(n) => TypeKind::Bits(size(n, ns, span)?),
                TypeShape::Tuple(fields) => TypeKind::Tuple(
                    fields
                        .iter()
                        .map(|t| shape(*t, ns, span))
                        .collect::<Result<_>>()?,
                ),
            },
        })
    }
    Ok((
        inputs
            .iter()
            .map(|t| shape(*t, ns, span))
            .collect::<Result<_>>()?,
        shape(output, ns, span)?,
        signature.effect,
    ))
}

#[cfg(test)]
mod natural_budget_tests {
    use super::*;
    #[test]
    fn helper_calls_and_natural_visits_share_existing_aggregate_budgets() {
        let span = Span::new(31, 42);
        let helper = Natural {
            span,
            kind: NatKind::Helper {
                template: Arc::new(crate::frontend::check::StaticHelper {
                    parameters: vec![],
                    result: crate::frontend::check::Linear::constant(1),
                    requirements: vec![],
                }),
                arguments: vec![],
            },
        };
        let mut cells = 0;
        let mut calls = MAX_CALLS;
        let error = natural(&helper, &BTreeMap::new(), &mut cells, &mut calls).unwrap_err();
        assert_eq!(error.code(), "limit");
        assert_eq!(error.span(), span);
        let mut cells = MAX_CELLS;
        let mut calls = 0;
        let error = natural(&helper, &BTreeMap::new(), &mut cells, &mut calls).unwrap_err();
        assert_eq!(error.code(), "limit");
        assert_eq!(error.span(), span);
        assert_eq!(calls, 0, "work must stop before calling the helper");
    }
}

#[cfg(test)]
mod access_role_tests {
    use super::*;
    use crate::frontend::ast::QuantumAccess;

    fn source() -> ElaboratedProgram {
        ParsedProgram::parse(
            crate::edition::Edition::E2026,
            BTreeMap::from([(
                "main".into(),
                "use std::gate::cnot;
             pub unitary fn f(c:Q<Bit>,t:Q<Bit>)->(Q<Bit>,Q<Bit>){
                 cnot(excl t,excl c);(c,t)}"
                    .into(),
            )]),
        )
        .unwrap()
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn public_source_control_roles_reach_replay_as_obligations_not_authority() {
        let kernel =
            crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026).unwrap();
        for (basis, operation, expected) in [
            ("Bit", "h", Some("contract")),
            ("Bit", "z", None),
            ("Unit", "global_phase_eighth", None),
        ] {
            let import = if operation == "z" {
                "use std::gate::z;"
            } else {
                ""
            };
            let text = format!(
                "{import}pub unitary fn f(q:Q<{basis}>)->Q<{basis}>{{{operation}(ctrl q);q}}"
            );
            let prepare = |text: String| {
                ParsedProgram::parse(
                    crate::edition::Edition::E2026,
                    BTreeMap::from([("main".into(), text)]),
                )
                .unwrap()
                .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate()
                .unwrap()
            };
            let source = prepare(text.clone());
            let step = &source.definitions[source.root].steps[0];
            assert_eq!(step.access_roles(), [QuantumAccess::Ctrl]);
            assert_eq!(
                step.inputs[0].identity(),
                source.definitions[source.root].inputs[0].identity()
            );
            assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
            assert_eq!(source.lower().unwrap_err().code(), "unsupported");
            // An explicitly different exclusive source supplies an ordinary
            // accepted artifact, never control evidence. Replay reads the
            // original public ctrl source graph without mutating its roles.
            let exclusive = prepare(text.replace("(ctrl q)", "(excl q)"));
            let proposal = exclusive.lower_raw().unwrap();
            let accepted = kernel.accept(proposal.proposal()).unwrap();
            let result = super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                accepted.raw(),
                &kernel,
            );
            assert_eq!(result.as_ref().err().map(|e| e.code()), expected);
        }
        for (roles, expected) in [("ctrl t,excl c", None), ("excl t,ctrl c", Some("contract"))] {
            let text = format!(
                "use std::gate::cnot;pub unitary fn f(c:Q<Bit>,t:Q<Bit>)->(Q<Bit>,Q<Bit>){{cnot({roles});(c,t)}}"
            );
            let prepare = |text: String| {
                ParsedProgram::parse(
                    crate::edition::Edition::E2026,
                    BTreeMap::from([("main".into(), text)]),
                )
                .unwrap()
                .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate()
                .unwrap()
            };
            let source = prepare(text.clone());
            let step = &source.definitions[source.root].steps[0];
            assert_eq!(
                step.inputs[0].identity(),
                source.definitions[source.root].inputs[1].identity()
            );
            let exclusive = prepare(text.replace("ctrl", "excl"));
            let proposal = exclusive.lower_raw().unwrap();
            let accepted = kernel.accept(proposal.proposal()).unwrap();
            let result = super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                accepted.raw(),
                &kernel,
            );
            assert_eq!(result.as_ref().err().map(|e| e.code()), expected);
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn transformed_source_replay_cannot_erase_control_obligations() {
        let kernel =
            crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026).unwrap();
        for (parameters, body) in [
            ("q:Q<Bit>", "adjoint(oracle)(q)"),
            ("c:Q<Bit>,q:Q<Bit>", "controlled(oracle)(c,q)"),
        ] {
            let output = if parameters.starts_with("c:") {
                "(Q<Bit>,Q<Bit>)"
            } else {
                "Q<Bit>"
            };
            let text = format!(
                "unitary fn oracle(q:Q<Bit>)->Q<Bit>{{h(ctrl q);q}}pub unitary fn f({parameters})->{output}{{{body}}}"
            );
            let prepare = |text: String| {
                ParsedProgram::parse(
                    crate::edition::Edition::E2026,
                    BTreeMap::from([("main".into(), text)]),
                )
                .unwrap()
                .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate()
                .unwrap()
            };
            let source = prepare(text.clone());
            assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
            let exclusive = prepare(text.replace("ctrl q", "excl q"));
            let proposal = exclusive.lower_raw().unwrap();
            let accepted = kernel.accept(proposal.proposal()).unwrap();
            assert_eq!(
                super::super::raw::validate_source_with_kernel(
                    &source,
                    source.root,
                    None,
                    accepted.raw(),
                    &kernel,
                )
                .unwrap_err()
                .code(),
                "unsupported"
            );
        }
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn native_replay_checks_actual_call_sectors_instead_of_effect_annotation() {
        let kernel =
            crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let mut source = source();
        let proposal = source.lower_raw().unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        // Mutate only a private test graph. Selected-source transport still
        // refuses ctrl; this test asserts no source admission.
        let mut definitions = source.definitions.to_vec();
        definitions[source.root].steps[0].accesses[0] = QuantumAccess::Ctrl;
        source.definitions = definitions.into();
        super::super::raw::validate_source_with_kernel(
            &source,
            source.root,
            None,
            accepted.raw(),
            &kernel,
        )
        .unwrap();
        // The same actually Unitary CNOT changes its target's basis sector.
        let mut definitions = source.definitions.to_vec();
        definitions[source.root].steps[0].accesses = vec![QuantumAccess::Excl, QuantumAccess::Ctrl];
        source.definitions = definitions.into();
        assert_eq!(
            super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                accepted.raw(),
                &kernel,
            )
            .unwrap_err()
            .code(),
            "contract"
        );
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn native_control_replay_checks_only_the_consumed_call_and_has_no_fallback() {
        let kernel =
            crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let mut source = ParsedProgram::parse(crate::edition::Edition::E2026, BTreeMap::from([(
            "main".into(),
            "use std::gate::cnot;pub unitary fn f(c:Q<Bit>,t:Q<Bit>)->(Q<Bit>,Q<Bit>){h(excl c);cnot(excl c,excl t);(c,t)}".into(),
        )])).unwrap().instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap().elaborate().unwrap();
        let proposal = source.lower_raw().unwrap();
        let accepted = kernel.accept(proposal.proposal()).unwrap();
        let mut definitions = source.definitions.to_vec();
        definitions[source.root].steps[1].accesses[0] = QuantumAccess::Ctrl;
        source.definitions = definitions.into();
        // H precedes the CNOT call. It is not part of that call's sector
        // obligation, even though it acts on the same original owner.
        super::super::raw::validate_source_with_kernel(
            &source,
            source.root,
            None,
            accepted.raw(),
            &kernel,
        )
        .unwrap();
        // An existing directory cannot be launched as a native checker.
        let unavailable = crate::interchange::native::Kernel::new(
            env!("CARGO_MANIFEST_DIR"),
            crate::edition::Edition::E2026,
        );
        assert!(
            super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                accepted.raw(),
                &unavailable,
            )
            .is_err()
        );
        // A valid artifact with a different complete output order still fails
        // independent replay, even when the call itself preserves its sectors.
        let mut wrong = accepted.raw().clone();
        wrong.quantum_outputs.swap(0, 1);
        let wrong = kernel.accept_raw(wrong).unwrap();
        assert_eq!(
            super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                wrong.raw(),
                &kernel,
            )
            .unwrap_err()
            .code(),
            "preservation"
        );
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn native_replay_refuses_h_on_control_and_preserves_unit_scalar_phase() {
        let kernel =
            crate::interchange::native::Kernel::selected(crate::edition::Edition::E2026).unwrap();
        for (basis, operation, expected) in [
            ("Bit", "h", Some("contract")),
            ("Unit", "global_phase_eighth", None),
        ] {
            let mut source = ParsedProgram::parse(
                crate::edition::Edition::E2026,
                BTreeMap::from([(
                    "main".into(),
                    format!("pub unitary fn f(q:Q<{basis}>)->Q<{basis}>{{{operation}(excl q);q}}"),
                )]),
            )
            .unwrap()
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
            let proposal = source.lower_raw().unwrap();
            let accepted = kernel.accept(proposal.proposal()).unwrap();
            let mut definitions = source.definitions.to_vec();
            definitions[source.root].steps[0].accesses[0] = QuantumAccess::Ctrl;
            source.definitions = definitions.into();
            let result = super::super::raw::validate_source_with_kernel(
                &source,
                source.root,
                None,
                accepted.raw(),
                &kernel,
            );
            assert_eq!(result.as_ref().err().map(|e| e.code()), expected);
        }
    }

    #[test]
    fn roles_follow_original_argument_order_through_projection_and_elaboration() {
        let source = source();
        let definition = &source.definitions[source.root];
        let [step] = definition.steps.as_slice() else {
            panic!("one original CNOT call");
        };
        assert_eq!(step.accesses, [QuantumAccess::Excl, QuantumAccess::Excl]);
        assert_eq!(step.inputs[0].identity(), definition.inputs[1].identity());
        assert_eq!(step.inputs[1].identity(), definition.inputs[0].identity());
        source.lower_raw().unwrap();
        source.lower().unwrap();
    }

    #[test]
    fn lowering_profiles_cannot_erase_unchecked_roles_or_equal_width_type_changes() {
        let mut source = source();
        let mut definitions = source.definitions.to_vec();
        definitions[source.root].steps[0].accesses[0] = QuantumAccess::Ctrl;
        source.definitions = definitions.into();
        assert_eq!(source.lower_raw().unwrap_err().code(), "unsupported");
        assert_eq!(source.lower().unwrap_err().code(), "unsupported");
        let mut definitions = source.definitions.to_vec();
        let step = &mut definitions[source.root].steps[0];
        step.accesses[0] = QuantumAccess::Excl;
        step.output.fields[0].ty = SourceType {
            kind: TypeKind::Q(Box::new(SourceType::bits(1))),
        };
        source.definitions = definitions.into();
        assert_eq!(source.lower_raw().unwrap_err().code(), "preservation");
        assert_eq!(source.lower().unwrap_err().code(), "preservation");
    }
}
