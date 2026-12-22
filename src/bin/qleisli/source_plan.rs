//! Source specialization, proposal preparation, and native-checked execution.
//! A plan/proposal carries no native acceptance authority.

use qleisli::{
    frontend::{
        ast::Span,
        compile::{
            self, BasisBinding, ElaboratedProgram, HierarchyEligibility, HierarchyProposal,
            OperationBinding, ParsedProgram, QpeBindingProposal, RawSourceProposal,
            SelectedRuntimeProgram, SourceType,
        },
        core::PrimitiveId,
        diagnostic::{Diagnostic, DiagnosticBoundary, SourceLocation},
    },
    interchange::{self, hierarchical, native},
    sim::{SimulationLimits, SplitMix64, run_closed},
};
use std::{
    ffi::OsString,
    io::Read,
    path::{Path, PathBuf},
    process::ExitCode,
};

#[path = "source_plan/options.rs"]
mod options;
use super::json::{boundary_json, quoted};
use options::{IrProfile, OpenQasmTarget, Options};

type Result<T> = std::result::Result<T, Failure>;

struct SourceSite {
    module: Option<String>,
    span: Span,
    path: Option<PathBuf>,
    coordinates: Option<(usize, usize)>,
    context: bool,
}
impl SourceSite {
    fn original(module: Option<&str>, span: Span, location: Option<&SourceLocation>) -> Box<Self> {
        Box::new(Self {
            module: module.map(str::to_owned),
            span,
            path: location.map(|location| location.path.clone()),
            coordinates: location.map(|location| (location.line, location.column)),
            context: false,
        })
    }

    fn in_module(module: &str, span: Span) -> Self {
        Self {
            module: Some(module.into()),
            span,
            path: None,
            coordinates: None,
            context: false,
        }
    }

    fn root(source: &ElaboratedProgram) -> Self {
        let root = &source.definitions()[source.root()];
        let module = root
            .path()
            .rsplit_once("::")
            .map_or(root.path(), |(module, _)| module);
        Self::in_module(module, root.span())
    }
}

const SPECIALIZATION_CONTEXT: &str = "selected specialization declared here";

struct Failure {
    code: String,
    message: String,
    text: String,
    site: Option<Box<SourceSite>>,
    first_move: Option<Box<SourceSite>>,
    pointer: Option<String>,
    boundary: Option<DiagnosticBoundary>,
}
impl Failure {
    fn new(code: &str, message: impl Into<String>) -> Self {
        let message = message.into();
        Self {
            code: code.into(),
            text: message.clone(),
            message,
            site: None,
            first_move: None,
            pointer: None,
            boundary: None,
        }
    }
    fn at_root(source: &ElaboratedProgram, message: &str) -> Self {
        let mut failure = Self::new("unsupported", message);
        failure.site = Some(Box::new(SourceSite::root(source)));
        failure
    }
    fn hierarchy(error: interchange::Error, profile: &str, scope: RequestScope) -> Self {
        let mut failure = Self::from(error);
        failure.text = format!(
            "{}; sized {} profile, {} contract",
            failure.text,
            profile,
            scope.name()
        );
        failure.message = failure.text.clone();
        failure
    }
    fn with_coefficient_site(mut self, proposal: &HierarchyProposal, scope: RequestScope) -> Self {
        if self.code != "coefficient_domain" {
            return self;
        }
        let source = proposal.source();
        let mut site = SourceSite::root(source);
        site.context = true;
        if !proposal.is_instrument() && matches!(scope, RequestScope::ProducerConsistency) {
            let root = &source.definitions()[source.root()];
            let mut actions = root
                .steps()
                .iter()
                .filter(|step| step.kind() != "partition");
            // The unchanged producer comparison for this shape contains only
            // this one structural phase. Partitions change owners and axes.
            // Other actions or an independent request can introduce coefficients.
            if let Some(phase) = actions.next().filter(|step| {
                step.primitive_identity() == Some(PrimitiveId::Phase) && actions.next().is_none()
            }) {
                site = SourceSite::in_module(phase.module(), phase.span());
            }
        }
        self.site = Some(Box::new(site));
        self
    }
    fn locate(&mut self, program: &ParsedProgram) {
        let Some(site) = self.site.as_mut() else {
            return;
        };
        if site.coordinates.is_some() || site.span == Span::default() {
            return;
        }
        if let Some(location) = site
            .module
            .as_deref()
            .and_then(|module| program.source_location(module, site.span))
        {
            site.path = Some(location.path);
            site.coordinates = Some((location.line, location.column));
        }
    }

    fn print_text(&self) {
        let Some(SourceSite {
            path: Some(path),
            coordinates: Some((line, column)),
            context,
            ..
        }) = self.site.as_deref()
        else {
            return super::print_diagnostic(&self.text);
        };
        if *context {
            super::print_diagnostic(&self.text);
            super::print_diagnostic(format_args!(
                "{}:{line}:{column}: note: {SPECIALIZATION_CONTEXT}",
                path.display()
            ));
        } else {
            super::print_diagnostic(format_args!(
                "{}:{line}:{column}: {}: {}",
                path.display(),
                self.code,
                self.message
            ));
        }
        if let Some(SourceSite {
            path: Some(path),
            coordinates: Some((line, column)),
            ..
        }) = self.first_move.as_deref()
        {
            super::print_diagnostic(format_args!(
                "{}:{line}:{column}: note: {}",
                path.display(),
                super::source_commands::related_message(&self.code)
            ));
        }
    }

    fn diagnostic(&self, options: Option<&Options>) -> String {
        let location_json = |site: &SourceSite| {
            let path = site.path.as_deref().and_then(Path::to_str).or_else(|| {
                options
                    .and_then(|o| {
                        site.module
                            .as_ref()
                            .and_then(|module| o.modules.get(module))
                    })
                    .and_then(|p| p.to_str())
            });
            let primary = format!(
                "{{\"module\":{},\"path\":{},\"start\":{},\"end\":{}}}",
                site.module
                    .as_deref()
                    .map(quoted)
                    .unwrap_or_else(|| "null".into()),
                path.map(quoted).unwrap_or_else(|| "null".into()),
                site.span.start,
                site.span.end
            );
            match site.coordinates {
                Some((line, column)) => {
                    fields(primary, &format!("\"line\":{line},\"column\":{column}"))
                }
                None => primary,
            }
        };
        let location = self.site.as_deref().map(location_json);
        let mut related = self
            .pointer
            .as_ref()
            .map(|pointer| {
                format!(
                    "{{\"message\":{},\"location\":null}}",
                    quoted(&format!("json_pointer: {pointer}"))
                )
            })
            .into_iter()
            .collect::<Vec<_>>();
        let mut primary = "null";
        if let Some(site) = self.first_move.as_deref() {
            related.push(format!(
                "{{\"message\":{},\"location\":{}}}",
                quoted(super::source_commands::related_message(&self.code)),
                location_json(site)
            ));
        }
        if let Some(location) = location.as_deref() {
            if self.site.as_ref().is_some_and(|site| site.context) {
                related.push(format!(
                    "{{\"message\":{},\"location\":{location}}}",
                    quoted(SPECIALIZATION_CONTEXT)
                ));
            } else {
                primary = location;
            }
        }
        format!(
            "{{\"code\":{},\"severity\":\"error\",\"message\":{},\"primary\":{},\"related\":[{}]{}}}",
            quoted(&self.code),
            quoted(&self.message),
            primary,
            related.join(","),
            boundary_json(self.boundary),
        )
    }
}
impl From<compile::Error> for Failure {
    fn from(error: compile::Error) -> Self {
        Self {
            code: error.code().into(),
            message: error.message().into(),
            text: error.to_string(),
            site: (error.module().is_some() || error.location().is_some())
                .then(|| SourceSite::original(error.module(), error.span(), error.location())),
            first_move: error
                .move_span()
                .map(|span| SourceSite::original(error.module(), span, error.move_location())),
            pointer: None,
            boundary: error.boundary(),
        }
    }
}
impl From<interchange::Error> for Failure {
    fn from(error: interchange::Error) -> Self {
        let text = error.to_string();
        Self {
            code: error.code.into(),
            message: error.message,
            text,
            site: None,
            first_move: None,
            pointer: (!error.json_pointer.is_empty()).then_some(error.json_pointer),
            boundary: None,
        }
    }
}
impl From<Diagnostic> for Failure {
    fn from(error: Diagnostic) -> Self {
        let mut failure = Self::new(error.code, error.message);
        failure.boundary = error.boundary;
        failure.site = error.primary.map(|location| {
            Box::new(SourceSite {
                module: None,
                span: location.span,
                path: Some(location.path),
                coordinates: Some((location.line, location.column)),
                context: false,
            })
        });
        failure
    }
}
impl<E: std::fmt::Display> From<hierarchical::execution::SamplingError<E>> for Failure {
    fn from(error: hierarchical::execution::SamplingError<E>) -> Self {
        use hierarchical::execution::SamplingError;
        match error {
            SamplingError::Execution(error) => Self::from(error),
            SamplingError::RandomSource(error) => {
                Self::new("random_source", format!("random source failed: {error}"))
            }
            SamplingError::Numerical(reason) => {
                Self::new("numerical", format!("numerical sampling failure: {reason}"))
            }
        }
    }
}

#[derive(Clone, Copy)]
enum RequestScope {
    ProducerConsistency,
    CallerComposition,
    NamedQpe,
}
impl RequestScope {
    fn name(self) -> &'static str {
        match self {
            Self::ProducerConsistency => "producer-consistency",
            Self::CallerComposition => "caller-composition",
            Self::NamedQpe => "named-qpe",
        }
    }
    fn contract(self) -> &'static str {
        match self {
            Self::ProducerConsistency => "composition",
            Self::CallerComposition => "requested-composition",
            Self::NamedQpe => "qpe",
        }
    }
    fn report(self, source_control: bool) -> String {
        let (origin, authority) = match self {
            Self::ProducerConsistency => ("producer", "checked-produced-ir"),
            Self::CallerComposition => ("caller", "checked-ir-against-caller-request"),
            Self::NamedQpe => ("caller-provider", "checked-ir-against-named-qpe"),
        };
        let control = if source_control {
            ",\"source_control_checked\":true"
        } else {
            ""
        };
        format!(
            "\"verification\":{{\"scope\":\"{}\",\"request_origin\":\"{origin}\",\"source_meaning_verified\":false{control}}},\"execution_authority\":\"{authority}\"",
            self.name()
        )
    }
}

enum PreparedRequest {
    Composition { bytes: Vec<u8>, scope: RequestScope },
    NamedQpe(QpeBindingProposal),
}
impl PreparedRequest {
    fn scope(&self) -> RequestScope {
        match self {
            Self::Composition { scope, .. } => *scope,
            Self::NamedQpe(_) => RequestScope::NamedQpe,
        }
    }
}
enum PreparedIr {
    Raw(Box<RawSourceProposal>),
    Runtime(Box<SelectedRuntimeProgram>),
    Hierarchy {
        proposal: Box<HierarchyProposal>,
        request: PreparedRequest,
        input: Option<Vec<[f64; 2]>>,
    },
}
impl PreparedIr {
    fn name(&self) -> &'static str {
        match self {
            Self::Raw(_) => "raw",
            Self::Runtime(_) => "raw",
            Self::Hierarchy { .. } => "hierarchy",
        }
    }
    fn payload(&self) -> Result<&[u8]> {
        match self {
            Self::Raw(p) => Ok(p.payload()),
            Self::Hierarchy { proposal, .. } => Ok(proposal.payload()),
            Self::Runtime(_) => Err(Failure::new(
                "unsupported",
                "portable typed nominal proposals require their complete typed request transport",
            )),
        }
    }
}

fn read_bounded(path: &Path, limit: usize, limit_message: &str) -> Result<Vec<u8>> {
    let mut bytes = vec![];
    super::artifacts::open_regular(path)
        .map_err(|e| Failure::new("io", e.to_string()))?
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| Failure::new("io", e.to_string()))?;
    if bytes.len() > limit {
        return Err(Failure::new("limit", limit_message));
    }
    Ok(bytes)
}

fn read(path: &Path) -> Result<Vec<u8>> {
    read_bounded(path, 16 << 20, "request exceeds 16 MiB")
}
fn quantum(ty: &SourceType) -> bool {
    ty.is_quantum() || ty.fields().iter().any(quantum)
}
fn width(ty: &SourceType) -> usize {
    if ty.is_quantum() {
        ty.width().unwrap_or(0) as usize
    } else {
        ty.fields().iter().map(width).sum()
    }
}
fn prepare(options: &Options, program: &ParsedProgram) -> Result<PreparedIr> {
    fn bindings(
        program: &ParsedProgram,
        values: &std::collections::BTreeMap<String, String>,
    ) -> Result<std::collections::BTreeMap<String, BasisBinding>> {
        values
            .iter()
            .map(|(name, source)| {
                program
                    .basis_binding(source)
                    .map(|basis| (name.clone(), basis))
                    .map_err(|e| {
                        Failure::new(e.code(), format!("Basis binding {name}: {}", e.message()))
                    })
            })
            .collect()
    }
    let operations = options
        .ops
        .iter()
        .map(|(name, definition)| {
            Ok((
                name.clone(),
                OperationBinding::with_types(
                    definition.clone(),
                    bindings(
                        program,
                        &options.op_types.get(name).cloned().unwrap_or_default(),
                    )?,
                    options.op_ns.get(name).cloned().unwrap_or_default(),
                ),
            ))
        })
        .collect::<Result<_>>()?;
    fn nominal(ty: &SourceType) -> bool {
        ty.kind() == "nominal" || ty.fields().iter().any(nominal)
    }
    let types = bindings(program, &options.types)?;
    let typed = (program.requires_typed_runtime_transport(&options.entry)?
        || types.values().any(|basis| nominal(basis.ty())))
        && options.ir_profile != IrProfile::Hierarchy
        && options.request.is_none()
        && options.provider.is_none();
    let instantiation = if typed {
        qleisli::frontend::work::profile("typed-raw");
        program.instantiate_runtime_with_types(
            &options.entry,
            types,
            options.ns.clone(),
            operations,
        )?
    } else {
        program.instantiate_with_types(&options.entry, types, options.ns.clone(), operations)?
    };
    if typed {
        if options.command == "emit-proposal" {
            return Err(Failure::new(
                "unsupported",
                "portable typed nominal proposals require their complete typed request transport",
            ));
        }
        if options.basis.is_some() {
            return Err(Failure::new(
                "unsupported",
                "--basis is quantum hierarchy input, not ordinary data",
            ));
        }
        let kernel = finite_kernel(options, kernel_path(options)?, program.edition());
        let compiled = instantiation.compile_runtime_with_kernel(&kernel)?;
        if matches!(options.command.as_str(), "run" | "sample")
            && compiled.runtime_parameters() != 0
        {
            return Err(Failure::new(
                "unsupported",
                "Raw run/sample require zero runtime parameters; even a Unit parameter requires an explicit checked invocation",
            ));
        }
        return Ok(PreparedIr::Runtime(Box::new(compiled)));
    }
    let source = if options.command != "emit-proposal"
        && options.provider.is_none()
        && (options.ir_profile == IrProfile::Hierarchy || options.request.is_some())
    {
        instantiation.elaborate_with_sparse_phases()?
    } else {
        instantiation.elaborate()?
    };
    let mut source_budget =
        qleisli::contract::exact::Budget::new(qleisli::contract::DEFAULT_EXACT_WORK)
            .for_entry_checks(true);
    let source = if source.has_function_contracts() {
        source.check_function_contracts(
            &finite_kernel(options, kernel_path(options)?, source.edition()),
            &mut source_budget,
        )?
    } else {
        source
    };
    let hierarchy = if options.request.is_some() || options.provider.is_some() {
        // Parsing rejects explicit Raw conflicts. Caller intent is never weakened
        // into a request-free native validity check.
        true
    } else {
        match options.ir_profile {
            IrProfile::Hierarchy => true,
            IrProfile::Raw => false,
            IrProfile::Auto => match source.hierarchy_eligibility()? {
                HierarchyEligibility::Eligible => true,
                HierarchyEligibility::Ineligible(_) => false,
            },
        }
    };
    qleisli::frontend::work::profile(if hierarchy { "hierarchy" } else { "raw" });
    let executing = matches!(options.command.as_str(), "run" | "sample");
    if !hierarchy {
        if options.basis.is_some() {
            return Err(Failure::at_root(
                &source,
                "--basis is unsupported for Raw execution; it is quantum hierarchy input, not ordinary data",
            ));
        }
        let root = &source.definitions()[source.root()];
        if executing && !root.inputs().is_empty() {
            return Err(Failure::at_root(
                &source,
                "Raw run/sample require zero runtime parameters; even a Unit parameter requires an explicit checked invocation",
            ));
        }
        if executing && quantum(root.output().ty()) {
            return Err(Failure::at_root(
                &source,
                "Raw run/sample require no quantum result",
            ));
        }
        // Full Raw capability checking is mandatory. A failure is final.
        let proposal = if source.has_operation_meanings() {
            let kernel = finite_kernel(options, kernel_path(options)?, source.edition());
            source
                .check_operation_meanings(&kernel, &mut source_budget)?
                .lower_raw(&kernel, &mut source_budget)?
        } else if options.command == "emit-proposal" {
            // Untrusted emission cannot request or imply native sector evidence.
            source.lower_raw()?
        } else {
            source.lower_raw_with_kernel(
                &finite_kernel(options, kernel_path(options)?, source.edition()),
                &mut source_budget,
            )?
        };
        return Ok(PreparedIr::Raw(Box::new(proposal)));
    }
    let input = if executing {
        let bits = source.definitions()[source.root()]
            .inputs()
            .iter()
            .map(|v| width(v.ty()))
            .sum::<usize>();
        let basis = options.basis.unwrap_or(0);
        if bits > 16 || basis >= 1usize << bits {
            return Err(Failure::at_root(
                &source,
                "input basis is outside the entry's quantum type",
            ));
        }
        let mut input = vec![[0.0, 0.0]; 1usize << bits];
        input[basis] = [1.0, 0.0];
        Some(input)
    } else {
        None
    };
    // Selection is already fixed. Neither lowering nor checking can reroute it.
    let root = &source.definitions()[source.root()];
    if options.openqasm_target.is_some()
        && (root.effect() != "unitary" || source.has_control_obligations())
    {
        return Err(Failure::at_root(
            &source,
            "exact OpenQASM gate realization requires a pure composition entry without source control requests",
        ));
    }
    let observing = root.effect() == "observe";
    if !observing && (options.provider.is_some() || options.command == "sample") {
        return Err(Failure::new(
            "unsupported",
            "named QPE and sampling require an observing entry",
        ));
    }
    let check_controls = source.has_control_obligations() && options.command != "emit-proposal";
    let proposal = if source.has_operation_meanings() {
        source
            .check_operation_meanings(
                &finite_kernel(options, kernel_path(options)?, source.edition()),
                &mut source_budget,
            )?
            .lower_composition_hierarchy()?
    } else {
        source.lower_composition_hierarchy(check_controls)?
    };
    let request = if let Some(path) = &options.provider {
        PreparedRequest::NamedQpe(proposal.qpe_binding(&read(path)?)?)
    } else {
        let (bytes, scope) = match &options.request {
            Some(path) => (read(path)?, RequestScope::CallerComposition),
            None => (
                proposal.comparison_request().to_vec(),
                RequestScope::ProducerConsistency,
            ),
        };
        PreparedRequest::Composition { bytes, scope }
    };
    Ok(PreparedIr::Hierarchy {
        proposal: Box::new(proposal),
        request,
        input,
    })
}

fn kernel_path(options: &Options) -> Result<PathBuf> {
    Ok(native::Kernel::select_executable(
        options.kernel.as_deref(),
    )?)
}
fn finite_kernel(
    options: &Options,
    path: PathBuf,
    edition: qleisli::edition::Edition,
) -> native::Kernel {
    native::Kernel::new(path, edition).with_coefficient_paradigm(options.coefficient_paradigm())
}

fn raw_execute(options: &Options, proposal: &RawSourceProposal, kernel: PathBuf) -> Result<String> {
    let kernel = finite_kernel(options, kernel, proposal.source().edition());
    let checked = kernel.accept(proposal.proposal())?;
    proposal.validate_source_steps(&checked)?;
    let mut result = match options.command.as_str() {
        "check" => fields(
            "{\"status\":\"checked\"}".into(),
            &super::check_report::ArtifactReport::new(&checked).json_fields()?,
        ),
        "sample" => {
            let seed = options.seed.expect("parsed sample seed");
            let (shots, steps) = super::samples::collect(
                &checked,
                options.shots.expect("parsed sample shots") as u64,
                seed,
            )?;
            super::json::samples_json(&shots, seed, steps, ",")
        }
        _ => super::json::distribution_json(
            run_closed(&checked, SimulationLimits::default())
                .map_err(super::json::simulation_failure)?,
        )?,
    };
    if options.command != "check" {
        if let Some(paradigm) = checked.coefficient_paradigm() {
            result = fields(
                result,
                &format!("\"coefficient_paradigm\":{}", quoted(paradigm.as_str())),
            );
        }
    }
    Ok(fields(
        result,
        "\"verification\":{\"scope\":\"native-validity\",\"request_origin\":\"none\",\"source_steps_checked\":true,\"source_meaning_verified\":false},\"execution_authority\":\"checked-produced-ir\"",
    ))
}

fn runtime_execute(options: &Options, source: &SelectedRuntimeProgram) -> Result<String> {
    let checked = source.program();
    let result = match options.command.as_str() {
        "check" => "{\"status\":\"checked\"}".into(),
        "sample" => {
            let seed = options.seed.expect("parsed sample seed");
            let (shots, steps) = super::samples::collect(
                checked,
                options.shots.expect("parsed sample shots") as u64,
                seed,
            )?;
            super::json::samples_json(&shots, seed, steps, ",")
        }
        _ => super::json::distribution_json(
            run_closed(checked, SimulationLimits::default())
                .map_err(super::json::simulation_failure)?,
        )?,
    };
    let result = fields(
        result,
        &super::check_report::ArtifactReport::new(checked).json_fields()?,
    );
    let source_body = checked.source_body_scope();
    let scope = source_body.unwrap_or(if checked.runtime_result().is_some() {
        "finite-runtime-root-v2"
    } else {
        "finite-ordinary-root-v2"
    });
    let source_steps = source_body.is_some();
    Ok(fields(
        result,
        &format!(
            "\"verification\":{{\"scope\":\"{scope}\",\"request_origin\":\"producer\",\"source_steps_checked\":{source_steps},\"source_meaning_verified\":false}},\"execution_authority\":\"checked-produced-ir\""
        ),
    ))
}

fn hierarchy_execute(
    options: &Options,
    proposal: &HierarchyProposal,
    request: &PreparedRequest,
    input: Option<&[[f64; 2]]>,
    kernel: PathBuf,
) -> Result<String> {
    use hierarchical::execution::{ExecutionLimits, SamplingLimits};
    let scope = request.scope();
    let contract = scope.contract();
    let verification = scope.report(proposal.source().has_control_obligations());
    let source = proposal.source().instantiation();
    let isometry = source.program().public_function_effect(source.entry())
        == Some(qleisli::ir::Effect::Isometry);
    let kernel = hierarchical::Kernel::new(kernel, proposal.source().edition());
    let limits = ExecutionLimits {
        max_amplitudes: 1 << 20,
        max_steps: 10_000_000,
    };
    let profile = if isometry {
        "isometry"
    } else if proposal.is_instrument() {
        "instrument"
    } else {
        "unitary"
    };
    let checking_error =
        |error| Failure::hierarchy(error, profile, scope).with_coefficient_site(proposal, scope);
    let coefficient_field = |checked: &hierarchical::NativeChecked| {
        checked
            .coefficient_paradigm()
            .map_or_else(String::new, |p| {
                format!(",\"coefficient_paradigm\":{}", quoted(p.as_str()))
            })
    };
    if proposal.is_instrument() {
        let checked = match (request, options.paradigm) {
            (PreparedRequest::NamedQpe(_), Some(_)) => {
                return Err(Failure::new(
                    "unsupported",
                    "explicit coefficient selection is unavailable for a named QPE request",
                ));
            }
            (PreparedRequest::NamedQpe(binding), None) => kernel.check_qpe_instrument_native(
                proposal.payload(),
                binding.request(),
                binding.candidate(),
            ),
            (PreparedRequest::Composition { bytes, .. }, _) => kernel
                .check_instrument_native_in_paradigm(
                    proposal.payload(),
                    bytes,
                    options.coefficient_paradigm(),
                ),
        }
        .map_err(checking_error)?;
        proposal.validate_initialization_moves_native(&checked)?;
        let coefficient = coefficient_field(&checked);
        if options.command == "check" {
            let profile = if isometry {
                "sized-isometry"
            } else {
                "sized-instrument"
            };
            return Ok(format!(
                "{{\"status\":\"checked\",\"profile\":\"{profile}\",\"contract\":\"{contract}\",{verification},{}{coefficient}}}",
                super::check_report::ArtifactReport::from_checker(
                    checked.checker(),
                    checked.request().is_some(),
                )
                .json_fields()?,
            ));
        }
        let input = input.expect("prepared execution input");
        if options.command == "sample" {
            let output = checked.sample_normalized_shots(
                input,
                1,
                options.shots.expect("parsed sample shots"),
                &mut SplitMix64::new(options.seed.expect("parsed sample seed")),
                SamplingLimits {
                    max_shots: 1024,
                    execution: limits,
                },
            )?;
            return Ok(format!(
                "{{\"measured_bits\":{},\"outcomes\":{:?},{verification}{coefficient}}}",
                output.measured_bits,
                output.shots.iter().map(|s| s.outcome).collect::<Vec<_>>()
            ));
        }
        let output = checked.execute_instrument(input, 1, limits)?;
        if isometry {
            if output.measured_bits != 0 || output.branches.len() != 1 {
                return Err(Failure::new(
                    "execution",
                    "empty-readout execution has an incompatible result shape",
                ));
            }
            // Preserve the actual unnormalized coefficient vector, including
            // its scalar phase. Shape checking is not an isometry proof.
            return Ok(format!(
                "{{\"quantum_bits\":{},\"amplitudes\":{:?},{verification}{coefficient}}}",
                output.residual_quantum_bits, output.branches[0]
            ));
        }
        Ok(format!(
            "{{\"measured_bits\":{},\"residual_bits\":{},\"branches\":{:?},{verification}{coefficient}}}",
            output.measured_bits, output.residual_quantum_bits, output.branches
        ))
    } else {
        let PreparedRequest::Composition { bytes, .. } = request else {
            unreachable!("named QPE requires an observing entry during preparation")
        };
        let paradigm = options.coefficient_paradigm();
        let checked = if proposal.source().has_control_obligations() {
            proposal
                .check_pure_in_paradigm_with_native(&kernel, bytes, paradigm)
                .map_err(|error| Failure::from(error).with_coefficient_site(proposal, scope))?
        } else {
            let checked = kernel
                .check_against_native_in_paradigm(proposal.payload(), bytes, paradigm)
                .map_err(checking_error)?;
            proposal.validate_pure_source_steps(&checked)?;
            checked
        };
        let coefficient = coefficient_field(&checked);
        if options.command == "check" {
            let object = format!(
                "{{\"status\":\"checked\",\"profile\":\"sized-unitary\",\"contract\":\"{contract}\",{verification},{}{coefficient}}}",
                super::check_report::ArtifactReport::from_checker(
                    checked.checker(),
                    checked.request().is_some(),
                )
                .json_fields()?,
            );
            return match &options.openqasm_target {
                Some(target) => Ok(fields(
                    object,
                    &openqasm_realization(&kernel, &checked, target)?,
                )),
                None => Ok(object),
            };
        }
        let output = checked.execute_pure(input.expect("prepared execution input"), 1, limits)?;
        Ok(format!(
            "{{\"quantum_bits\":{},\"amplitudes\":{:?},{verification}{coefficient}}}",
            output.quantum_bits, output.amplitudes
        ))
    }
}

fn openqasm_realization(
    kernel: &hierarchical::Kernel,
    source: &hierarchical::NativeChecked,
    target: &OpenQasmTarget,
) -> Result<String> {
    let bytes = read_bounded(
        &target.path,
        interchange::engineering_openqasm_gate::MAX_TARGET_BYTES,
        "OpenQASM gate target exceeds 1024 bytes",
    )?;
    let checked = kernel.check_openqasm_gate_realization_native(source, &bytes, target.limits)?;
    let counts = checked.counts();
    let limits = checked.limits();
    Ok(format!(
        concat!(
            "\"realization\":{{\"kind\":\"exact-openqasm-gate\",\"target_profile\":{},",
            "\"target_path\":{},\"target_sha256\":\"sha256:{}\",\"checker_path\":{},",
            "\"resource_counts\":{{\"wires\":{},\"gates\":{},\"t_gates\":{}}},",
            "\"resource_limits\":{{\"gates\":{},\"t_gates\":{}}},\"exact_work\":{}}}"
        ),
        quoted(checked.target_profile()),
        quoted(&target.path.to_string_lossy()),
        super::digest::sha256(checked.target()),
        quoted(&checked.checker().to_string_lossy()),
        checked.wires(),
        counts.gates,
        counts.t_gates,
        limits.gates,
        limits.t_gates,
        checked.exact_work(),
    ))
}

/// Extend a JSON object emitted by one of our own result constructors.
fn fields(mut object: String, extra: &str) -> String {
    debug_assert!(object.ends_with('}'));
    object.pop();
    object.push(',');
    object.push_str(extra);
    object.push('}');
    object
}
fn execute(options: &Options) -> Result<String> {
    qleisli::frontend::work::begin(
        &format!("selected {}", options.command),
        &options.entry,
        match options.ir_profile {
            IrProfile::Auto => "auto",
            IrProfile::Raw => "raw",
            IrProfile::Hierarchy => "hierarchy",
        },
        "entry",
    );
    let program = ParsedProgram::load(options.modules.clone())?.for_entry_checks();
    execute_loaded(options, &program).map_err(|mut error| {
        error.locate(&program);
        error
    })
}

fn execute_loaded(options: &Options, program: &ParsedProgram) -> Result<String> {
    let prepared = prepare(options, program)?;
    let emitted = options.command == "emit-proposal";
    let result = if emitted {
        super::artifacts::write_new(
            options.output.as_ref().expect("parsed output"),
            prepared.payload()?,
        )
        .map_err(|error| match error {
            super::artifacts::Failure::Source(error) => Failure::from(error.diagnostic),
            super::artifacts::Failure::Artifact(error) => Failure::from(error),
        })?;
        "{\"status\":\"untrusted-proposal\"}".into()
    } else {
        let kernel = kernel_path(options)?;
        match &prepared {
            PreparedIr::Raw(proposal) => raw_execute(options, proposal, kernel)?,
            PreparedIr::Runtime(source) => runtime_execute(options, source)?,
            PreparedIr::Hierarchy {
                proposal,
                request,
                input,
            } => hierarchy_execute(options, proposal, request, input.as_deref(), kernel)?,
        }
    };
    Ok(fields(
        result,
        &format!(
            "\"entry\":{},\"ir_profile\":{},\"source_check_scope\":\"all-supplied-module-declarations\",\"native_check_scope\":{}",
            quoted(&options.entry),
            quoted(prepared.name()),
            quoted(if emitted {
                "none"
            } else {
                "selected-specialization"
            })
        ),
    ))
}

pub(super) fn selected(args: &[OsString]) -> bool {
    options::selected(args)
}

pub(super) fn run(args: &[OsString]) -> ExitCode {
    let options = options::parse(args);
    let command = args
        .iter()
        .find(|arg| !arg.as_encoded_bytes().starts_with(b"-"))
        .and_then(|arg| arg.to_str())
        .unwrap_or("");
    let json = args.iter().any(|arg| arg == "--format=json");
    let (result, work) = qleisli::frontend::work::capture(
        args.iter().any(|arg| arg == "--work"),
        || match &options {
            Ok(options) => execute(options),
            Err(reason) => Err(Failure::new("usage", reason)),
        },
    );
    if let Some(work) = work.as_ref().filter(|_| !json) {
        work.print(result.is_ok());
    }
    match result {
        Ok(result) => {
            let mut document = if json {
                super::json::envelope(command, None, &result)
            } else {
                format!("{result}\n")
            };
            if let Some(work) = work.as_ref().filter(|_| json) {
                work.append_json(&mut document, true);
            }
            super::write_stdout(document.as_bytes(), "selected source result")
        }
        Err(error) => {
            let status = ExitCode::from(if error.code == "usage" { 2 } else { 1 });
            if json {
                let mut document = super::json::envelope(
                    command,
                    Some(&error.diagnostic(options.as_ref().ok())),
                    "null",
                );
                if let Some(work) = &work {
                    work.append_json(&mut document, false);
                }
                if super::write_stdout(document.as_bytes(), "selected source diagnostic")
                    != ExitCode::SUCCESS
                {
                    return ExitCode::FAILURE;
                }
            } else if error.code == "usage" {
                eprintln!("error: {}\n{}", error.text, options::USAGE);
            } else {
                error.print_text();
            }
            status
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_precedes_located_specialization_context_without_a_primary_site() {
        let mut failure = Failure::new("coefficient_domain", "outside domain");
        failure.pointer = Some("/request/0".into());
        let mut site = SourceSite::in_module("main", Span::new(0, 91));
        site.context = true;
        site.path = Some("main.qli".into());
        site.coordinates = Some((1, 1));
        failure.site = Some(Box::new(site));
        assert_eq!(
            failure.diagnostic(None),
            concat!(
                r#"{"code":"coefficient_domain","severity":"error","message":"outside domain","#,
                r#""primary":null,"related":[{"message":"json_pointer: /request/0","location":null},"#,
                r#"{"message":"selected specialization declared here","location":{"module":"main","#,
                r#""path":"main.qli","start":0,"end":91,"line":1,"column":1}}]}"#,
            )
        );
    }
}
