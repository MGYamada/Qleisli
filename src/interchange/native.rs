//! One native acceptance boundary for immutable QIRF proposals.
//! Lean compares Rust's retained decoded data before authorizing execution.
//! Rust issues no ownership, equation or isometry decision; walker coverage and
//! numerical runtime correspondence remain explicit assumptions.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

mod binding;
mod carrier;
mod coefficient;
mod openqasm_placement;
mod ordinary_root;
mod qmatch;
mod reporting;
mod runtime;
mod runtime_root;
pub(super) mod source_evidence;

#[cfg(test)]
mod recheck_tests;

pub use carrier::CarrierChecked;
#[cfg(qleisli_wide_rinf_gmp)]
pub(crate) use coefficient::VerifiedPhase;
pub use coefficient::{CheckedCoefficient, CoefficientParadigm};
pub use qmatch::QmatchChecked;
pub(crate) use reporting::DecisionLog;
pub use reporting::NativeDecisionSummary;
pub(crate) use runtime::exact_limit;

use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::native_context::{CheckedContext, FiniteChoice, Mode, VerificationMode};
use super::native_packet::{Caller, Scope};
use super::{Encoder, Error, Imported, Result, RootInterface, Version};
use crate::edition::Edition;
use crate::ir::RawProgram;
use contracts::LeafRequest;

/// The outcome of a failed native admission, before rendering a diagnostic.
#[derive(Debug)]
pub enum AdmissionFailure {
    /// A well-formed refusal bound to the request that the checker received.
    NativeRejection {
        code: &'static str,
        diagnostic: Error,
    },
    /// The request did not produce a usable native admission decision.
    Infrastructure(Error),
}

impl AdmissionFailure {
    fn into_diagnostic(self) -> Error {
        match self {
            Self::NativeRejection { diagnostic, .. } | Self::Infrastructure(diagnostic) => {
                diagnostic
            }
        }
    }
}

impl From<Error> for AdmissionFailure {
    fn from(error: Error) -> Self {
        Self::Infrastructure(error)
    }
}

type AdmissionResult<T> = std::result::Result<T, AdmissionFailure>;

/// Fresh native acceptance of immutable QIRF/request bytes. This report carries
/// no decoded execution view and cannot be deserialized from a success receipt.
/// Native compilation and transport remain explicit deployment assumptions.
#[derive(Clone, Debug)]
pub struct NativeChecked {
    subject: Arc<Subject>,
    exact_work: usize,
    context: CheckedContext,
}

/// Immutable invocation inputs, without an acceptance decision. Construction
/// stays in this module; staged dependency caches retain this same allocation.
#[derive(Debug)]
pub(crate) struct Subject {
    edition: Edition,
    artifact: Arc<[u8]>,
    request: Option<Arc<[u8]>>,
    checker: PathBuf,
    decisions: Option<DecisionLog>,
    finite_selection: Option<FiniteChoice>,
    exact_work_limit: usize,
}

impl Subject {
    pub(crate) fn edition(&self) -> Edition {
        self.edition
    }
    pub(crate) fn artifact(&self) -> &[u8] {
        &self.artifact
    }
    pub(crate) fn checker(&self) -> &Path {
        &self.checker
    }
}

impl NativeChecked {
    pub(crate) fn kernel(&self) -> Kernel {
        Kernel {
            edition: self.edition(),
            executable: self.checker().to_owned(),
            decisions: self.subject.decisions.clone(),
            finite_selection: self.context.finite_paradigm().map(FiniteChoice::Admit),
        }
    }
    pub fn edition(&self) -> Edition {
        self.context.edition()
    }
    pub fn mode(&self) -> &'static str {
        self.context.mode()
    }
    pub fn artifact(&self) -> &[u8] {
        self.subject.artifact()
    }
    pub fn request(&self) -> Option<&[u8]> {
        self.subject.request.as_deref()
    }
    pub fn exact_work(&self) -> usize {
        self.exact_work
    }
    /// Canonical path used for this invocation, not a binary attestation.
    pub fn checker(&self) -> &Path {
        self.subject.checker()
    }
}

/// Private pre-decision materialization. Neither this container nor any of its
/// cached dependency objects may escape before a fresh decision for `subject`.
/// Binding moves these exact allocations into the public accepted handle.
struct Prepared {
    subject: Arc<Subject>,
    decoded: Arc<super::DecodedGraph>,
    derived_effect: crate::ir::Effect,
    output_ports: Vec<crate::ir::QuantumPort>,
}

impl Prepared {
    fn new(subject: Arc<Subject>) -> Result<Self> {
        Self::with_carrier(subject, None)
    }

    fn with_carrier(
        subject: Arc<Subject>,
        carrier: Option<&super::carrier::Request>,
    ) -> Result<Self> {
        let mut budget = crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK);
        let decoded = Arc::new(match carrier {
            None => super::decode_subject(&subject, &mut budget)?,
            Some(request) => {
                super::decode_subject_with_carrier(&subject, &mut budget, Some(request))?
            }
        });
        let (derived_effect, output_ports) = view::metadata(&decoded.programs[decoded.root])?;
        Ok(Self {
            subject,
            decoded,
            derived_effect,
            output_ports,
        })
    }

    fn bind(self, native: NativeChecked) -> Result<Checked> {
        self.bind_with_caller(native, None)
    }

    fn bind_with_caller(
        self,
        native: NativeChecked,
        caller: Option<Arc<Caller>>,
    ) -> Result<Checked> {
        if !Arc::ptr_eq(&self.subject, &native.subject) {
            return Err(Error::new(
                "kernel",
                "native decision belongs to a different subject",
            ));
        }
        if native.context.scope() == Scope::Inspection {
            return Err(Error::new(
                "kernel",
                "inspection does not authorize an execution view",
            ));
        }
        if (native.context.scope() == Scope::Caller) != caller.is_some() {
            return Err(Error::new(
                "kernel",
                "native decision and retained caller scope differ",
            ));
        }
        let root_interface = self.decoded.interface.clone();
        let imported = Imported {
            program: AcceptedProgram {
                native: Arc::new(native.clone()),
                decoded: self.decoded,
                caller,
                interface: root_interface.clone(),
                derived_effect: self.derived_effect,
                output_ports: self.output_ports,
                source_instruments: Arc::from([]),
                source_instrument_calls: Arc::from([]),
                source_pure_equations: Arc::from([]),
                source_computed_normalizations: Arc::from([]),
                origin: Arc::default(),
                source_context: None,
                retained_request: RetainedRequest::None,
            },
            root_interface,
            request_checked: native.request().is_some(),
            exact_work: native.exact_work,
        };
        Ok(Checked {
            artifact: Arc::clone(&native.subject.artifact),
            request: native.subject.request.clone(),
            imported,
            native_exact_work: native.exact_work,
        })
    }
}

/// An explicitly selected native checker; no PATH search or runtime download.
#[derive(Clone, Debug)]
pub struct Kernel {
    edition: Edition,
    executable: PathBuf,
    decisions: Option<DecisionLog>,
    finite_selection: Option<FiniteChoice>,
}

/// Metadata for a fresh native decision and its decoded execution view.
/// This wrapper contains the same AcceptedProgram authority, never a second verifier.
#[derive(Debug)]
pub struct Checked {
    artifact: Arc<[u8]>,
    request: Option<Arc<[u8]>>,
    pub(super) imported: Imported,
    native_exact_work: usize,
}

impl Kernel {
    /// Selected path only; resolving it does not attest the native binary.
    pub(in crate::interchange) fn checker_path(&self) -> &Path {
        &self.executable
    }

    pub(crate) fn project_requests(&mut self) -> super::process::ProjectRequests {
        super::process::ProjectRequests::enter(&mut self.executable)
    }

    /// Select the bundled checker in a packaged build or the developer's
    /// configured checker in a source build.
    pub fn selected(edition: Edition) -> Result<Self> {
        Ok(Self::new(Self::select_executable(None)?, edition))
    }

    /// Resolve the checker used by CLI entry points. An explicit path is
    /// supported by source builds. Packaged builds require their bundled checker.
    pub fn select_executable(explicit: Option<&Path>) -> Result<PathBuf> {
        if let Some(path) = super::packaged::select(explicit)? {
            return Ok(path);
        }
        explicit
            .map(Path::to_owned)
            .or_else(|| {
                std::env::var_os("QLEISLI_KERNEL")
                    .filter(|p| !p.is_empty())
                    .map(PathBuf::from)
            })
            .ok_or_else(|| {
                Error::new(
                    "kernel",
                    "select the matching Lean checker with --lean-kernel=PATH or QLEISLI_KERNEL",
                )
            })
    }

    pub fn new(executable: impl AsRef<Path>, edition: Edition) -> Self {
        Self {
            edition,
            executable: executable.as_ref().to_owned(),
            decisions: None,
            finite_selection: None,
        }
    }

    /// Select the exact domain for finite checks issued by this checker.
    pub fn with_coefficient_paradigm(mut self, paradigm: CoefficientParadigm) -> Self {
        self.finite_selection = Some(FiniteChoice::Admit(paradigm));
        self
    }

    fn rechecking(&self, original: CheckedContext) -> Result<Self> {
        let selected = self.finite_selection.map(FiniteChoice::paradigm);
        if selected.is_some() && selected != original.finite_paradigm() {
            return Err(Error::new(
                "coefficient_domain",
                "the requested paradigm differs from the original native decision",
            ));
        }
        Ok(Self {
            finite_selection: original.finite_selection(),
            ..self.clone()
        })
    }

    pub(super) fn rechecking_pure_source(&self, program: &AcceptedProgram) -> Result<Self> {
        if program.edition() != self.edition {
            return Err(Error::new(
                "edition",
                "pure replacement requires the source edition",
            ));
        }
        let Some(paradigm) = program.coefficient_paradigm() else {
            return Err(Error::new(
                "coefficient_domain",
                "pure replacement requires an explicit finite coefficient decision",
            ));
        };
        if program.native.context.scope() != super::native_packet::Scope::Execution
            || !(program.has_raw_execution_check() || program.native.mode() == "--qirf-contract")
        {
            return Err(Error::format(
                "pure replacement requires a finite pure-checkable execution view",
            ));
        }
        self.rechecking(program.native.context)
            .map(|kernel| kernel.with_coefficient_paradigm(paradigm))
    }

    /// Requested constitutional edition, independently of the selected executable.
    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Observe fresh successful native decisions for one diagnostic operation.
    /// The observer carries no acceptance authority and does not pin a binary.
    pub(crate) fn recording(&self) -> (Self, DecisionLog) {
        let decisions = DecisionLog::new();
        (
            Self {
                edition: self.edition,
                executable: self.executable.clone(),
                decisions: Some(decisions.clone()),
                finite_selection: self.finite_selection,
            },
            decisions,
        )
    }

    /// The native checker must accept the same complete input. Any rejection,
    /// unsupported form, exhausted capacity or transport failure blocks use.
    /// A separate request is optional and checked independently by Lean.
    pub fn check(&self, artifact: &[u8], request: Option<&[u8]>) -> Result<Checked> {
        self.check_admission(artifact, request, Mode::Ordinary)
            .map_err(AdmissionFailure::into_diagnostic)
    }

    /// Check a finite QIRF artifact under the explicitly selected exact domain.
    /// Both selections admit the exact legacy finite carrier by canonical inclusion.
    pub fn check_finite_in_paradigm(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        paradigm: CoefficientParadigm,
    ) -> Result<Checked> {
        if self
            .finite_selection
            .is_some_and(|selection| selection.paradigm() != paradigm)
        {
            return Err(Error::new(
                "coefficient_domain",
                "the requested paradigm differs from the checker selection",
            ));
        }
        let mode = if self.finite_selection.is_some() {
            Mode::Ordinary
        } else {
            Mode::FiniteCoefficient(paradigm)
        };
        self.check_admission(artifact, request, mode)
            .map_err(AdmissionFailure::into_diagnostic)
    }

    fn check_admission(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        mode: Mode,
    ) -> AdmissionResult<Checked> {
        self.check_bound_admission(
            artifact,
            request,
            mode.argument(),
            Prepared::description,
            None,
            None,
        )
        .map_err(|mut failure| {
            // Recover a pointer for an already rejected artifact. Native
            // classification remains authoritative for request-only failures.
            if let AdmissionFailure::NativeRejection {
                code: "format" | "invalid_ir",
                diagnostic,
            } = &mut failure
            {
                if let Err(detail) = super::json::parse(artifact)
                    .and_then(|value| super::envelope(&value).map(|_| ()))
                {
                    diagnostic.json_pointer = detail.json_pointer;
                }
            }
            failure
        })
    }

    /// Verify manually built IR through the same original-QIRF boundary as
    /// imported IR. Serialization does not call the legacy verifier first.
    pub fn verify(&self, program: &RawProgram) -> Result<Checked> {
        self.check_raw(program, None, Version::V2, None)
    }

    /// Recheck the original bytes and request against the retained execution view.
    /// All nested evidence and both branch arms reach the kernel. Modes whose
    /// complete typed request view is not retained here reject without erasure.
    pub fn check_program(&self, program: &AcceptedProgram) -> Result<Checked> {
        let context = program.native.context;
        self.rechecking(context)?
            .check_retained_program(program, context.mode(), context.scope())
    }

    /// Obtain a fresh execution decision for a retained body. The execution
    /// scope compares the original artifact, request and live graph directly.
    pub(crate) fn check_program_execution(&self, program: &AcceptedProgram) -> Result<Checked> {
        let context = program.native.context;
        self.rechecking(context)?
            .check_retained_program(program, context.mode(), Scope::Execution)
    }

    /// Recheck an immutable finite R₃ execution handle under canonical inclusion
    /// into R∞. The original artifact, typed request and execution view are
    /// compared by Lean before issuing the target handle. A caller decision
    /// also retains and rechecks its original view and evidence aliases.
    pub fn check_r3_inclusion(&self, source: &AcceptedProgram) -> Result<Checked> {
        if source.coefficient_paradigm() != Some(CoefficientParadigm::R3)
            || source.native.context.scope() == Scope::Inspection
        {
            return Err(Error::new(
                "coefficient_domain",
                "canonical inclusion requires an explicit R_3 execution decision",
            ));
        }
        if self.finite_selection == Some(FiniteChoice::Admit(CoefficientParadigm::R3)) {
            return Err(Error::new(
                "coefficient_domain",
                "canonical inclusion requires R_infty as the target",
            ));
        }
        let mode = match source.native.mode() {
            "--qirf-r3-check" => "--qirf-native",
            mode => mode,
        };
        Self {
            finite_selection: Some(FiniteChoice::IncludeR3),
            ..self.clone()
        }
        .check_retained_program(source, mode, source.native.context.scope())
    }

    fn check_retained_program(
        &self,
        program: &AcceptedProgram,
        mode: &str,
        scope: Scope,
    ) -> Result<Checked> {
        if program.edition() != self.edition {
            return Err(Error::new(
                "edition",
                "accepted program belongs to a different edition",
            ));
        }
        let caller = match (
            program.native.context.scope(),
            scope,
            program.caller.as_ref(),
        ) {
            (Scope::Execution, Scope::Execution, None)
            | (Scope::Caller, Scope::Execution, Some(_)) => None,
            (Scope::Caller, Scope::Caller, Some(origin)) => Some(origin),
            _ => {
                return Err(Error::format(
                    "recheck requires the original execution or caller view",
                ));
            }
        };
        // Compare the exact immutable graph and metadata the caller will keep
        // using. Decoding the original artifact again would compare a different
        // allocation and could hide a divergent retained execution view.
        let graph = match mode {
            "--qirf-native" | "--qirf-r3-check" | "--qirf-r-infty-check" => {
                program.execution_view_description()?
            }
            "--qirf-contract" => {
                let RetainedRequest::Leaf(request) = &program.retained_request else {
                    return Err(Error::format(
                        "leaf recheck requires the complete retained contract request",
                    ));
                };
                request.describe(program.execution_view_graph())?
            }
            "--ordinary-root-check" => {
                let request = program.ordinary_result().ok_or_else(|| {
                    Error::format("ordinary recheck requires the complete retained request")
                })?;
                super::execution_view::finite::ordinary_root::complete_bound(
                    program.execution_view_graph(),
                    request,
                    program.artifact(),
                    program.request().ok_or_else(|| {
                        Error::format("ordinary recheck requires the original request bytes")
                    })?,
                )?
            }
            "--runtime-root-check" => {
                let RetainedRequest::Runtime(request) = &program.retained_request else {
                    return Err(Error::format(
                        "runtime recheck requires the complete retained request",
                    ));
                };
                super::execution_view::finite::runtime_root::complete_bound(
                    program.execution_view_graph(),
                    request,
                    program.artifact(),
                    program.request().ok_or_else(|| {
                        Error::format("runtime recheck requires the original request bytes")
                    })?,
                )?
            }
            "--qmatch-source-v5-check" => {
                let request = program.qmatch_request().ok_or_else(|| {
                    Error::format("qmatch recheck requires the complete retained request")
                })?;
                super::execution_view::finite::qmatch_v5::complete_bound(
                    program.execution_view_graph(),
                    request,
                    program.artifact(),
                    program.request().ok_or_else(|| {
                        Error::format("qmatch recheck requires the original request bytes")
                    })?,
                )?
            }
            _ => {
                return Err(Error::new(
                    "kernel",
                    "rechecking this native mode requires its complete retained typed request view",
                ));
            }
        };
        let subject = self.subject_with_work(
            program.artifact(),
            program.request(),
            program.native.subject.exact_work_limit,
        )?;
        let native = Self::submit_subject(
            subject,
            mode,
            Some(super::native_packet::View {
                graph: &graph,
                caller: caller.map(|origin| origin.parts()),
            }),
        )?;
        let retained = AcceptedProgram {
            native: Arc::new(native.clone()),
            caller: caller.cloned(),
            ..program.clone()
        };
        Ok(Checked {
            artifact: Arc::clone(&native.subject.artifact),
            request: native.subject.request.clone(),
            imported: Imported {
                root_interface: retained.interface.clone(),
                program: retained,
                request_checked: native.request().is_some(),
                exact_work: native.exact_work,
            },
            native_exact_work: native.exact_work,
        })
    }

    /// Explicit QIRF version, type trees and independent request for raw callers.
    /// Returned bytes are exactly those accepted; no post-check reserialization.
    /// Optional contract rejection diagnostics use this same checker and
    /// coefficient selection, without resolving a default executable again.
    pub fn check_raw(
        &self,
        program: &RawProgram,
        interface: Option<&RootInterface>,
        version: Version,
        request: Option<&[u8]>,
    ) -> Result<Checked> {
        let (bytes, caller) = super::encode_caller(program, interface, Encoder::new(version))?;
        self.check_bound(
            &bytes,
            request,
            "--qirf-native",
            Prepared::description,
            Some(&caller),
        )
        .map_err(|mut failure| {
            // An explanation is optional and cannot reverse Lean's rejection.
            if failure.code == "contract" {
                if let Some((pointer, detail)) = rejected_contract_detail(self, program) {
                    failure.message.push_str(": ");
                    failure.message.push_str(&detail.to_string());
                    failure.json_pointer = pointer;
                    failure.counterexample = detail.counterexample;
                }
            }
            failure
        })
    }

    /// Retain the caller's meaning entries while checking their complete graph.
    pub fn check_with_meanings(
        &self,
        program: &AcceptedProgram,
        interface: Option<&RootInterface>,
        meanings: &[crate::contract::meaning::MeaningEvidence],
        request: Option<&[u8]>,
    ) -> Result<Checked> {
        let mut encoder = Encoder::new(Version::V2);
        for meaning in meanings {
            encoder.meanings.insert(
                Arc::clone(meaning.receipt().snapshot_key()),
                meaning.target().clone(),
            );
        }
        let (bytes, caller) = super::encode_caller(program.raw(), interface, encoder)?;
        self.check_bound(
            &bytes,
            request,
            "--qirf-native",
            Prepared::description,
            Some(&caller),
        )
    }

    /// Check the original and converted artifacts against the same request and
    /// the same complete execution view. A target format that cannot represent
    /// a meaning entry rejects explicitly.
    pub fn convert(
        &self,
        artifact: &[u8],
        version: Version,
        request: Option<&[u8]>,
    ) -> Result<Checked> {
        let original = self.check(artifact, request)?;
        let converted = super::convert_proposal(original.artifact(), version)?;
        self.check_against_finite_view(original.program(), &converted)
    }

    /// Native-only inspection does not call Rust semantic acceptance. Execution views use `check`.
    pub fn inspect(&self, artifact: &[u8], request: Option<&[u8]>) -> Result<NativeChecked> {
        self.inspect_mode(artifact, request, "--qirf-native")
    }

    fn inspect_mode(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        mode: &str,
    ) -> Result<NativeChecked> {
        Self::inspect_subject(self.subject(artifact, request)?, mode)
    }

    fn subject(&self, artifact: &[u8], request: Option<&[u8]>) -> Result<Arc<Subject>> {
        self.subject_with_work(artifact, request, crate::contract::DEFAULT_EXACT_WORK)
    }

    fn subject_with_work(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        exact_work_limit: usize,
    ) -> Result<Arc<Subject>> {
        if artifact.is_empty()
            || artifact.len() > 16 << 20
            || request.is_some_and(|r| r.is_empty() || r.len() > 16 << 20)
        {
            return Err(Error::limit(
                "native input must contain 1..16777216 bytes per file",
            ));
        }
        let checker = std::fs::canonicalize(&self.executable)
            .map_err(|e| Error::new("io", format!("cannot resolve Lean checker: {e}")))?;
        Ok(Arc::new(Subject {
            edition: self.edition,
            artifact: Arc::from(artifact),
            request: request.map(Arc::from),
            checker,
            decisions: self.decisions.clone(),
            finite_selection: self.finite_selection,
            exact_work_limit,
        }))
    }

    fn inspect_subject(subject: Arc<Subject>, mode: &str) -> Result<NativeChecked> {
        Self::submit_subject(subject, mode, None)
    }

    fn encode_subject(
        subject: &Subject,
        view: Option<super::native_packet::View<'_>>,
    ) -> Result<(Vec<u8>, super::native_packet::Scope)> {
        let artifact = &subject.artifact;
        let request = &subject.request;
        let mut packet =
            Vec::with_capacity(12 + artifact.len() + request.as_ref().map_or(0, |r| r.len()));
        packet.extend_from_slice(b"QLV1");
        packet.extend_from_slice(&(artifact.len() as u32).to_le_bytes());
        packet.extend_from_slice(&(request.as_ref().map_or(0, |r| r.len()) as u32).to_le_bytes());
        packet.extend_from_slice(artifact);
        if let Some(request) = request {
            packet.extend_from_slice(request);
        }
        super::native_packet::encode(subject.edition, &packet, view)
    }

    fn submit_subject(
        subject: Arc<Subject>,
        mode: &str,
        view: Option<super::native_packet::View<'_>>,
    ) -> Result<NativeChecked> {
        Self::submit_subject_admission(subject, mode, view)
            .map_err(AdmissionFailure::into_diagnostic)
    }

    fn submit_subject_admission(
        subject: Arc<Subject>,
        mode: &str,
        view: Option<super::native_packet::View<'_>>,
    ) -> AdmissionResult<NativeChecked> {
        let request = &subject.request;
        let mode = VerificationMode::new(Mode::parse(mode)?, subject.finite_selection)?;
        let (packet, scope) = Self::encode_subject(&subject, view)?;
        let work = if mode.base == Mode::Contract && scope == Scope::Execution {
            subject.exact_work_limit
        } else {
            crate::contract::DEFAULT_EXACT_WORK
        };
        let decision = runtime::check_mode(
            subject.checker(),
            packet,
            mode,
            runtime::Invocation {
                requested: request.is_some(),
                scope,
                edition: subject.edition,
                work,
                source_subject: request
                    .as_deref()
                    .map(|request| (subject.artifact(), request)),
            },
        )?;
        if let Some(decisions) = &subject.decisions {
            decisions.record(
                subject.checker(),
                decision.context.mode(),
                request.is_some(),
                decision.context.scope(),
                decision.context.finite_paradigm(),
            );
        }
        Ok(NativeChecked {
            subject,
            exact_work: decision.exact_work,
            context: decision.context,
        })
    }
}

impl Checked {
    pub fn artifact(&self) -> &[u8] {
        &self.artifact
    }
    pub fn request(&self) -> Option<&[u8]> {
        self.request.as_deref()
    }
    pub fn imported(&self) -> &Imported {
        &self.imported
    }
    pub fn program(&self) -> &AcceptedProgram {
        &self.imported.program
    }
    pub fn native_exact_work(&self) -> usize {
        self.native_exact_work
    }
    /// Consume the report, retaining the exact reconstructed executable body.
    pub fn into_program(self) -> AcceptedProgram {
        self.imported.program
    }
}

mod contracts;
pub(in crate::interchange) use contracts::instrument_signature;
mod view;

/// Immutable untrusted bytes. Constructing or serializing a proposal grants no authority.
#[derive(Clone, Debug)]
pub struct Proposal {
    artifact: Arc<[u8]>,
    request: Option<Arc<[u8]>>,
}
impl Proposal {
    pub fn new(artifact: &[u8], request: Option<&[u8]>) -> Result<Self> {
        if artifact.is_empty()
            || artifact.len() > 16 << 20
            || request.is_some_and(|r| r.is_empty() || r.len() > 16 << 20)
        {
            return Err(Error::limit(
                "proposal files must contain 1..16777216 bytes",
            ));
        }
        Ok(Self {
            artifact: Arc::from(artifact),
            request: request.map(Arc::from),
        })
    }
    pub fn from_raw(
        program: &RawProgram,
        interface: Option<&RootInterface>,
        version: Version,
        request: Option<&[u8]>,
    ) -> Result<Self> {
        Self::from_raw_with_sources(program, interface, version, request, &[])
    }
    /// Attach bounded original rows as untrusted proposal data. Ordinary native
    /// checking still rejects rows with no evidence reference; carrier checking
    /// independently binds the extra exact rows to its original nominal atoms.
    pub(crate) fn from_raw_with_sources(
        program: &RawProgram,
        interface: Option<&RootInterface>,
        version: Version,
        request: Option<&[u8]>,
        sources: &[(String, String)],
    ) -> Result<Self> {
        if sources.len() > 128 {
            return Err(Error::limit("more than 128 sources"));
        }
        let mut encoder = Encoder::new(version);
        for (path, text) in sources {
            encoder.source(path, text)?;
        }
        Self::new(
            &super::encode_proposal(program, interface, encoder)?,
            request,
        )
    }
    pub fn artifact(&self) -> &[u8] {
        &self.artifact
    }
    pub fn request(&self) -> Option<&[u8]> {
        self.request.as_deref()
    }
}

/// An immutable execution view authorized only by a fresh Lean decision.
///
/// ```compile_fail
/// use qleisli::interchange::native::{AcceptedProgram, Proposal};
/// fn bypass(proposal: Proposal) -> AcceptedProgram { proposal.into() }
/// ```
#[derive(Clone, Debug)]
pub struct AcceptedProgram {
    native: Arc<NativeChecked>,
    // Retain the complete actual graph for #362's native comparison. Execution
    // reads the root Arc in this graph; it is never decoded again to run.
    decoded: Arc<super::DecodedGraph>,
    // The compared caller encoding and alias indices stay with a caller decision.
    caller: Option<Arc<Caller>>,
    interface: Option<RootInterface>,
    derived_effect: crate::ir::Effect,
    output_ports: Vec<crate::ir::QuantumPort>,
    // Inert retention for a future source-to-artifact replay/audit consumer
    // (#356): no current replay, execution or export path reads these two fields.
    // Equations are checked before attachment; retention grants no authority,
    // adds no whole-root request and does not prove source preservation.
    source_instruments: Arc<[Arc<crate::contract::instrument::InstrumentEvidence>]>,
    source_instrument_calls: Arc<[crate::contract::instrument::InstrumentCall]>,
    // Separate source-associated pure equations, exposed by the getter below
    // and inspected by the rectangular Meaning regressions.
    source_pure_equations: Arc<[Arc<super::pure_leaf::SourcePureEquation>]>,
    // Inert exact equations for the actual local ancilla fragments normalized
    // to protected diagonal use. Native decisions precede attachment; this is
    // neither execution input nor a whole-source preservation certificate.
    source_computed_normalizations: Arc<[Arc<super::finite_leaf::SourceUnitaryEquation>]>,
    // Source-only diagnostics for top-level Raw operations and their circuit steps.
    origin: Arc<SourceOrigins>,
    // Actual source lowering coordinates stay with the same prepared Raw body.
    // They are untrusted proposals consumed only by the enclosing qmatch gate.
    source_context: Option<Arc<super::qmatch::ContextSubject>>,
    retained_request: RetainedRequest,
}

/// The typed request compared by the selected native mode, shared by clones.
#[derive(Clone, Debug)]
enum RetainedRequest {
    None,
    Ordinary(Arc<super::ordinary_root::Request>),
    Runtime(Arc<super::runtime_root::Request>),
    Qmatch(Arc<super::qmatch::v5::Request>),
    Leaf(Arc<LeafRequest>),
}

type SpecializationOrigin = (String, crate::frontend::ast::Span, Arc<str>);

#[derive(Debug)]
pub(crate) struct SpecializationSource {
    pub(crate) operation: Option<SpecializationOrigin>,
    pub(crate) ordinary: Option<(String, crate::frontend::ast::Span)>,
    pub(crate) library_call: Option<(Arc<str>, crate::frontend::ast::Span, Arc<str>)>,
    pub(crate) steps: std::collections::BTreeMap<usize, SpecializationOrigin>,
}

#[derive(Default, Debug)]
struct SourceOrigins {
    operations: std::collections::BTreeMap<usize, SpecializationSource>,
    typed_export: Option<SpecializationOrigin>,
}

impl AcceptedProgram {
    /// Source-only context for an unsupported portable export. The fields
    /// carry no acceptance evidence and never come from a foreign artifact.
    #[doc(hidden)]
    pub fn typed_export_origin(&self) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        let (module, span, construct) = self.origin.typed_export.as_ref()?;
        Some((module, *span, construct))
    }

    pub(crate) fn retain_source_origins(
        mut self,
        operations: std::collections::BTreeMap<usize, SpecializationSource>,
        typed_export: Option<SpecializationOrigin>,
    ) -> Self {
        self.origin = Arc::new(SourceOrigins {
            operations,
            typed_export,
        });
        self
    }

    /// Original module, expression span and closed specialization for a
    /// top-level Raw operation emitted inside a generic source declaration.
    /// Available for compiled project entry points. Imported artifacts provide
    /// no such source diagnostic metadata.
    pub fn specialization_origin(
        &self,
        operation: usize,
    ) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        let (module, span, label) = self.origin.operations.get(&operation)?.operation.as_ref()?;
        Some((module.as_str(), *span, label.as_ref()))
    }

    // Keep ordinary expression locations separate from generic provenance.
    // Only project main::main retains this map. Imported artifacts have none.
    pub(crate) fn ordinary_export_origin(
        &self,
        operation: usize,
    ) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        let (module, span) = self.origin.operations.get(&operation)?.ordinary.as_ref()?;
        Some((module.as_str(), *span, "main::main"))
    }

    pub(crate) fn library_call_origin(
        &self,
        operation: usize,
    ) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        let (module, span, target) = self
            .origin
            .operations
            .get(&operation)?
            .library_call
            .as_ref()?;
        Some((module, *span, target))
    }

    pub(crate) fn circuit_specialization_origin(
        &self,
        operation: usize,
        steps: std::ops::Range<usize>,
    ) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        let origins = &self.origin.operations.get(&operation)?.steps;
        let origin = origins.get(&steps.start)?;
        if steps.is_empty()
            || !steps
                .into_iter()
                .all(|index| origins.get(&index) == Some(origin))
        {
            return None;
        }
        Some((origin.0.as_str(), origin.1, origin.2.as_ref()))
    }

    /// A failed workspace equation concerns the whole circuit. Only attach a
    /// nested instance when every step has that same original specialization.
    pub(crate) fn workspace_specialization_origin(
        &self,
        operation: usize,
        step_count: usize,
    ) -> Option<(&str, crate::frontend::ast::Span, &str)> {
        if let Some(origin) = self.specialization_origin(operation) {
            return Some(origin);
        }
        let origins = &self.origin.operations.get(&operation)?.steps;
        if step_count == 0 || origins.len() != step_count {
            return None;
        }
        let (module, first_span, label) = origins.get(&0)?;
        let mut span = *first_span;
        for index in 1..step_count {
            let (other_module, other_span, other_label) = origins.get(&index)?;
            if other_module != module || other_label != label {
                return None;
            }
            span.start = span.start.min(other_span.start);
            span.end = span.end.max(other_span.end);
        }
        Some((module.as_str(), span, label.as_ref()))
    }

    pub(crate) fn source_context(&self) -> Option<&Arc<super::qmatch::ContextSubject>> {
        self.source_context.as_ref()
    }
    pub(crate) fn retain_source_context(
        mut self,
        context: Option<Arc<super::qmatch::ContextSubject>>,
    ) -> Self {
        self.source_context = context;
        self
    }
    pub fn ordinary_result(&self) -> Option<&super::ordinary_root::Request> {
        match &self.retained_request {
            RetainedRequest::Ordinary(request) => Some(request),
            _ => None,
        }
    }
    pub fn runtime_result(&self) -> Option<&super::runtime_root::Request> {
        match &self.retained_request {
            RetainedRequest::Runtime(request) => Some(request),
            RetainedRequest::Qmatch(request) => Some(&request.runtime),
            _ => None,
        }
    }
    fn qmatch_request(&self) -> Option<&super::qmatch::v5::Request> {
        match &self.retained_request {
            RetainedRequest::Qmatch(request) => Some(request),
            _ => None,
        }
    }
    /// The original context profile checked by the retained v5 decision.
    pub fn source_body_scope(&self) -> Option<&'static str> {
        self.qmatch_request().map(|request| request.profile())
    }

    /// Whether the native decision checked the original v5 qmatch context.
    pub fn qmatch_source_checked(&self) -> bool {
        self.source_body_scope() == Some(super::qmatch::v5::PROFILE)
    }
    /// Coefficient selection confirmed in the retained native execution decision.
    pub fn coefficient_paradigm(&self) -> Option<CoefficientParadigm> {
        self.native.context.finite_paradigm()
    }

    /// The source domain recorded by a fresh finite canonical inclusion check.
    pub fn coefficient_inclusion_source(&self) -> Option<CoefficientParadigm> {
        (self.native.context.finite_selection() == Some(FiniteChoice::IncludeR3))
            .then_some(CoefficientParadigm::R3)
    }

    pub(crate) fn has_raw_execution_check(&self) -> bool {
        matches!(
            self.native.mode(),
            "--qirf-native" | "--qirf-r3-check" | "--qirf-r-infty-check"
        ) && self.native.context.scope() == super::native_packet::Scope::Execution
    }
    pub fn edition(&self) -> Edition {
        self.native.edition()
    }
    pub fn artifact(&self) -> &[u8] {
        self.native.artifact()
    }
    /// Portable artifacts cannot silently drop the internal typed-result frame.
    /// `artifact()` remains inspection of the original untrusted subject bytes.
    pub fn portable_artifact(&self) -> Result<&[u8]> {
        if self.ordinary_result().is_some() || self.runtime_result().is_some() {
            return Err(Error::new(
                "unsupported",
                "typed result export requires complete typed artifact/request transport",
            ));
        }
        Ok(self.artifact())
    }
    pub fn request(&self) -> Option<&[u8]> {
        self.native.request()
    }
    pub fn raw(&self) -> &RawProgram {
        &self.decoded.programs[self.decoded.root]
    }
    pub fn program(&self) -> &RawProgram {
        self.raw()
    }
    pub fn root_interface(&self) -> Option<&RootInterface> {
        self.interface.as_ref()
    }
    pub fn native_exact_work(&self) -> usize {
        self.native.exact_work()
    }
    pub fn checker(&self) -> &Path {
        self.native.checker()
    }
    pub fn derived_effect(&self) -> crate::ir::Effect {
        self.derived_effect
    }
    pub fn output_ports(&self) -> &[crate::ir::QuantumPort] {
        &self.output_ports
    }
    pub(super) fn execution_view_graph(&self) -> super::execution_view::finite::Graph<'_> {
        super::execution_view::finite::Graph {
            graph: &self.decoded,
            root: self.raw(),
            interface: self.interface.as_ref(),
            effect: self.derived_effect,
            outputs: &self.output_ports,
        }
    }
    pub(super) fn execution_view_description(&self) -> Result<Vec<u8>> {
        super::execution_view::finite::graph(
            &self.decoded,
            self.raw(),
            self.interface.as_ref(),
            self.derived_effect,
            &self.output_ports,
        )
    }
    /// Source-associated equations retain original bodies and requests. They
    /// do not establish a whole-program source or runtime preservation theorem.
    pub fn source_pure_equations(&self) -> &[Arc<super::pure_leaf::SourcePureEquation>] {
        &self.source_pure_equations
    }
    pub(crate) fn retain_pure_equations(
        mut self,
        equations: Vec<Arc<super::pure_leaf::SourcePureEquation>>,
    ) -> Self {
        self.source_pure_equations = equations.into();
        self
    }
    /// Exact local equations retain the proposed original fragment and its
    /// canonical diagonal reference. They do not prove whole-source lowering,
    /// computed-scope cleanup, or target/resource preservation.
    pub fn source_computed_normalizations(
        &self,
    ) -> &[Arc<super::finite_leaf::SourceUnitaryEquation>] {
        &self.source_computed_normalizations
    }
    pub(crate) fn retain_computed_normalizations(
        mut self,
        equations: Vec<Arc<super::finite_leaf::SourceUnitaryEquation>>,
    ) -> Self {
        self.source_computed_normalizations = equations.into();
        self
    }
    pub(crate) fn kernel(&self) -> Kernel {
        self.native.kernel()
    }
    pub(crate) fn retain_instruments(
        mut self,
        pairs: Vec<Arc<crate::contract::instrument::InstrumentEvidence>>,
    ) -> Self {
        self.source_instruments = pairs.into();
        self
    }
    pub(crate) fn retain_instrument_calls(
        mut self,
        calls: Vec<crate::contract::instrument::InstrumentCall>,
    ) -> Self {
        self.source_instrument_calls = calls.into();
        self
    }
}
impl Kernel {
    pub fn accept(&self, proposal: &Proposal) -> Result<AcceptedProgram> {
        self.accept_with_provenance(proposal)
            .map_err(AdmissionFailure::into_diagnostic)
    }

    /// Run the same admission as `accept` and retain the origin of a failure.
    pub fn accept_with_provenance(
        &self,
        proposal: &Proposal,
    ) -> std::result::Result<AcceptedProgram, AdmissionFailure> {
        self.check_admission(proposal.artifact(), proposal.request(), Mode::Ordinary)
            .map(Checked::into_program)
    }

    pub fn accept_raw(&self, program: RawProgram) -> Result<AcceptedProgram> {
        self.verify(&program).map(Checked::into_program)
    }
    pub(crate) fn accept_raw_with_budget(
        &self,
        program: RawProgram,
        budget: &mut crate::contract::exact::Budget,
    ) -> Result<AcceptedProgram> {
        let accepted = self.accept_raw(program)?;
        budget
            .charge(accepted.native_exact_work())
            .map_err(crate::contract::ContractError::from)
            .map_err(super::contract_error)?;
        Ok(accepted)
    }

    pub(crate) fn function_evidence(
        &self,
        signature: &crate::contract::BasisType,
        bits: usize,
        implementation: &RawProgram,
        specification: &RawProgram,
        identity: crate::contract::function::RetainedIdentity,
        budget: &mut crate::contract::exact::Budget,
    ) -> Result<crate::contract::FunctionEvidence> {
        use super::{codec::Codec, json::Value};
        use crate::ir::*;
        let mut encoder = Encoder::new(Version::V2);
        encoder.entries.push(Value::Null);
        encoder.evidence_fields(
            0,
            signature,
            implementation,
            specification,
            identity.parts(),
            None,
        )?;
        // An untrusted call root makes the proposed evidence a reachable graph
        // dependency. No staged FunctionEvidence escapes before Lean accepts.
        let root_raw = RawProgram {
            quantum_inputs: vec![QuantumPort {
                token: TokenId(0),
                wires: (0..bits as u32).map(WireId).collect(),
                shape: BasisShape { bits: bits as u8 },
            }],
            classical_inputs: vec![],
            operations: vec![],
            quantum_outputs: vec![TokenId(1)],
            classical_outputs: vec![],
            declared_effect: Effect::Unitary,
        };
        let mut root_value = root_raw.write(&mut encoder)?;
        let Value::Object(ref mut fields) = root_value else {
            unreachable!()
        };
        fields.insert(
            "operations".into(),
            Value::Array(vec![Value::object([
                ("tag", Value::String("apply_unitary".into())),
                ("input", Value::Number(0)),
                ("output", Value::Number(1)),
                (
                    "steps",
                    Value::Array(vec![Value::object([
                        ("controls", Value::Array(vec![])),
                        (
                            "action",
                            Value::object([
                                ("tag", Value::String("contract".into())),
                                (
                                    "indices",
                                    Value::Array(
                                        (0..bits).map(|n| Value::Number(n as u64)).collect(),
                                    ),
                                ),
                                ("evidence", Value::Number(0)),
                                ("adjoint", Value::Bool(false)),
                            ]),
                        ),
                    ])]),
                ),
            ])]),
        );
        let root = encoder.programs.len();
        encoder.programs.push(root_value);
        let bytes = super::finish_proposal(root, None, encoder)?;
        let accepted = self.accept(&Proposal::new(&bytes, None)?)?;
        budget
            .charge(accepted.native_exact_work())
            .map_err(crate::contract::ContractError::from)
            .map_err(super::contract_error)?;
        let RawOp::ApplyUnitary { steps, .. } = &accepted.raw().operations[0] else {
            return Err(Error::format("native function view missing call"));
        };
        let CircuitAction::Contract { evidence, .. } = &steps[0].action else {
            return Err(Error::format("native function view missing evidence"));
        };
        evidence
            .as_ref()
            .clone()
            .retain_identity(identity)
            .map_err(super::contract_error)
    }
}

fn rejected_contract_detail(
    kernel: &Kernel,
    raw: &RawProgram,
) -> Option<(String, crate::contract::ContractDiagnostic)> {
    use crate::contract::ContractDiagnostic;
    use crate::ir::RawOp;
    fn visit(
        kernel: &Kernel,
        ops: &[RawOp],
        prefix: &str,
        budget: &mut crate::contract::exact::Budget,
    ) -> Option<(String, ContractDiagnostic)> {
        for (index, op) in ops.iter().enumerate() {
            if budget.charge(1).is_err() {
                return None;
            }
            let pointer = format!("{prefix}/{index}");
            match op {
                RawOp::CertifiedCompute {
                    function,
                    use_steps,
                    logical_steps,
                    ..
                } if function.len().is_power_of_two() => {
                    let bits = function.len().trailing_zeros() as usize;
                    if let Err(diagnostic) = crate::contract::check_computed_diagnostic_with_budget(
                        crate::contract::ContractChecker::Selected(kernel),
                        bits,
                        function,
                        use_steps,
                        logical_steps,
                        budget,
                    ) {
                        if diagnostic.error == crate::contract::ContractError::EquationMismatch {
                            return Some((pointer, diagnostic));
                        }
                    }
                }
                RawOp::ClassicalBranch {
                    then_ops, else_ops, ..
                } => {
                    if let Some(found) =
                        visit(kernel, then_ops, &format!("{pointer}/then_ops"), budget).or_else(
                            || visit(kernel, else_ops, &format!("{pointer}/else_ops"), budget),
                        )
                    {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
        None
    }
    visit(
        kernel,
        &raw.operations,
        "/operations",
        &mut crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK),
    )
}

#[cfg(test)]
mod preparation_tests {
    use super::*;
    use crate::interchange::json::{self, Value};

    fn artifact(name: &str) -> Vec<u8> {
        let rows = json::parse(include_bytes!(
            "../../tests/fixtures/verification_v030/execution-view-binding/finite-graph-vectors.json"
        ))
        .unwrap();
        let row = rows
            .array()
            .unwrap()
            .iter()
            .find(|row| row.field("name").unwrap().text().unwrap() == name)
            .unwrap();
        json::encode(row.field("artifact").unwrap()).unwrap()
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn binding_retains_predecision_root_and_every_dependency_allocation() {
        let kernel = Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let mut bytes = artifact("non-topological-evidence-indices");
        let original = bytes.clone();
        let subject = kernel.subject(&bytes, None).unwrap();
        let prepared = Prepared::new(Arc::clone(&subject)).unwrap();
        let graph = Arc::clone(&prepared.decoded);
        assert_eq!(graph.evidence.len(), 2);
        let root = Arc::clone(&graph.programs[graph.root]);
        let dependencies = graph.evidence.clone();
        // Caller buffers are no longer involved in either decoding or IO.
        bytes.fill(0);
        let view = prepared.description().unwrap();
        let native = Kernel::submit_subject(
            Arc::clone(&subject),
            "--qirf-native",
            Some(super::super::native_packet::View {
                graph: &view,
                caller: None,
            }),
        )
        .unwrap();
        let accepted = prepared.bind(native).unwrap().into_program();
        assert_eq!(accepted.artifact(), original);
        assert!(Arc::ptr_eq(&accepted.native.subject, &subject));
        assert!(Arc::ptr_eq(&accepted.decoded, &graph));
        assert!(Arc::ptr_eq(&accepted.decoded.programs[graph.root], &root));
        for (before, after) in dependencies.iter().zip(&accepted.decoded.evidence) {
            assert!(Arc::ptr_eq(before, after));
        }
        assert_eq!(accepted.raw(), root.as_ref());
        assert!(accepted.native_exact_work() > 0);
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn equal_bytes_from_another_fresh_invocation_cannot_bind_prepared_data() {
        let kernel = Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let bytes = artifact("phase-graph");
        let subject = kernel.subject(&bytes, None).unwrap();
        let prepared = Prepared::new(Arc::clone(&subject)).unwrap();
        let other = kernel.inspect(&bytes, None).unwrap();
        assert_eq!(subject.artifact(), other.artifact());
        assert!(!Arc::ptr_eq(&subject, &other.subject));
        let failure = prepared.bind(other).unwrap_err();
        assert_eq!(failure.code, "kernel");
        assert_eq!(
            failure.message,
            "native decision belongs to a different subject"
        );
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn inspection_of_the_same_subject_cannot_authorize_execution() {
        let kernel = Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let subject = kernel.subject(&artifact("phase-graph"), None).unwrap();
        let prepared = Prepared::new(Arc::clone(&subject)).unwrap();
        let native = Kernel::inspect_subject(subject, "--qirf-native").unwrap();
        let error = prepared.bind(native).unwrap_err();
        assert_eq!(error.code, "kernel");
        assert_eq!(
            error.message,
            "inspection does not authorize an execution view"
        );
    }

    #[test]
    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    fn divergent_actual_decoded_root_is_rejected_while_original_inspection_succeeds() {
        let kernel = Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let subject = kernel.subject(&artifact("phase-graph"), None).unwrap();
        let mut prepared = Prepared::new(Arc::clone(&subject)).unwrap();
        let graph = Arc::get_mut(&mut prepared.decoded).unwrap();
        let root = Arc::make_mut(&mut graph.programs[graph.root]);
        let crate::ir::RawOp::Gate { gate, .. } = &mut root.operations[2] else {
            panic!("the phase fixture must retain its original T gate")
        };
        assert_eq!(*gate, crate::ir::SingleGate::T);
        *gate = crate::ir::SingleGate::Z;
        let view = prepared.description().unwrap();
        Kernel::inspect_subject(Arc::clone(&subject), "--qirf-native").unwrap();
        let error = Kernel::submit_subject(
            subject,
            "--qirf-native",
            Some(super::super::native_packet::View {
                graph: &view,
                caller: None,
            }),
        )
        .unwrap_err();
        assert_eq!(error.code, "decoded_view");
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn materialization_is_not_acceptance_and_native_rejections_stay_authoritative() {
        let kernel = Kernel::selected(crate::edition::Edition::E2026).unwrap();
        let mut value = json::parse(&artifact("hidden-discard-graph")).unwrap();
        let Value::Object(fields) = &mut value else {
            panic!("object")
        };
        let Value::Array(programs) = fields.get_mut("programs").unwrap() else {
            panic!("array")
        };
        let Value::Object(root) = &mut programs[0] else {
            panic!("program")
        };
        root.insert("declared_effect".into(), Value::String("unitary".into()));
        let bytes = json::encode(&value).unwrap();
        let prepared = Prepared::new(kernel.subject(&bytes, None).unwrap()).unwrap();
        assert_eq!(prepared.derived_effect, crate::ir::Effect::Observe);
        let inspection = kernel.inspect(&bytes, None).unwrap_err();
        let execution = kernel.check(&bytes, None).unwrap_err();
        assert_eq!(execution.code, "invalid_ir");
        assert_eq!(execution.code, inspection.code);
        assert_eq!(execution.message, inspection.message);

        // A simultaneous decoder failure must not replace Lean's refusal.
        assert!(Prepared::new(kernel.subject(b"{", None).unwrap()).is_err());
        let inspection = kernel.inspect(b"{", None).unwrap_err();
        let execution = kernel.check(b"{", None).unwrap_err();
        assert_eq!(execution.code, inspection.code);
        assert_eq!(execution.message, inspection.message);
    }
}
