//! Bounded, untrusted OpenQASM 3, QIR and LLVQM adapters for closed terminal circuits.
//!
//! See the fixed interoperability contract for the accepted subset, QIS and limits. Imported
//! ownership is independently verified; translation correctness is not proved
//! by that check. Export never transfers Qleisli evidence to an external tool.

mod export;
mod llq;
mod openqasm;
mod placement;
mod profile;
mod qir;

use crate::AcceptedProgram;
use crate::frontend::ast::Span;
use std::fmt;

pub use llq::export_llq;
pub use openqasm::{import_openqasm3, import_openqasm3_with_kernel};

/// Maximum UTF-8 source size accepted by the initial OpenQASM adapter.
pub const MAX_OPENQASM_BYTES: usize = 1 << 20;
pub(crate) const MAX_QUBITS: usize = 12;
pub(crate) const MAX_GATES: usize = 4096;
pub(crate) const MAX_TOKENS: usize = 65_536;
pub(crate) const MAX_OPERATIONS: usize = 65_536;

/// Stable categories for the initial adapter; no partial artifact is returned.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InteropErrorKind {
    Parse,
    Unsupported,
    Limit,
    InvalidIr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InteropError {
    pub kind: InteropErrorKind,
    pub message: String,
    /// Original UTF-8 byte range, when an import token identifies the failure.
    pub span: Option<Span>,
    /// Zero-based top-level raw operation index, when an export op fails.
    pub operation: Option<usize>,
}

impl InteropError {
    fn new(kind: InteropErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            span: None,
            operation: None,
        }
    }
    fn unsupported(message: impl Into<String>) -> Self {
        Self::new(InteropErrorKind::Unsupported, message)
    }
    fn limit(message: impl Into<String>) -> Self {
        Self::new(InteropErrorKind::Limit, message)
    }
    fn at(mut self, span: Span) -> Self {
        self.span = Some(span);
        self
    }
}

impl fmt::Display for InteropError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.kind, self.message)?;
        if let Some(span) = self.span {
            write!(f, " at bytes {}..{}", span.start, span.end)?;
        }
        if let Some(index) = self.operation {
            write!(f, " at raw operation {index}")?;
        }
        Ok(())
    }
}
impl std::error::Error for InteropError {}

/// Resources checked by Lean for the exact OpenQASM text returned with them.
#[derive(Debug, PartialEq, Eq)]
pub struct OpenQasmResources {
    pub exact_work: usize,
    pub qubits: usize,
    pub resets: usize,
    pub gates: usize,
    pub swaps: usize,
    pub t_gates: usize,
    pub measurements: usize,
}

/// Export a closed typed workspace or computed scope and check the placement of the
/// emitted gates against its original source before returning resource counts.
/// The checked terminal subset includes workspace intervals in named calls.
/// For compatibility, an unusable checker reply still maps to `InvalidIr` here.
/// Use [`export_openqasm3_classified`] to distinguish transport failures.
pub fn export_openqasm3_with_resources(
    program: &AcceptedProgram,
) -> Result<(String, OpenQasmResources), InteropError> {
    openqasm_with_resources(program).map_err(|error| error.into_legacy().error)
}

fn openqasm_with_resources(
    program: &AcceptedProgram,
) -> Result<(String, OpenQasmResources), OpenQasmExportError<'_>> {
    let locate = |error| export_diagnostic(program, error, None);
    profile::check_openqasm_result(program).map_err(locate)?;
    let context = program
        .source_context()
        .ok_or_else(|| {
            InteropError::unsupported("checked OpenQASM resources require original typed source")
        })
        .map_err(locate)?;
    let intervals =
        placement::workspace_intervals(context, program.raw().operations.len()).map_err(locate)?;
    if intervals.is_empty()
        && !program.raw().operations.iter().any(|op| {
            matches!(
                op,
                crate::ir::RawOp::StructuralCompute { .. }
                    | crate::ir::RawOp::ComputeUseUncompute { .. }
            )
        })
    {
        return Err(locate(InteropError::unsupported(
            "checked OpenQASM resources require a source workspace or protected computed scope",
        ))
        .into());
    }
    let mut failed_steps = None;
    let (circuit, alignment) =
        profile::extract_with_alignment(program, Some(&intervals), &mut failed_steps)
            .map_err(|error| export_diagnostic(program, error, failed_steps))?;
    let text = openqasm::write(&circuit).map_err(locate)?;
    let resources = placement::checked_resources(program, text.as_bytes(), &alignment, &intervals)?;
    Ok((text, resources))
}

/// Export a closed, verified terminal-profile program as OpenQASM 3.0.
/// Typed classical results use the checked measurement-bit order. Unit emits
/// no bits, and the target contains no nominal types or tuple metadata.
pub fn export_openqasm3(program: &AcceptedProgram) -> Result<String, InteropError> {
    openqasm_text(program, &mut None)
}

fn openqasm_text(
    program: &AcceptedProgram,
    failed_steps: &mut Option<std::ops::Range<usize>>,
) -> Result<String, InteropError> {
    profile::check_openqasm_result(program)?;
    openqasm::write(&profile::extract(program, failed_steps)?)
}

/// Export QIR 2.0 Base Profile text with the explicit QIS in the connection spec.
/// Standard LLVM assembly/verification and target support remain external gates.
pub fn export_qir_base(program: &AcceptedProgram) -> Result<String, InteropError> {
    qir_text(program, &mut None)
}

fn qir_text(
    program: &AcceptedProgram,
    failed_steps: &mut Option<std::ops::Range<usize>>,
) -> Result<String, InteropError> {
    program
        .portable_artifact()
        .map_err(|error| InteropError::unsupported(error.to_string()))?;
    Ok(qir::write(&profile::extract(program, failed_steps)?))
}

/// An export failure with optional original module, byte range and instance.
#[derive(Debug)]
pub struct TerminalExportDiagnostic<'a> {
    pub error: InteropError,
    pub specialization: Option<(&'a str, Span, &'a str)>,
}

/// OpenQASM export errors with a separate channel for an unavailable placement decision.
#[derive(Debug)]
pub enum OpenQasmExportError<'a> {
    /// The exporter or placement checker refused the input.
    Export(TerminalExportDiagnostic<'a>),
    /// The checker or its transport could not supply a usable decision.
    Project(crate::interchange::Error),
}

impl<'a> From<TerminalExportDiagnostic<'a>> for OpenQasmExportError<'a> {
    fn from(diagnostic: TerminalExportDiagnostic<'a>) -> Self {
        Self::Export(diagnostic)
    }
}

impl<'a> OpenQasmExportError<'a> {
    fn into_legacy(self) -> TerminalExportDiagnostic<'a> {
        match self {
            Self::Export(diagnostic) => diagnostic,
            Self::Project(error) => TerminalExportDiagnostic {
                error: InteropError::new(InteropErrorKind::InvalidIr, error.to_string()),
                specialization: None,
            },
        }
    }
}

impl fmt::Display for OpenQasmExportError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Export(diagnostic) => diagnostic.error.fmt(f),
            Self::Project(error) => write!(f, "Project: {error}"),
        }
    }
}

impl std::error::Error for OpenQasmExportError<'_> {}

fn export_diagnostic(
    program: &AcceptedProgram,
    error: InteropError,
    failed_steps: Option<std::ops::Range<usize>>,
) -> TerminalExportDiagnostic<'_> {
    let specialization = error.operation.and_then(|operation| {
        program.library_call_origin(operation).or_else(|| {
            failed_steps
                .and_then(|steps| program.circuit_specialization_origin(operation, steps))
                .or_else(|| program.specialization_origin(operation))
                .or_else(|| program.ordinary_export_origin(operation))
        })
    });
    TerminalExportDiagnostic {
        error,
        specialization,
    }
}

/// Export OpenQASM for the source-aware CLI.
#[doc(hidden)]
pub fn export_openqasm_for_cli(
    program: &AcceptedProgram,
    resources: bool,
) -> Result<(String, Option<OpenQasmResources>), TerminalExportDiagnostic<'_>> {
    export_openqasm3_classified(program, resources).map_err(OpenQasmExportError::into_legacy)
}

/// Export OpenQASM and optionally check placement and return resource counts.
/// With `resources` enabled, a transport failure yields [`OpenQasmExportError::Project`].
/// A failed check never returns partial text or counts.
pub fn export_openqasm3_classified(
    program: &AcceptedProgram,
    resources: bool,
) -> Result<(String, Option<OpenQasmResources>), OpenQasmExportError<'_>> {
    if resources {
        return openqasm_with_resources(program).map(|(text, resources)| (text, Some(resources)));
    }
    let mut failed_steps = None;
    openqasm_text(program, &mut failed_steps)
        .map(|text| (text, None))
        .map_err(|error| export_diagnostic(program, error, failed_steps).into())
}

/// Export QIR for the source-aware CLI.
#[doc(hidden)]
pub fn export_qir_for_cli(
    program: &AcceptedProgram,
) -> Result<String, TerminalExportDiagnostic<'_>> {
    let mut failed_steps = None;
    qir_text(program, &mut failed_steps)
        .map_err(|error| export_diagnostic(program, error, failed_steps))
}
