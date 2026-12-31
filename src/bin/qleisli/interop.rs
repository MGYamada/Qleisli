//! Bounded host transport; imported artifacts require a fresh native IR check.
use std::ffi::OsString;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use qleisli::AcceptedProgram;
use qleisli::frontend::diagnostic::{Diagnostic, DiagnosticWithRelated, SourceLocation};
use qleisli::frontend::project::{Project, SourcePolicy};
use qleisli::interchange;
use qleisli::interchange::native::Kernel;
use qleisli::interop::{self, InteropErrorKind};
use qleisli::sim::{SimulationLimits, run_closed};

use super::json::{
    artifact_error_json, distribution_json, envelope, located_diagnostic_json, quoted,
    samples_json, simulation_failure, with_coefficient_paradigm,
};
use super::options::{DEFAULT_COEFFICIENT_PARADIGM, coefficient_paradigm, natural};

enum Failure {
    Diagnostic(DiagnosticWithRelated),
    Artifact(interchange::Error),
}

impl From<Diagnostic> for Failure {
    fn from(value: Diagnostic) -> Self {
        Self::Diagnostic(value.into())
    }
}

fn failure(code: &'static str, message: impl Into<String>) -> Failure {
    Failure::from(Diagnostic {
        counterexample: None,
        boundary: None,
        code,
        message: message.into(),
        primary: None,
    })
}

fn adapter(error: interop::InteropError, source: Option<(&Path, &str)>) -> Failure {
    let primary =
        source.and_then(|(path, text)| SourceLocation::from_span(path, text, error.span?));
    Failure::from(Diagnostic {
        counterexample: None,
        boundary: None,
        code: match error.kind {
            InteropErrorKind::Parse => "parse",
            InteropErrorKind::Unsupported => "unsupported",
            InteropErrorKind::Limit => "limit",
            InteropErrorKind::InvalidIr => "invalid_ir",
        },
        message: error.to_string(),
        primary,
    })
}

fn export_failure(
    diagnostic: interop::TerminalExportDiagnostic<'_>,
    target: &str,
    project: Option<&Project>,
) -> Failure {
    let mut error = diagnostic.error;
    let mut source = None;
    if let Some(project) = project {
        if let Some((module, span, specialization)) = diagnostic.specialization {
            error.message = format!("{target} export of {specialization}: {}", error.message);
            source = project.modules.get(module).map(|module| {
                error.span = Some(span);
                (module.path.as_path(), module.source.as_str())
            });
        } else {
            error.message = format!("{target} export of main::main: {}", error.message);
        }
    }
    adapter(error, source)
}

fn artifact(error: interchange::Error) -> Failure {
    Failure::Artifact(error)
}

fn bytes(path: &Path, limit: usize) -> Result<Vec<u8>, Failure> {
    let reader: Box<dyn Read> = if path == Path::new("-") {
        Box::new(std::io::stdin())
    } else {
        Box::new(
            super::artifacts::open_regular(path).map_err(|e| failure("project", e.to_string()))?,
        )
    };
    let mut data = Vec::new();
    reader
        .take(limit as u64 + 1)
        .read_to_end(&mut data)
        .map_err(|e| failure("project", e.to_string()))?;
    if data.len() > limit {
        return Err(failure("limit", "input byte limit exceeded"));
    }
    Ok(data)
}

fn load(format: &str, path: &Path, kernel: &Kernel) -> Result<AcceptedProgram, Failure> {
    if format == "qirf" {
        return kernel
            .check(&bytes(path, 16 << 20)?, None)
            .map(|checked| checked.into_program())
            .map_err(artifact);
    }
    match format {
        "qasm" => {
            let data = bytes(path, interop::MAX_OPENQASM_BYTES)?;
            let text =
                std::str::from_utf8(&data).map_err(|_| failure("parse", "input is not UTF-8"))?;
            interop::import_openqasm3_with_kernel(text, kernel)
                .map_err(|e| adapter(e, Some((path, text))))
        }
        _ => Err(failure(
            "usage",
            "input must be qasm, qirf, or a qli project directory",
        )),
    }
}

fn execute(args: &[OsString], root: &mut PathBuf) -> Result<String, Failure> {
    let usage = || failure("usage", super::options::USAGE);
    if args.len() < 3 {
        return Err(usage());
    }
    let action = args[0].to_str().ok_or_else(usage)?;
    *root = PathBuf::from(&args[1]);
    let (mut format, mut shots, mut seed, mut json) = (None, None, None, false);
    let mut resources = false;
    let mut output = None;
    let mut checker = None;
    let mut paradigm = None;
    let mut edition: Option<qleisli::edition::Edition> = None;
    let mut expected_edition: Option<qleisli::edition::Edition> = None;
    for arg in &args[2..] {
        match arg.to_str() {
            Some("--format=json") if !json => json = true,
            Some("--resources") if !resources => resources = true,
            Some(s) if s.starts_with("--paradigm=") && paradigm.is_none() => {
                paradigm = Some(coefficient_paradigm(&s[11..]).ok_or_else(usage)?);
            }
            Some(s) if s.starts_with("--edition=") && edition.is_none() => {
                edition = Some(s[10..].parse().map_err(
                    |e: qleisli::edition::UnsupportedEdition| failure("edition", e.to_string()),
                )?);
            }
            Some(s) if s.starts_with("--expect-edition=") && expected_edition.is_none() => {
                expected_edition = Some(s[17..].parse().map_err(
                    |e: qleisli::edition::UnsupportedEdition| failure("edition", e.to_string()),
                )?);
            }
            Some(s) if s.starts_with("--input=") && format.is_none() => format = Some(&s[8..]),
            Some(s) if s.starts_with("--output=") && output.is_none() && s.len() > 9 => {
                output = Some(Path::new(&s[9..]));
            }
            Some(s) if s.starts_with("--lean-kernel=") && checker.is_none() && s.len() > 14 => {
                checker = Some(PathBuf::from(&s[14..]));
            }
            Some(s) if s.starts_with("--shots=") && shots.is_none() => {
                shots = Some(natural(&s[8..]).ok_or_else(usage)?)
            }
            Some(s) if s.starts_with("--seed=") && seed.is_none() => {
                seed = Some(natural(&s[7..]).ok_or_else(usage)?)
            }
            _ => return Err(usage()),
        }
    }
    if !matches!(
        action,
        "check" | "run" | "sample" | "emit-ir" | "emit-qasm" | "emit-qir" | "emit-llq"
    ) || if action == "sample" {
        !shots.is_some_and(|n| (1..=1_000_000).contains(&n)) || seed.is_none()
    } else {
        shots.is_some() || seed.is_some()
    } {
        return Err(usage());
    }
    let format = format.ok_or_else(usage)?;
    if (action == "emit-llq" && format != "qirf") || (action != "emit-llq" && output.is_some()) {
        return Err(usage());
    }
    if resources && (action != "emit-qasm" || format != "qli") {
        return Err(usage());
    }
    if format == "qli" && root != Path::new("-") {
        // Match the source loader's absolute identities for JSON source spans.
        *root = std::fs::canonicalize(&*root).unwrap_or_else(|_| root.clone());
    }
    let selected_kernel = |edition| -> Result<Kernel, Failure> {
        let path = Kernel::select_executable(checker.as_deref()).map_err(artifact)?;
        let kernel = Kernel::new(path, edition);
        Ok(kernel.with_coefficient_paradigm(paradigm.unwrap_or(DEFAULT_COEFFICIENT_PARADIGM)))
    };
    let source_project;
    let loaded = if format == "qli" {
        if edition.is_some() || root == Path::new("-") {
            return Err(usage());
        }
        let project = Project::load_with_policy(
            root,
            SourcePolicy::Bounded {
                source_bytes: 1 << 20,
                project_bytes: 16 << 20,
            },
        )?;
        if expected_edition.is_some_and(|expected| expected != project.edition()) {
            return Err(failure(
                "edition",
                "source manifest edition disagrees with the explicit caller expectation",
            ));
        }
        let kernel = selected_kernel(project.edition())?;
        let program = project
            .compile_entry_with_related(&kernel)
            .map_err(Failure::Diagnostic)?;
        source_project = Some(project);
        program
    } else if matches!(format, "qasm" | "qirf") {
        if expected_edition.is_some() {
            return Err(usage());
        }
        let edition = edition.ok_or_else(|| failure("edition",
            "raw/foreign input requires --edition=2026; edition selects the constitutional regime, independently of the compiler release"))?;
        source_project = None;
        load(format, root, &selected_kernel(edition)?)?
    } else {
        return Err(usage());
    };
    let program = &loaded;
    let coefficient = program.coefficient_paradigm();
    let text = match action {
        "check" => {
            return super::check_report::ArtifactReport::new(program)
                .json(None)
                .map_err(Failure::from);
        }
        "run" => {
            return distribution_json(
                run_closed(program, SimulationLimits::default()).map_err(simulation_failure)?,
            )
            .map(|result| with_coefficient_paradigm(result, coefficient))
            .map_err(Failure::from);
        }
        "sample" => {
            let seed = seed.unwrap();
            let (samples, steps) = super::samples::collect(program, shots.unwrap(), seed)?;
            return Ok(with_coefficient_paradigm(
                samples_json(&samples, seed, steps, ", "),
                coefficient,
            ));
        }
        "emit-ir" => String::from_utf8(
            super::artifacts::portable(program, source_project.as_ref())
                .map_err(|failure| match failure {
                    super::artifacts::Failure::Source(error) => Failure::Diagnostic(error),
                    super::artifacts::Failure::Artifact(error) => Failure::Artifact(error),
                })?
                .to_vec(),
        )
        .map_err(|_| failure("format", "export is not UTF-8"))?,
        "emit-qasm" => {
            let (text, counts) =
                interop::export_openqasm3_classified(program, resources).map_err(|error| {
                    match error {
                        interop::OpenQasmExportError::Project(_) => {
                            failure("project", error.to_string())
                        }
                        interop::OpenQasmExportError::Export(diagnostic) => {
                            export_failure(diagnostic, "OpenQASM 3", source_project.as_ref())
                        }
                    }
                })?;
            if let Some(counts) = counts {
                return Ok(format!(
                    concat!(
                        "{{\"text\":{},\"resources\":{{\"exact_work\":{},\"qubits\":{},\"resets\":{},",
                        "\"gates\":{},\"swaps\":{},\"t_gates\":{},\"measurements\":{}}}}}"
                    ),
                    quoted(&text),
                    counts.exact_work,
                    counts.qubits,
                    counts.resets,
                    counts.gates,
                    counts.swaps,
                    counts.t_gates,
                    counts.measurements,
                ));
            }
            text
        }
        "emit-qir" => interop::export_qir_for_cli(program).map_err(|error| {
            export_failure(error, "QIR 2.0 Base Profile", source_project.as_ref())
        })?,
        "emit-llq" => {
            let text = interop::export_llq(program).map_err(|error| adapter(error, None))?;
            if let Some(path) = output {
                super::artifacts::write_new(path, text.as_bytes()).map_err(
                    |error| match error {
                        super::artifacts::Failure::Source(error) => Failure::from(error.diagnostic),
                        super::artifacts::Failure::Artifact(error) => artifact(error),
                    },
                )?;
            }
            text
        }
        _ => unreachable!(),
    };
    Ok(format!("{{\"text\":{}}}", quoted(&text)))
}

pub(super) fn run(args: &[OsString]) -> ExitCode {
    let action = args.first().and_then(|s| s.to_str()).unwrap_or("");
    let command = format!("interop {action}");
    let mut root = PathBuf::new();
    let (document, status) = match execute(args, &mut root) {
        Ok(result) => (envelope(&command, None, &result), ExitCode::SUCCESS),
        Err(error) => {
            let (diagnostic, status) = match error {
                Failure::Artifact(error) => (artifact_error_json(&error), 1),
                Failure::Diagnostic(DiagnosticWithRelated {
                    diagnostic: error,
                    declaration,
                }) => {
                    let source_root = if error.primary.as_ref().is_some_and(|p| p.path == root) {
                        root.parent().unwrap_or(Path::new(""))
                    } else {
                        &root
                    };
                    (
                        located_diagnostic_json(
                            source_root,
                            &error,
                            "error",
                            declaration.as_deref(),
                        ),
                        if error.code == "usage" { 2 } else { 1 },
                    )
                }
            };
            (
                envelope(&command, Some(&diagnostic), "null"),
                ExitCode::from(status),
            )
        }
    };
    match std::io::stdout().lock().write_all(document.as_bytes()) {
        Ok(()) => status,
        Err(e) => {
            super::print_diagnostic(format_args!("could not write connection result: {e}"));
            ExitCode::FAILURE
        }
    }
}
