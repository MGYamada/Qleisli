//! Version-1 CLI result transport, outside the IR/evidence acceptance boundary.

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
#[cfg(test)]
use std::path::PathBuf;
use std::process::ExitCode;

use qleisli::frontend::diagnostic::{
    Diagnostic, DiagnosticBoundary, QuantumOwnershipBoundary, SourceLocation,
};
use qleisli::sim::Sample;

use super::source_commands::failure;
pub(super) use super::source_commands::simulation_failure;
use super::source_commands::{Failure, Outcome, Success};

pub(super) fn quoted(text: &str) -> String {
    let mut output = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            '\u{0}'..='\u{1f}' => write!(output, "\\u{:04x}", ch as u32).unwrap(),
            _ => output.push(ch),
        }
    }
    output.push('"');
    output
}

pub(super) fn envelope(command: &str, diagnostic: Option<&str>, result: &str) -> String {
    format!(
        "{{\"format\":\"qleisli.result\",\"version\":1,\"command\":{},\"outcome\":{},\"diagnostics\":[{}],\"result\":{result}}}\n",
        quoted(command),
        quoted(if diagnostic.is_some() { "error" } else { "ok" }),
        diagnostic.unwrap_or("")
    )
}

pub(super) fn path_label(root: &Path, path: &Path) -> Option<String> {
    // Check the entire identity before removing prefixes; never lossy-encode it.
    path.to_str()?;
    if let Ok(relative) = path.strip_prefix("<bundled>/std") {
        return Some(format!("std://{}", slash_path(relative)?));
    }
    if let Ok(relative) = path.strip_prefix(root) {
        return if relative.as_os_str().is_empty() {
            Some(".".into())
        } else {
            slash_path(relative)
        };
    }
    // A selected source root may be below its owning qrate manifest. Only
    // that ancestor filename can escape the source root, without host labels.
    let manifest = path.file_name()?.to_str()?;
    if matches!(manifest, "Qlirgo.toml" | "Qargo.toml") {
        let relative = root.strip_prefix(path.parent()?).ok()?;
        return Some(format!(
            "{}{manifest}",
            "../".repeat(relative.components().count())
        ));
    }
    None
}

fn slash_path(path: &Path) -> Option<String> {
    path.components()
        .map(|component| component.as_os_str().to_str())
        .collect::<Option<Vec<_>>>()
        .map(|parts| parts.join("/"))
}

fn location_json(root: &Path, location: &SourceLocation) -> Option<String> {
    Some(format!(
        "{{\"path\":{},\"start\":{},\"end\":{},\"line\":{},\"column\":{}}}",
        quoted(&path_label(root, &location.path)?),
        location.span.start,
        location.span.end,
        location.line,
        location.column
    ))
}

pub(super) fn diagnostic_json(root: &Path, diagnostic: &Diagnostic) -> String {
    located_diagnostic_json(root, diagnostic, "error", None)
}

// Native setup/transport errors are host configuration failures in the closed
// v1 CLI vocabulary. Internal library codes do not extend that wire contract.
fn v1_code(code: &str) -> &str {
    match code {
        "io" | "kernel" => "project",
        _ => code,
    }
}

fn counterexample_json(
    counterexample: Option<&qleisli::contract::EquationCounterexample>,
) -> String {
    counterexample.map_or_else(String::new, |counterexample| {
        format!(
            ",\"counterexample\":{{\"input_column\":{},\"output_row\":{}}}",
            counterexample.input_column, counterexample.output_row,
        )
    })
}

pub(super) fn boundary_json(boundary: Option<DiagnosticBoundary>) -> String {
    match boundary {
        Some(DiagnosticBoundary::QuantumOwnership(ownership)) => {
            let applies_to = if ownership == QuantumOwnershipBoundary::UnresolvedDisposal {
                "if_live_quantum_owner"
            } else {
                "live_quantum_owner"
            };
            format!(
                ",\"ownership_boundary\":{{\"boundary\":\"affine_to_linear\",\"reason\":{},\"applies_to\":{}}}",
                quoted(ownership.reason()),
                quoted(applies_to),
            )
        }
        Some(DiagnosticBoundary::ControlFlow(control)) => format!(
            ",\"control_flow_boundary\":{{\"boundary\":\"classical_quantum_control\",\"reason\":{}}}",
            quoted(control.reason()),
        ),
        None => String::new(),
    }
}

pub(super) fn located_diagnostic_json(
    root: &Path,
    diagnostic: &Diagnostic,
    severity: &str,
    declaration: Option<&SourceLocation>,
) -> String {
    let primary = diagnostic
        .primary
        .as_ref()
        .and_then(|p| location_json(root, p));
    let code = if diagnostic.primary.is_some() && primary.is_none() {
        "project"
    } else {
        diagnostic.code
    };
    let related = declaration
        .and_then(|location| location_json(root, location))
        .map(|location| {
            format!(
                "{{\"message\":{},\"location\":{location}}}",
                quoted(super::source_commands::related_message(code)),
            )
        });
    format!(
        "{{\"code\":{},\"severity\":{},\"message\":{},\"primary\":{},\"related\":[{}]{}{}}}",
        quoted(v1_code(code)),
        quoted(severity),
        quoted(&diagnostic.message),
        primary.as_deref().unwrap_or("null"),
        related.as_deref().unwrap_or(""),
        counterexample_json(diagnostic.counterexample.as_deref()),
        boundary_json(diagnostic.boundary),
    )
}

fn artifact_diagnostic_with_counterexample_json(
    code: &str,
    message: &str,
    pointer: &str,
    counterexample: Option<&qleisli::contract::EquationCounterexample>,
) -> String {
    format!(
        "{{\"code\":{},\"severity\":\"error\",\"message\":{},\"primary\":null,\"related\":[{{\"message\":{},\"location\":null}}]{}}}",
        quoted(v1_code(code)),
        quoted(message),
        quoted(&format!("json_pointer: {pointer}")),
        counterexample_json(counterexample),
    )
}

pub(super) fn artifact_diagnostic_json(code: &str, message: &str, pointer: &str) -> String {
    artifact_diagnostic_with_counterexample_json(code, message, pointer, None)
}

pub(super) fn artifact_error_json(error: &qleisli::interchange::Error) -> String {
    artifact_diagnostic_with_counterexample_json(
        error.code,
        &error.message,
        &error.json_pointer,
        error.counterexample.as_deref(),
    )
}

pub(super) fn distribution_json(
    distribution: std::collections::BTreeMap<Vec<bool>, f64>,
) -> Result<String, Diagnostic> {
    let mut output = String::from("{\"distribution\":[");
    for (index, (bits, probability)) in distribution.into_iter().enumerate() {
        // Transport finite reference output without silently normalizing a broken
        // distribution. Only endpoint roundoff within the specified 2^-40 is clamped.
        const TOLERANCE: f64 = 1.0 / ((1_u64 << 40) as f64);
        if !probability.is_finite() || !(-TOLERANCE..=1.0 + TOLERANCE).contains(&probability) {
            return Err(failure(
                "numerical",
                "reference probability is not finite and within [0,1]",
            ));
        }
        let probability = probability.clamp(0.0, 1.0);
        if index != 0 {
            output.push(',');
        }
        output.push_str("{\"bits\":[");
        for (index, bit) in bits.into_iter().enumerate() {
            if index != 0 {
                output.push(',');
            }
            output.push_str(if bit { "true" } else { "false" });
        }
        write!(output, "],\"probability\":{probability}}}").unwrap();
    }
    output.push_str("]}");
    Ok(output)
}

/// Keep each transport's existing whitespace as well as its sample fields.
pub(super) fn samples_json(
    samples: &[Sample],
    seed: u64,
    total: u64,
    bit_separator: &str,
) -> String {
    let mut result = format!("{{\"rng\":\"splitmix64-v1\",\"seed\":\"{seed}\",\"shots\":[");
    for (index, sample) in samples.iter().enumerate() {
        if index > 0 {
            result.push(',');
        }
        result.push_str("{\"bits\":[");
        for (i, bit) in sample.bits.iter().enumerate() {
            if i > 0 {
                result.push_str(bit_separator);
            }
            result.push_str(if *bit { "true" } else { "false" });
        }
        write!(result, "],\"execution_steps\":{}}}", sample.execution_steps).unwrap();
    }
    write!(result, "],\"execution_steps\":{total}}}").unwrap();
    result
}

pub(super) fn with_coefficient_paradigm(
    mut result: String,
    paradigm: Option<qleisli::interchange::native::CoefficientParadigm>,
) -> String {
    result.pop();
    result.push_str(&super::check_report::coefficient_json(paradigm));
    result.push('}');
    result
}

pub(super) fn render(outcome: Outcome, work: Option<&qleisli::frontend::work::Report>) -> ExitCode {
    let Outcome {
        root,
        command,
        warnings,
        result,
        ..
    } = outcome;
    let mut artifact_pointer = None;
    let mut declaration = None;
    let result = match result {
        Ok(Success::Checked(report)) => super::check_report::project_json(&report),
        Ok(Success::Distribution {
            probabilities,
            coefficient_paradigm,
            ..
        }) => distribution_json(probabilities)
            .map(|result| with_coefficient_paradigm(result, coefficient_paradigm)),
        Ok(Success::Samples {
            shots,
            seed,
            execution_steps,
            coefficient_paradigm,
        }) => Ok(with_coefficient_paradigm(
            samples_json(&shots, seed, execution_steps, ","),
            coefficient_paradigm,
        )),
        Ok(Success::Artifact(super::artifacts::Success::Emitted(path, report))) => {
            report.json(Some(&path))
        }
        Ok(Success::Artifact(super::artifacts::Success::Checked(report))) => report.json(None),
        Ok(Success::Documentation(_)) => Err(failure("usage", super::options::USAGE)),
        Err(Failure::Source(error)) => {
            declaration = error.declaration;
            Err(error.diagnostic)
        }
        Err(Failure::Simulation(error)) => Err(error),
        Err(Failure::Artifact(error)) => {
            artifact_pointer = Some(error.json_pointer);
            let mut diagnostic = failure(error.code, error.message);
            diagnostic.counterexample = error.counterexample;
            Err(diagnostic)
        }
    };
    let warnings = warnings
        .iter()
        .map(|warning| located_diagnostic_json(&root, warning, "warning", None))
        .collect::<Vec<_>>()
        .join(",");
    let (mut document, status) = match result {
        Ok(result) => {
            let document = format!(
                "{{\"format\":\"qleisli.result\",\"version\":1,\"command\":{},\"outcome\":\"ok\",\"diagnostics\":[{warnings}],\"result\":{result}}}\n",
                quoted(&command)
            );
            (document, ExitCode::SUCCESS)
        }
        Err(error) => {
            let status = if error.code == "usage" { 2 } else { 1 };
            let mut diagnostic = match artifact_pointer {
                None => located_diagnostic_json(&root, &error, "error", declaration.as_deref()),
                Some(pointer) => artifact_diagnostic_with_counterexample_json(
                    error.code,
                    &error.message,
                    &pointer,
                    error.counterexample.as_deref(),
                ),
            };
            if !warnings.is_empty() {
                diagnostic.push(',');
                diagnostic.push_str(&warnings);
            }
            (
                envelope(&command, Some(&diagnostic), "null"),
                ExitCode::from(status),
            )
        }
    };
    if let Some(work) = work {
        work.append_json(&mut document, status == ExitCode::SUCCESS);
    }
    match std::io::stdout().lock().write_all(document.as_bytes()) {
        Ok(()) => status,
        Err(error) => {
            super::print_diagnostic(format_args!("could not write JSON result: {error}"));
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use qleisli::frontend::ast::Span;

    #[test]
    fn json_escaping_covers_controls_quotes_backslashes_and_unicode() {
        assert_eq!(
            quoted("\"\\\n\r\t\0日本語🦀"),
            "\"\\\"\\\\\\u000a\\u000d\\u0009\\u0000日本語🦀\""
        );
        for byte in 0..32 {
            assert_eq!(
                quoted(&char::from(byte).to_string()),
                format!("\"\\u{byte:04x}\"")
            );
        }
    }

    #[test]
    fn bundled_and_local_locations_have_portable_identities() {
        let mut location = SourceLocation {
            path: PathBuf::from("<bundled>/std/basis.qli"),
            span: Span { start: 3, end: 5 },
            line: 2,
            column: 1,
        };
        assert_eq!(
            location_json(Path::new("/project"), &location).unwrap(),
            "{\"path\":\"std://basis.qli\",\"start\":3,\"end\":5,\"line\":2,\"column\":1}"
        );
        location.path = PathBuf::from("/project/nested/code.qli");
        assert_eq!(
            path_label(Path::new("/project"), &location.path).unwrap(),
            "nested/code.qli"
        );
    }

    #[test]
    fn invalid_probabilities_fail_before_a_success_document_is_written() {
        for probability in [f64::NAN, f64::INFINITY, -0.01, 1.01] {
            let error = distribution_json([(vec![], probability)].into()).unwrap_err();
            assert_eq!(error.code, "numerical");
            assert!(error.primary.is_none());
        }
        assert_eq!(
            distribution_json([(vec![], 1.0 + f64::EPSILON)].into()).unwrap(),
            "{\"distribution\":[{\"bits\":[],\"probability\":1}]}"
        );
    }
}
