//! CLI descriptions of completed checks, without adding acceptance authority.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use qleisli::frontend::compile::ProjectCheckReport;
use qleisli::frontend::diagnostic::Diagnostic;
use qleisli::interchange::native::NativeDecisionSummary;
use qleisli::interchange::verified_package_checker;

use super::json::quoted;

// Only the successful byte check in this process can name a bound checker.
// Use paths retained by the completed native decisions. Never resolve them
// again or infer a binding from a filename, environment or build flag.
fn identity_for(checker: &Path, verified: Option<&Path>) -> &'static str {
    if Some(checker) == verified {
        "package-bound-sha256-v1"
    } else {
        "unpinned"
    }
}

pub(super) fn checker_identity(checker: &Path) -> &'static str {
    identity_for(checker, verified_package_checker())
}

fn project_identity(native: &NativeDecisionSummary) -> &'static str {
    let mut paths = native.checker_paths();
    match paths.next() {
        Some(path) if paths.len() == 0 && native.complete() => checker_identity(path),
        _ => "unpinned",
    }
}

fn utf8_path(path: &Path) -> Result<&str, Diagnostic> {
    path.to_str().ok_or_else(|| Diagnostic {
        counterexample: None,
        boundary: None,
        code: "project",
        message: "canonical checker path is not valid UTF-8".into(),
        primary: None,
    })
}

fn path_text(path: &Path) -> String {
    match path.to_str() {
        Some(path) if !path.chars().any(char::is_control) => path.into(),
        _ => format!("{path:?}"),
    }
}

pub(super) fn coefficient_json(
    paradigm: Option<qleisli::interchange::native::CoefficientParadigm>,
) -> String {
    paradigm.map_or_else(String::new, |paradigm| {
        format!(",\"coefficient_paradigm\":{}", quoted(paradigm.as_str()))
    })
}

pub(super) fn project_json(report: &ProjectCheckReport) -> Result<String, Diagnostic> {
    let scope = if report.entry_only() {
        "main::main"
    } else {
        "project"
    };
    let native = report.native_decisions();
    let paths = native
        .checker_paths()
        .map(|path| utf8_path(path).map(quoted))
        .collect::<Result<Vec<_>, _>>()?
        .join(",");
    let entry_request = report.entry_request_checked();
    let source_body = scope_json(report.entry_source_body_scope());
    let coefficient = coefficient_json(native.coefficient_paradigm());
    Ok(format!(
        "{{\"checker_paths\":[{paths}],\"checker_identity\":\"{}\",\"native_decisions\":{{\"count\":{},\"requests_checked\":{},\"complete\":{}}},\"entry\":{{\"present\":{},\"request_checked\":{},\"ordinary_result_checked\":{},\"runtime_result_checked\":{}{source_body}}},\"concrete_ir_roots\":{{\"local\":{},\"bundled\":{}}},\"source_preservation_verified\":false{coefficient},\"source_scope\":\"project\",\"concrete_scope\":\"{scope}\"}}",
        project_identity(native),
        native.decisions(),
        native.requests_checked(),
        native.complete(),
        entry_request.is_some(),
        entry_request.map_or_else(|| "null".into(), |checked| checked.to_string()),
        report.entry_ordinary_result_checked(),
        report.entry_runtime_result_checked(),
        report.concrete_local_roots(),
        report.concrete_bundled_roots(),
    ))
}

pub(super) fn project_text(root: &Path, report: &ProjectCheckReport) -> String {
    let native = report.native_decisions();
    let mut text = format!("checked source: {}\n", path_text(root));
    text.push_str(if report.entry_only() {
        "source scope: project, concrete scope: main::main and dependencies\n"
    } else {
        "source scope: project, concrete scope: all project roots\n"
    });
    writeln!(
        text,
        "native checks: IR structure, ownership, interface, classical scope and decoded execution view; {} concrete local roots, {} bundled roots",
        report.concrete_local_roots(),
        report.concrete_bundled_roots(),
    )
    .unwrap();
    for path in native.checker_paths() {
        writeln!(text, "checker: {}", path_text(path)).unwrap();
    }
    writeln!(text, "checker identity: {}", project_identity(native)).unwrap();
    writeln!(
        text,
        "native decisions: {}; native requests checked: {}",
        native.decisions(),
        native.requests_checked(),
    )
    .unwrap();
    if let Some(paradigm) = native.coefficient_paradigm() {
        writeln!(text, "coefficient paradigm: {}", paradigm.as_str()).unwrap();
    }
    if !native.complete() {
        text.push_str(
            "native decision metadata truncated; counts and checker paths may be incomplete\n",
        );
    }
    match report.entry_request_checked() {
        Some(checked) => writeln!(text, "entry request checked: {checked}").unwrap(),
        None => text.push_str("entry: absent; entry request checked: not applicable\n"),
    }
    if report.entry_ordinary_result_checked() {
        text.push_str("entry ordinary result: original declared type, classical storage order and all hidden histories checked; no external algorithm specification\n");
    }
    if report.entry_runtime_result_checked() {
        text.push_str("entry runtime result: full original types, actual storage, ordered quantum code spaces and all hidden histories checked; no external algorithm specification\n");
    }
    if let Some(scope) = report.entry_source_body_scope() {
        writeln!(text, "entry source body checked: {scope}").unwrap();
    }
    text.push_str("source preservation: not proved\n");
    text
}

/// Metadata copied from the artifact's actual retained native receipt. It says
/// nothing about other native invocations made while compiling its source.
pub(super) struct ArtifactReport {
    checker: PathBuf,
    requested: bool,
    ordinary_result: bool,
    runtime_result: bool,
    source_body_scope: Option<&'static str>,
    coefficient_paradigm: Option<&'static str>,
}

fn scope_json(scope: Option<&str>) -> String {
    scope.map_or_else(String::new, |scope| {
        format!(",\"source_body_scope\":{}", quoted(scope))
    })
}

impl ArtifactReport {
    pub(super) fn new(program: &qleisli::AcceptedProgram) -> Self {
        let mut report = Self::from_checker(program.checker(), program.request().is_some());
        report.ordinary_result = program.ordinary_result().is_some();
        report.runtime_result = program.runtime_result().is_some();
        report.source_body_scope = program.source_body_scope();
        report.coefficient_paradigm = program
            .coefficient_paradigm()
            .map(|paradigm| paradigm.as_str());
        report
    }

    pub(super) fn from_checker(checker: &Path, requested: bool) -> Self {
        Self {
            checker: checker.to_owned(),
            requested,
            ordinary_result: false,
            runtime_result: false,
            source_body_scope: None,
            coefficient_paradigm: None,
        }
    }

    pub(super) fn validate_json(&self) -> Result<(), Diagnostic> {
        utf8_path(&self.checker).map(|_| ())
    }

    pub(super) fn json(&self, emitted: Option<&str>) -> Result<String, Diagnostic> {
        let path = emitted.map_or_else(String::new, |path| format!("\"path\":{},", quoted(path)));
        Ok(format!("{{{path}{}}}", self.json_fields()?))
    }

    pub(super) fn json_fields(&self) -> Result<String, Diagnostic> {
        let coefficients = self
            .coefficient_paradigm
            .map_or_else(String::new, |paradigm| {
                format!(",\"coefficient_paradigm\":{}", quoted(paradigm))
            });
        Ok(format!(
            "\"checker_path\":{},\"checker_identity\":\"{}\",\"request_checked\":{},\"ordinary_result_checked\":{},\"runtime_result_checked\":{},\"source_preservation_verified\":false{}{coefficients}",
            quoted(utf8_path(&self.checker)?),
            checker_identity(&self.checker),
            self.requested,
            self.ordinary_result,
            self.runtime_result,
            scope_json(self.source_body_scope),
        ))
    }

    pub(super) fn text(&self, emitted: Option<&str>) -> String {
        let mut text = match emitted {
            Some(path) => format!("emitted checked IR: {}\n", path_text(Path::new(path))),
            None => "checked IR\n".into(),
        };
        text.push_str("native checks: IR structure, ownership, interface, classical scope and decoded execution view\n");
        writeln!(text, "checker: {}", path_text(&self.checker)).unwrap();
        writeln!(
            text,
            "checker identity: {}",
            checker_identity(&self.checker)
        )
        .unwrap();
        writeln!(text, "artifact root request checked: {}", self.requested).unwrap();
        if self.ordinary_result {
            text.push_str("ordinary result: original declared type, classical storage order and all hidden histories checked; no external algorithm specification\n");
        }
        if self.runtime_result {
            text.push_str("runtime result: full original types, actual storage, ordered quantum code spaces and all hidden histories checked; no external algorithm specification\n");
        }
        if let Some(paradigm) = self.coefficient_paradigm {
            writeln!(text, "coefficient paradigm: {paradigm}").unwrap();
        }
        if let Some(scope) = self.source_body_scope {
            writeln!(text, "source body checked: {scope}").unwrap();
        }
        text.push_str("source preservation: not proved\n");
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_requires_both_observed_verification_and_the_same_checker() {
        let sibling = Path::new("/a/qleisli-kernel");
        assert_eq!(identity_for(sibling, None), "unpinned");
        assert_eq!(
            identity_for(Path::new("/b/qleisli-kernel"), Some(sibling)),
            "unpinned"
        );
        assert_eq!(
            identity_for(sibling, Some(sibling)),
            "package-bound-sha256-v1"
        );
    }

    #[test]
    fn text_path_controls_cannot_create_a_success_scope_line() {
        let path = Path::new("checker\nentry request checked: true");
        assert_eq!(path_text(path), "\"checker\\nentry request checked: true\"");
        assert_eq!(
            path_text(Path::new("/ordinary/checker")),
            "/ordinary/checker"
        );
    }

    #[test]
    fn emitted_path_cannot_inject_a_request_success_line() {
        let report = ArtifactReport {
            checker: PathBuf::from("/ordinary/checker"),
            requested: false,
            ordinary_result: false,
            runtime_result: false,
            source_body_scope: None,
            coefficient_paradigm: None,
        };
        let text = report.text(Some("artifact\nartifact root request checked: true\n.qirf"));
        assert!(text.contains("artifact\\nartifact root request checked: true\\n.qirf"));
        assert_eq!(
            text.lines()
                .filter(|line| line.starts_with("artifact root request checked:"))
                .collect::<Vec<_>>(),
            ["artifact root request checked: false"],
        );
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_checker_path_is_not_lossily_encoded_as_json() {
        use std::os::unix::ffi::OsStrExt;
        let checker = PathBuf::from(std::ffi::OsStr::from_bytes(b"/checker-\xff"));
        let report = ArtifactReport {
            checker: checker.clone(),
            requested: false,
            ordinary_result: false,
            runtime_result: false,
            source_body_scope: None,
            coefficient_paradigm: None,
        };
        assert_eq!(path_text(&checker), format!("{checker:?}"));
        assert_eq!(report.validate_json().unwrap_err().code, "project");
        assert!(report.json(None).is_err());
    }
}
