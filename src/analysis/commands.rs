//! Shared entry points for the product and standalone analysis executables.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{Error, SubjectIdentity, hierarchy, suite};
use crate::frontend::{
    compile,
    diagnostic::{Diagnostic, SourceLocation},
    project::{Project, ProjectEdition, QrateSource, SourcePolicy},
};
use crate::interchange::{
    self,
    json::{self, Value},
    native::{CoefficientParadigm, Kernel},
};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

/// Run the bounded QLT suite with arguments following the command name.
pub fn test(args: &[OsString]) -> ExitCode {
    run(args, Tool::Test)
}

/// Run the checked logical QCP profiler with arguments following the command name.
pub fn profile(args: &[OsString]) -> ExitCode {
    run(args, Tool::Profile)
}

#[derive(Clone, Copy)]
enum Tool {
    Test,
    Profile,
}

impl Tool {
    fn name(self) -> &'static str {
        match self {
            Self::Test => "qlt",
            Self::Profile => "qcp",
        }
    }

    fn usage(self) -> String {
        let checker = if cfg!(feature = "packaged-kernel") {
            ""
        } else {
            " [--lean-kernel=PATH]"
        };
        match self {
            Tool::Test => [
                "Usage: qlt <source-root> [--qrate] [--format=json]",
                checker,
                "\n       qleisli test <source-root> [options]\nRun exact permutation and numerical probability assertions under tests/**/*.qlt.\nWith --qrate, pass the directory declaring [source].root and [tests].root.",
            ].concat(),
            Tool::Profile => [
                "Usage: qcp <source-root> --entry=MODULE::FUNCTION [--nat=NAME=N]... [--paradigm=R_3|R_infty] [--format=json]",
                checker,
                "\n       qleisli profile <source-root> --entry=MODULE::FUNCTION [options]\nCount operations in the checked logical hierarchy. The default coefficient domain is R_3.",
            ].concat(),
        }
    }
}

pub(super) struct Failure(pub &'static str, pub String);

impl Failure {
    // Use validated source coordinates and keep checkout paths out of reports.
    pub(super) fn located(mut self, root: &Path, source: Option<&SourceLocation>) -> Self {
        if let Some(location) = source.filter(|loc| loc.line != 0 && loc.column != 0) {
            let path = location.path.strip_prefix(root).unwrap_or(&location.path);
            if path.is_relative() {
                self.1 = format!(
                    "{}:{}:{}: {}",
                    path.display(),
                    location.line,
                    location.column,
                    self.1
                );
            }
        }
        self
    }

    pub(super) fn source(
        error: compile::Error,
        program: &compile::ParsedProgram,
        root: &Path,
    ) -> Self {
        let location = error
            .location()
            .cloned()
            .or_else(|| program.source_location(error.module()?, error.span()));
        let mut failure = Self::diagnostic(error.code(), error.message().to_owned());
        if failure.0 != error.code() && !failure.1.starts_with(&format!("{}: ", error.code())) {
            failure.1 = format!("{}: {}", error.code(), failure.1);
        }
        failure.located(root, location.as_ref())
    }

    fn diagnostic(code: &str, message: String) -> Self {
        Self(
            match code {
                "limit" => "work_limit",
                "unsupported" | "coefficient_domain" => "unsupported",
                "kernel" | "native" | "io" => "checker_error",
                _ => "source_error",
            },
            message,
        )
    }
}

impl From<compile::Error> for Failure {
    fn from(e: compile::Error) -> Self {
        Self::diagnostic(e.code(), e.to_string())
    }
}

impl From<Diagnostic> for Failure {
    fn from(d: Diagnostic) -> Self {
        let mut failure = Self::diagnostic(d.code, d.message);
        if failure.0 != d.code {
            failure.1 = format!("{}: {}", d.code, failure.1);
        }
        failure
    }
}

impl From<interchange::Error> for Failure {
    fn from(e: interchange::Error) -> Self {
        Self("checker_error", e.to_string())
    }
}

impl From<Error> for Failure {
    fn from(e: Error) -> Self {
        match e {
            Error::Source(e) => (*e).into(),
            Error::Native(e) => (*e).into(),
            Error::BundledStd(e) => Self("source_error", e.message),
            Error::Unsupported(s) => Self("unsupported", s.into()),
            Error::InvalidReference(s) => Self("invalid_reference", s.into()),
            Error::StaleSubject => Self("stale_subject", "subject identity changed".into()),
            Error::WorkLimit => Self("work_limit", "analysis work limit exhausted".into()),
        }
    }
}

pub(super) struct Report {
    pub ok: bool,
    pub summary: String,
    pub data: Value,
}

pub(super) fn string(s: impl Into<String>) -> Value {
    Value::String(s.into())
}

pub(super) fn identity(id: &SubjectIdentity) -> Value {
    Value::object([
        ("edition", string(id.edition.as_str())),
        ("compiler_release", string(id.compiler_release)),
        ("entry", string(&id.entry)),
        ("instance_sha256", string(&id.instance_sha256)),
        ("source_sha256", string(&id.source_sha256)),
        ("stdlib_sha256", string(&id.stdlib_sha256)),
        ("artifact_sha256", string(&id.artifact_sha256)),
        (
            "native_request_sha256",
            id.native_request_sha256
                .as_ref()
                .map_or(Value::Null, string),
        ),
        (
            "coefficient_paradigm",
            id.coefficient_paradigm
                .map_or(Value::Null, |p| string(p.as_str())),
        ),
    ])
}

fn execute(args: &[OsString], tool: Tool) -> Result<Report, Failure> {
    let usage = || Failure("usage", tool.usage());
    let mut root = None;
    let mut checker = None;
    let mut entry = None;
    let mut paradigm = None;
    let mut naturals = BTreeMap::new();
    let mut qrate = false;
    let mut json = false;
    for arg in args {
        let arg = arg.to_str().ok_or_else(usage)?;
        if arg == "--format=json" && !json {
            json = true;
        } else if arg == "--qrate" && matches!(tool, Tool::Test) && !qrate {
            qrate = true;
        } else if let Some(path) = arg
            .strip_prefix("--lean-kernel=")
            .filter(|p| !p.is_empty() && checker.is_none())
        {
            checker = Some(PathBuf::from(path));
        } else if let Some(path) = arg
            .strip_prefix("--entry=")
            .filter(|v| matches!(tool, Tool::Profile) && entry.is_none() && !v.is_empty())
        {
            entry = Some(path);
        } else if let Some(domain) = arg
            .strip_prefix("--paradigm=")
            .filter(|_| matches!(tool, Tool::Profile) && paradigm.is_none())
        {
            paradigm = Some(match domain {
                "R_3" => CoefficientParadigm::R3,
                "R_infty" | "R_infinity" => CoefficientParadigm::RInfinity,
                _ => return Err(usage()),
            });
        } else if let Some(pair) = arg
            .strip_prefix("--nat=")
            .filter(|_| matches!(tool, Tool::Profile))
        {
            let (name, n) = pair.split_once('=').ok_or_else(usage)?;
            if name.is_empty()
                || !n.bytes().all(|b| b.is_ascii_digit())
                || naturals
                    .insert(name.to_owned(), n.parse().map_err(|_| usage())?)
                    .is_some()
            {
                return Err(usage());
            }
        } else if !arg.starts_with('-') && !arg.is_empty() && root.is_none() {
            root = Some(PathBuf::from(arg));
        } else {
            return Err(usage());
        }
    }
    if matches!(tool, Tool::Profile) && entry.is_none() {
        return Err(usage());
    }
    let root = root.ok_or_else(usage)?;
    let (project, tests) = match tool {
        Tool::Test if qrate => QrateSource::load_with_tests(&root),
        Tool::Test => Project::load_with_tests(&root),
        Tool::Profile => {
            Project::load_with_policy(&root, SourcePolicy::default()).map(|p| (p, BTreeMap::new()))
        }
    }?;
    let program = compile::ParsedProgram::from_project(&project)?;
    match tool {
        Tool::Test => {
            let base = match &project.edition_context {
                ProjectEdition::Files { selected, .. } if qrate => {
                    selected.path().parent().unwrap_or(&project.root)
                }
                _ => &project.root,
            };
            suite::run(&tests, &program, base, checker.as_deref())
        }
        Tool::Profile => {
            let selection =
                program.instantiate(entry.ok_or_else(usage)?, naturals, BTreeMap::new())?;
            let path = Kernel::select_executable(checker.as_deref())?;
            hierarchy::profile(
                &selection,
                &path,
                &project.root,
                paradigm.unwrap_or(CoefficientParadigm::R3),
            )
        }
    }
}

fn run(args: &[OsString], tool: Tool) -> ExitCode {
    if args.is_empty() || (args.len() == 1 && args[0] == "--help") {
        println!("{}", tool.usage());
        return if args.is_empty() {
            ExitCode::from(2)
        } else {
            ExitCode::SUCCESS
        };
    }
    if args.len() == 1 && args[0] == "--version" {
        println!("{} {}", tool.name(), env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    let json_mode = args.iter().any(|a| a == "--format=json");
    let (status, code, summary, data) = match execute(args, tool) {
        Ok(r) => (
            if r.ok { "ok" } else { "failed" },
            u8::from(!r.ok),
            r.summary,
            r.data,
        ),
        Err(Failure(reason, message)) => {
            if !json_mode {
                eprintln!("{reason}: {message}");
            }
            (
                "error",
                if reason == "usage" { 2 } else { 1 },
                String::new(),
                Value::object([("code", string(reason)), ("message", string(message))]),
            )
        }
    };
    let mut out = io::stdout().lock();
    let result = if json_mode {
        let envelope = Value::object([
            ("tool", string(tool.name())),
            (
                "draft_version",
                Value::Number(super::DRAFT_REPORT_VERSION.into()),
            ),
            ("outcome", string(status)),
            ("result", data),
        ]);
        match json::encode(&envelope) {
            Ok(bytes) => out.write_all(&bytes).and_then(|()| out.write_all(b"\n")),
            Err(e) => {
                eprintln!("report error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        out.write_all(summary.as_bytes())
    };
    if result.and_then(|()| out.flush()).is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}
