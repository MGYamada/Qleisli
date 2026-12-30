//! Shared entry points for the product and standalone analysis executables.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    CheckedSubject, Error, SubjectIdentity, hierarchy,
    measurement::{Measurement, Metrics, Mode},
    qcp, suite,
    target::Model,
};
use crate::frontend::{
    compile,
    diagnostic::{Diagnostic, SourceLocation},
    project::{Project, ProjectEdition, QrateSource, RootCommand, SourcePolicy},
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
    Debug,
    Test,
    Profile,
}

impl Tool {
    fn name(self) -> &'static str {
        match self {
            Self::Debug => "qdb",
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
            Tool::Debug=>super::debug::usage().into(),
            Tool::Test => [
                "Usage: qlt <source-root> [--doc] [--qrate] [--format=json] [--work]",
                checker,
                "\n       qleisli test <source-root> [options]\nRun exact, numerical and cost assertions under tests/**/*.qlt or --doc examples in local source.\nWith --qrate, pass the directory declaring [source].root and [tests].root.",
            ].concat(),
            Tool::Profile => [
                "Usage: qcp <source-root> --entry=MODULE::FUNCTION [--nat=NAME=N]... [--paradigm=R_3|R_infty] [--lifetimes | --target=clifford-t | --target=clifford-t-line] [--format=json] [--work]",
                checker,
                "\n       qleisli profile <source-root> --entry=MODULE::FUNCTION [options]\nCount logical operations in a checked hierarchy or finite Raw implementation. The default coefficient domain is R_3. Use --lifetimes for bounded Raw workspace scheduling.",
            ].concat(),
        }
    }
}

pub(super) struct Failure(pub &'static str, pub String);

impl Failure {
    pub(super) fn locate_scalar(
        self,
        root: &Path,
        site: impl FnOnce() -> Option<SourceLocation>,
    ) -> Self {
        if self.0 == "unsupported" && self.1 == qcp::SCALAR_ACTION {
            if let Some(location) = site() {
                return Self("unsupported", format!("global_phase_eighth: {}", self.1))
                    .located(root, Some(&location));
            }
        }
        self
    }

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

    pub(super) fn selection(
        error: compile::Error,
        program: &compile::ParsedProgram,
        project: &Project,
        entry: &str,
        claim: Option<&str>,
    ) -> Self {
        let hint = entry
            .rsplit_once("::")
            .filter(|(module, _)| error.code() == "module" && project.module(module).is_none())
            .and_then(|(module, _)| {
                project.qrate_directory_hint(module, RootCommand::Entry { entry, claim })
            });
        let mut failure = Self::source(error, program, &project.root);
        if let Some(hint) = hint {
            failure.1.push_str(&hint);
        }
        failure
    }

    pub(super) fn load(mut diagnostic: Diagnostic, root: &Path) -> Self {
        let primary = diagnostic.primary.take();
        // The loader records absolute paths, including for relative CLI roots.
        let resolved = root.canonicalize().ok();
        Self::from(diagnostic).located(resolved.as_deref().unwrap_or(root), primary.as_ref())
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

pub(super) fn rerun_tests(args: &[OsString]) -> Result<Report, Failure> {
    execute(args, Tool::Test)
}

fn execute(args: &[OsString], tool: Tool) -> Result<Report, Failure> {
    if matches!(tool, Tool::Debug) {
        return super::debug::execute(args);
    }
    let mut mode = Mode::Logical;
    let usage = || Failure("usage", tool.usage());
    let mut root = None;
    let mut checker = None;
    let mut entry = None;
    let mut paradigm = None;
    let mut naturals = BTreeMap::new();
    let mut qrate = false;
    let mut doc = false;
    let mut work = false;
    let mut json = false;
    for arg in args {
        let arg = arg.to_str().ok_or_else(usage)?;
        if arg == "--format=json" && !json {
            json = true;
        } else if arg == "--work" && !work {
            work = true;
        } else if matches!(tool, Tool::Profile)
            && mode == Mode::Logical
            && (arg == "--lifetimes" || arg.starts_with("--target="))
        {
            mode = match arg {
                "--lifetimes" => Mode::Lifetimes,
                "--target=clifford-t" => Mode::Target(Model::Full),
                "--target=clifford-t-line" => Mode::Target(Model::Line),
                _ => return Err(usage()),
            };
        } else if arg == "--doc" && matches!(tool, Tool::Test) && !doc {
            doc = true;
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
    if let Some(entry) = entry {
        crate::frontend::work::begin(
            "qcp",
            entry,
            match mode {
                Mode::Lifetimes => qcp::LIFETIME_PROFILE,
                Mode::Target(_) => mode.name(),
                Mode::Logical => "hierarchy-logical-v1",
            },
            "entry",
        );
    }
    let (project, tests) = match tool {
        Tool::Debug => unreachable!(),
        Tool::Test if doc => {
            let policy = SourcePolicy::default();
            if qrate {
                QrateSource::select(&root).and_then(|s| s.load_with_policy(policy))
            } else {
                Project::load_with_policy(&root, policy)
            }
            .map(|p| (p, BTreeMap::new()))
        }
        Tool::Test if qrate => QrateSource::load_with_tests(&root),
        Tool::Test => Project::load_with_tests(&root),
        Tool::Profile => Project::load_detailed_with_policy(&root, SourcePolicy::default())
            .map_err(|e| {
                e.into_diagnostic_for(RootCommand::Entry {
                    entry: entry.unwrap_or_default(),
                    claim: None,
                })
            })
            .map(|p| (p, BTreeMap::new())),
    }
    .map_err(|diagnostic| Failure::load(diagnostic, &root))?;
    let program = compile::ParsedProgram::from_project(&project)?.for_entry_checks();
    match tool {
        Tool::Debug => unreachable!(),
        Tool::Test => {
            let base = match &project.edition_context {
                ProjectEdition::Files { selected, .. } if qrate => {
                    selected.path().parent().unwrap_or(&project.root)
                }
                _ => &project.root,
            };
            let inputs = super::test_language::discover(tests, &project, base, doc)?;
            suite::run(&inputs, &program, &project, base, checker.as_deref()).map_err(
                |mut failure| {
                    if !qrate && !doc && matches!(failure.0, "malformed_test" | "no_tests") {
                        if let Some(hint) = qrate_test_hint(&project) {
                            failure.1.push_str(&hint);
                        }
                    }
                    failure
                },
            )
        }
        Tool::Profile => {
            let entry = entry.ok_or_else(usage)?;
            let path = Kernel::select_executable(checker.as_deref())?;
            let paradigm = paradigm.unwrap_or(CoefficientParadigm::R3);
            profile_entry(&program, &project, entry, naturals, &path, paradigm, mode)
                .map(Measurement::into_report)
        }
    }
}

pub(super) fn profile_entry(
    program: &compile::ParsedProgram,
    project: &Project,
    entry: &str,
    naturals: BTreeMap<String, u32>,
    path: &Path,
    paradigm: CoefficientParadigm,
    mode: Mode,
) -> Result<Measurement, Failure> {
    let lifetimes = mode == Mode::Lifetimes;
    let target = match mode {
        Mode::Target(model) => Some(model),
        _ => None,
    };
    if lifetimes && paradigm == CoefficientParadigm::RInfinity {
        return Err(Error::Unsupported("workspace analysis requires R_3").into());
    }
    // Choose one representation from source facts before checking it.
    // Never retry an unsuccessful native decision with another profile.
    let runtime = lifetimes || program.has_computed_scope(entry);
    let selection = if runtime {
        program.instantiate_runtime_with_types(entry, BTreeMap::new(), naturals, BTreeMap::new())
    } else {
        program.instantiate(entry, naturals, BTreeMap::new())
    };
    let diagnostic = |e| Failure::source(e, program, &project.root);
    selection
        .map_err(|e| Failure::selection(e, program, project, entry, None))
        .and_then(|selection| {
            if !runtime {
                let source = selection
                    .elaborate_with_sparse_phases()
                    .map_err(diagnostic)?;
                if !source
                    .definitions()
                    .iter()
                    .flat_map(|d| d.steps())
                    .any(compile::SourceStep::requires_finite_table)
                {
                    return hierarchy::profile(&source, path, &project.root, paradigm, target);
                }
            }
            if mode == Mode::Logical {
                crate::frontend::work::profile(qcp::FINITE_PROFILE);
            }
            let kernel = Kernel::new(path, program.edition()).with_coefficient_paradigm(paradigm);
            let mut report = finite_profile(&selection, &kernel, &project.root, lifetimes)?;
            if let Some(model) = target {
                report.target = Some((
                    model,
                    Err(Failure(
                        "unsupported",
                        "no Clifford+T mapping for finite logical actions".into(),
                    )),
                ));
            }
            Ok(report)
        })
        .map_err(|mut failure| {
            if failure.0 == "unsupported" {
                // The transport hint belongs to commands with an IR selector.
                if let Some(message) = failure.1.strip_suffix("; select the Raw profile") {
                    failure.1 = message.to_owned();
                }
                if !lifetimes
                    && program
                        .public_function_effect(entry)
                        .is_some_and(|effect| effect != crate::ir::Effect::Unitary)
                    && !failure.1.contains("pure unitary")
                {
                    failure
                        .1
                        .push_str(". The default profile requires a pure unitary entry.");
                }
            }
            failure
        })
}

// Inspect only edition-validated, captured bytes. Do not discover a new manifest
// or implicitly change the selected source and test roots on failure.
fn qrate_test_hint(project: &Project) -> Option<String> {
    let ProjectEdition::Files { selected, .. } = &project.edition_context else {
        return None;
    };
    if selected.path().parent()? != project.root {
        return None;
    }
    let table: toml::Table = selected.source().parse().ok()?;
    let root = |name: &str| table.get(name)?.get("root")?.as_str();
    Some(format!(
        " This qrate declares source root {:?} and test root {:?}. From the qrate directory, run `qleisli test . --qrate`.",
        root("source")?,
        root("tests")?
    ))
}

fn finite_profile(
    selection: &compile::Instantiation,
    kernel: &Kernel,
    root: &Path,
    lifetimes: bool,
) -> Result<Measurement, Failure> {
    let entry = selection.entry();
    // The default profile requires the exported permission. Explicit
    // --lifetimes measures the actual body under its checked public bound.
    if !lifetimes
        && selection.program().public_function_effect(entry) != Some(crate::ir::Effect::Unitary)
    {
        return Err(Error::Unsupported("expected a pure unitary entry").into());
    }
    let compiled = selection
        .compile_runtime_with_kernel(kernel)
        .map_err(|mut diagnostic| {
            let primary = diagnostic.primary.take();
            Failure::from(diagnostic).located(root, primary.as_ref())
        })?;
    if let Some((module, span)) = &compiled.schedule_sites.flattened_workspace {
        let site = selection.program().source_location(module, *span);
        return Err(Failure(
            "unsupported",
            "circuit extraction hides workspace steps in this operation. No schedule is available."
                .into(),
        )
        .located(root, site.as_ref()));
    }
    let checked = compiled.program();
    let subject = CheckedSubject {
        identity: super::identify(
            selection,
            entry,
            checked.artifact(),
            checked.request(),
            checked.coefficient_paradigm(),
        )?,
        program: checked.clone(),
    };
    workspace_report(&subject, lifetimes).map_err(|failure| {
        failure.locate_scalar(root, || {
            let (module, span) = compiled.schedule_sites.scalar.as_ref()?;
            selection.program().source_location(module, *span)
        })
    })
}

fn workspace_report(subject: &CheckedSubject, lifetimes: bool) -> Result<Measurement, Failure> {
    let measure = if lifetimes {
        qcp::lifetimes
    } else {
        qcp::finite_logical
    };
    let result = measure(subject, subject.identity(), qcp::MAX_WORK)?;
    let m = result.result;
    let scope_form = |index: usize| match &subject.program.raw().operations[index] {
        crate::ir::RawOp::StructuralCompute { .. } => "structural_xor",
        crate::ir::RawOp::ComputeUseUncompute { .. } => "xor_table",
        _ => unreachable!("workspace lifetimes originate at compute operations"),
    };
    let intervals = m
        .lifetimes
        .iter()
        .map(|life| {
            Value::object([
                ("operation", Value::Number(life.operation as u64)),
                ("scope_form", string(scope_form(life.operation))),
                ("wire", Value::Number(life.wire.0 as u64)),
                ("slot", Value::Number(life.slot as u64)),
                ("first_layer", Value::Number(life.first_layer)),
                ("last_layer", Value::Number(life.last_layer)),
            ])
        })
        .collect();
    let domain = result.subject.coefficient_paradigm.ok_or_else(|| {
        Failure(
            "artifact_error",
            "missing finite coefficient paradigm".into(),
        )
    })?;
    let mut summary = format!(
        "{} ({})\ncoefficient paradigm: {}\nlogical width: {}\nlogical actions: {}\npeak live qubits: {}\npeak workspace: {}\ndependency depth: {}\nanalysis work: {}/{}\n",
        result.subject.entry,
        result.analysis_profile,
        domain.as_str(),
        m.data_width,
        m.logical_actions,
        m.peak_live,
        m.peak_workspace,
        m.dependency_depth,
        result.work_used,
        result.work_limit
    );
    for life in &m.lifetimes {
        use std::fmt::Write as _;
        writeln!(
            &mut summary,
            "wire {} in slot {} at layers {}..={} (operation {}, {})",
            life.wire.0,
            life.slot,
            life.first_layer,
            life.last_layer,
            life.operation,
            scope_form(life.operation)
        )
        .expect("string formatting");
    }
    let mut counts = Metrics::from([
        ("data_width", m.data_width as u64),
        ("peak_live", m.peak_live as u64),
        ("peak_workspace", m.peak_workspace as u64),
        ("dependency_depth", m.dependency_depth),
        ("logical_actions", m.logical_actions),
    ]);
    if !lifetimes {
        counts.insert("logical_width", m.data_width as u64);
    }
    let details = Value::object([
        ("lifetimes", Value::Array(intervals)),
        ("expected_depth", Value::Null),
        (
            "expected_depth_reason",
            string("no branch probability model"),
        ),
    ]);
    Ok(Measurement {
        subject: result.subject,
        profile: result.analysis_profile,
        counts,
        details,
        work_used: result.work_used,
        summary,
        target: None,
    })
}

/// Run experimental proof search on an independently checked hierarchy.
pub fn debug(args: &[OsString]) -> ExitCode {
    run(args, Tool::Debug)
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
    let (result, work) = crate::frontend::work::capture(
        !matches!(tool, Tool::Debug) && args.iter().any(|a| a == "--work"),
        || execute(args, tool),
    );
    let (status, code, summary, data) = match result {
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
            Ok(bytes) => {
                let mut document = String::from_utf8(bytes).expect("JSON is UTF-8");
                document.push('\n');
                if let Some(work) = work {
                    work.append_json(&mut document, code == 0);
                }
                out.write_all(document.as_bytes())
            }
            Err(e) => {
                eprintln!("report error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        if let Some(work) = work {
            work.print(code == 0);
        }
        out.write_all(summary.as_bytes())
    };
    if result.and_then(|()| out.flush()).is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}

pub use super::uncompute::uncompute;
