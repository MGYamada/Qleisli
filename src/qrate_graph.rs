//! Ordinary checks for an immutable, closed graph of local qrates.
//!
//! A key identifies one selected logical qrate in this request. Independent
//! manifest checks bind direct aliases to those keys. Semantic instance IDs
//! include the resolved targets and module bodies. A separate request ID
//! binds every captured input, including storage labels and non-source files.
//! Only the ordinary checker can discharge a concrete verification request.
//! No graph report is an execution handle or a proof of source preservation.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::digest::{Sha256, sha256};
use super::edition::Edition;
use super::frontend::{
    ast::Span,
    compile::ProjectCheckReport,
    diagnostic::{Diagnostic, SourceLocation},
    lexer::{Token, TokenKind, lex},
    parser::parse_module,
    project::{ModuleOrigin, Project, SourceModule, bundled_std},
};
use super::interchange::native::Kernel;

mod binding;
mod modules;
mod variants;

pub const PROFILE: &str = "local-qrate-ordinary-2026-v1";
pub const PROTOCOL: &str = "QLV3";

/// The referring manifest selects its own path and optional exact version.
/// Paths are provenance only. The checker never opens one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    pub target: String,
    pub path: String,
    pub version: Option<String>,
}

pub struct Instance<'a> {
    pub version: &'a str,
    pub source_root: &'a str,
    /// Top-level file selected by the caller, including a custom root name.
    pub manifest_label: &'a str,
    /// Original manifest labels and all relative paths in the declared roots.
    pub files: &'a BTreeMap<String, Vec<u8>>,
    pub direct: BTreeMap<String, Edge>,
}

pub struct FrozenGraph<'a> {
    pub run: &'a str,
    /// Caller-observed linked image and acquisition route. The host is
    /// responsible for verifying these observations around the call.
    pub host_image: &'a str,
    pub route: &'a str,
    pub root: &'a str,
    pub instances: BTreeMap<&'a str, Instance<'a>>,
    pub frontend: &'a str,
    pub std_id: &'a str,
    /// Lowercase SHA-256 of the checker executable. Absent only for no sources.
    pub checker: Option<&'a str>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    pub instance_id: String,
    pub input_id: String,
    pub manifest_label: String,
    pub configuration_id: String,
    /// Canonical module name to original qrate-relative path.
    pub modules: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub run: String,
    pub host_image: String,
    pub route: String,
    pub root: String,
    pub instances: BTreeMap<String, Identity>,
    pub subject_id: String,
    pub request_id: String,
    pub frontend: String,
    pub std_id: String,
    pub checker: Option<String>,
}

#[derive(Debug)]
pub struct Failure {
    pub class: &'static str,
    pub message: String,
    pub primary: Option<Box<Location>>,
}

#[derive(Debug)]
pub struct Location {
    pub instance: String,
    pub module: String,
    pub source: SourceLocation,
}

impl Failure {
    fn new(class: &'static str, message: impl Into<String>) -> Self {
        Self {
            class,
            message: message.into(),
            primary: None,
        }
    }
    fn graph(message: impl Into<String>) -> Self {
        Self::new("invalid_graph", message)
    }
}

#[derive(Debug)]
pub struct GraphReport {
    binding: Binding,
    ordinary: Option<ProjectCheckReport>,
    origins: BTreeMap<String, String>,
}

impl GraphReport {
    pub fn binding(&self) -> &Binding {
        &self.binding
    }

    pub fn ordinary(&self) -> Option<&ProjectCheckReport> {
        self.ordinary.as_ref()
    }

    /// Observations of successful imports and qualified references.
    pub fn origins(&self) -> &BTreeMap<String, String> {
        &self.origins
    }
}

pub use binding::linked_std_id;

/// Check the exact request afresh. Only the checker itself is a live path.
/// An image digest binds observed bytes and does not authenticate a publisher.
pub fn check_graph(
    graph: &FrozenGraph<'_>,
    executable: Option<&Path>,
) -> Result<GraphReport, Failure> {
    check_graph_with_work(graph, executable).0
}

/// Observed source expansion for one whole graph, including partial results.
/// This is diagnostic metadata. It supplies no evidence or new allowance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphWork {
    /// Shared source-expansion ceiling in work units.
    pub limit: usize,
    /// Last successful cumulative debit, excluding a refused increment.
    pub used: usize,
    /// First uncharged increment when source expansion exceeded the ceiling.
    pub next_requested: Option<usize>,
    /// Each instance's declaration bodies, including calls nested in each root.
    pub by_instance: BTreeMap<String, usize>,
    /// Work charged to declaration bodies rooted in the bundled library.
    pub bundled: usize,
    /// Other charged work, such as checking shared evidence outside bodies.
    pub outside_bodies: usize,
}

impl GraphWork {
    fn read(
        report: &super::frontend::work::Report,
        binding: &Binding,
        modules: &modules::Collection<'_>,
    ) -> Option<Self> {
        let mut by_instance = binding
            .instances
            .keys()
            .map(|name| (name.clone(), 0usize))
            .collect::<BTreeMap<_, _>>();
        let mut bundled = 0;
        let (limit, used, next_requested) = report.project_expansion(|module, units| {
            if let Some(owner) = modules.instance(module) {
                if let Some(total) = by_instance.get_mut(owner) {
                    *total += units;
                }
            } else {
                bundled += units;
            }
        })?;
        let outside_bodies = used.checked_sub(bundled + by_instance.values().sum::<usize>())?;
        Some(Self {
            limit,
            used,
            next_requested,
            by_instance,
            bundled,
            outside_bodies,
        })
    }

    fn append_refusal(&self, failure: &mut Failure) {
        use std::fmt::Write;
        if self.next_requested.is_none() || failure.class != "limit" {
            return;
        }
        write!(failure.message,
            ". All reachable qrates share one source expansion allowance ({} of {} units used). Declaration body work by qrate",
            self.used, self.limit).unwrap();
        for (name, units) in &self.by_instance {
            write!(failure.message, " {name}={units}").unwrap();
        }
        write!(failure.message, ". Bundled bodies used {} units and work outside bodies used {}. A split saves work only if the new qrate is unreachable from the root",
            self.bundled, self.outside_bodies).unwrap();
    }
}

/// Run the same graph check once and expose the observed expansion on
/// success or refusal. No reading is available until the counter runs.
pub fn check_graph_with_work(
    graph: &FrozenGraph<'_>,
    executable: Option<&Path>,
) -> (Result<GraphReport, Failure>, Option<GraphWork>) {
    let mut work = None;
    let mut result = check_graph_inner(graph, executable, &mut work);
    if let (Err(failure), Some(observed)) = (&mut result, &work) {
        observed.append_refusal(failure);
    }
    (result, work)
}

fn check_graph_inner(
    graph: &FrozenGraph<'_>,
    executable: Option<&Path>,
    work: &mut Option<GraphWork>,
) -> Result<GraphReport, Failure> {
    let binding = graph.bind()?;
    let Some(expected) = graph.checker else {
        if executable.is_some() {
            return Err(Failure::graph("Unexpected checker for an empty graph"));
        }
        return Ok(GraphReport {
            binding,
            ordinary: None,
            origins: BTreeMap::new(),
        });
    };
    let selected = executable.ok_or_else(|| Failure::graph("Missing native checker"))?;
    let modules = modules::Collection::read(graph, &binding)?;
    let error = |e: std::io::Error| Failure::new("checker_identity", e.to_string());
    // The ordinary native layer records a canonical path for each decision.
    // Bind the same target for hashing, invocation and receipt comparison.
    let canonical = std::fs::canonicalize(selected).map_err(error)?;
    let executable = canonical.as_path();
    let verify = || -> Result<(), Failure> {
        use std::io::Read;
        if std::fs::canonicalize(selected).map_err(error)? != executable
            || !std::fs::metadata(executable).map_err(error)?.is_file()
        {
            return Err(Failure::new(
                "checker_identity",
                "Expected the selected checker file",
            ));
        }
        let mut file = std::fs::File::open(executable).map_err(error)?;
        if !file.metadata().map_err(error)?.is_file() {
            return Err(Failure::new("checker_identity", "Expected a checker file"));
        }
        let mut digest = Sha256::new();
        let mut bytes = vec![0; 65536];
        loop {
            let n = file.read(&mut bytes).map_err(error)?;
            if n == 0 {
                break;
            }
            digest.update(&bytes[..n]);
        }
        if digest.finish() != expected {
            return Err(Failure::new(
                "checker_identity",
                "Native checker image changed",
            ));
        }
        Ok(())
    };
    verify()?;
    let (checked, report) = super::frontend::work::capture(true, || {
        super::frontend::work::begin("graph", graph.root, PROFILE, "project");
        modules
            .project
            .check_report_with_kernel(&Kernel::new(executable, Edition::E2026))
    });
    verify()?;
    *work = report
        .as_ref()
        .and_then(|report| GraphWork::read(report, &binding, &modules));
    let ordinary = checked.map_err(|d| modules.diagnostic(d))?;
    let decisions = ordinary.native_decisions();
    if !decisions.complete()
        || decisions.decisions() == 0
        || decisions.checker_paths().any(|path| path != executable)
    {
        return Err(Failure::new(
            "native_decision",
            "Incomplete or mismatched native decisions",
        ));
    }
    let origins = modules.origins()?;
    Ok(GraphReport {
        binding,
        ordinary: Some(ordinary),
        origins,
    })
}
