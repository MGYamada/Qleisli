//! Bounded observations on independently checked Raw and hierarchy artifacts.
//! Reports carry observations and cannot be used to admit a program.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use crate::AcceptedProgram;
use crate::contract::{DEFAULT_EXACT_WORK, exact::Budget};
use crate::digest::sha256;
use crate::edition::Edition;
use crate::frontend::{compile, diagnostic::Diagnostic, project::bundled_std};
use crate::interchange::{
    self,
    native::{CoefficientParadigm, Kernel},
};

pub mod commands;
#[path = "../qdb/src/debug.rs"]
mod debug;
mod hierarchy;
#[path = "../qcp/src/measurement.rs"]
mod measurement;
mod simulation;
mod straight;
mod suite;
#[path = "../qcp/src/target.rs"]
mod target;
#[path = "../qlt/src/language.rs"]
mod test_language;
mod uncompute;

#[path = "../qcp/src/logical.rs"]
pub mod qcp;
#[path = "../qlt/src/permutation.rs"]
pub mod qlt;

pub const DRAFT_REPORT_VERSION: u32 = 1;

/// Draft observation identity. Binary identity is unavailable from the current
/// native transport. This descriptor supports in-process matching, not caching
/// across compiler or verifier invocations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SubjectIdentity {
    pub edition: Edition,
    pub source_sha256: String,
    pub stdlib_sha256: String,
    pub entry: String,
    pub instance_sha256: String,
    pub artifact_sha256: String,
    pub native_request_sha256: Option<String>,
    pub compiler_release: &'static str,
    pub coefficient_paradigm: Option<CoefficientParadigm>,
}

#[derive(Debug)]
pub struct CheckedSubject {
    identity: SubjectIdentity,
    program: AcceptedProgram,
}

#[derive(Debug)]
pub enum Error {
    Source(Box<compile::Error>),
    Native(Box<interchange::Error>),
    BundledStd(Box<Diagnostic>),
    Unsupported(&'static str),
    InvalidReference(&'static str),
    StaleSubject,
    WorkLimit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Assurance {
    ExactComparison,
    StructuralMeasurement,
}

/// The v0.3.2 draft report shape. A persisted/public envelope is separate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observation<T> {
    pub draft_version: u32,
    pub subject: SubjectIdentity,
    pub tool_id: &'static str,
    pub analysis_profile: &'static str,
    pub assurance: Assurance,
    pub reference_sha256: Option<String>,
    pub work_limit: usize,
    pub work_used: usize,
    pub result: T,
}

impl CheckedSubject {
    /// Check a retained source selection through the ordinary finite Raw route,
    /// accepting the exact proposal and validating its retained source steps.
    pub fn compile(selection: &compile::Instantiation, kernel: &Kernel) -> Result<Self, Error> {
        if !selection.types().is_empty() || !selection.operations().is_empty() {
            return Err(Error::Unsupported(
                "the initial analysis profile supports closed Nat arguments",
            ));
        }
        let source_error = |error| Error::Source(Box::new(error));
        let source = selection.elaborate().map_err(source_error)?;
        let mut budget = Budget::new(DEFAULT_EXACT_WORK).for_entry_checks(selection.entry_only());
        let source = if source.has_function_contracts() {
            source
                .check_function_contracts(kernel, &mut budget)
                .map_err(source_error)?
        } else {
            source
        };
        let proposal = if source.has_operation_meanings() {
            source
                .check_operation_meanings(kernel, &mut budget)
                .map_err(source_error)?
                .lower_raw(kernel, &mut budget)
        } else {
            source.lower_raw_with_kernel(kernel, &mut budget)
        }
        .map_err(source_error)?;
        let program = kernel
            .accept(proposal.proposal())
            .map_err(|error| Error::Native(Box::new(error)))?;
        proposal
            .validate_source_steps(&program)
            .map_err(source_error)?;
        let entry = source.definitions()[source.root()].path();
        let identity = identify(
            selection,
            entry,
            program.artifact(),
            program.request(),
            program.coefficient_paradigm(),
        )?;
        Ok(Self { identity, program })
    }

    pub fn identity(&self) -> &SubjectIdentity {
        &self.identity
    }

    fn require(&self, expected: &SubjectIdentity) -> Result<(), Error> {
        if &self.identity != expected {
            return Err(Error::StaleSubject);
        }
        Ok(())
    }
}

/// Every byte string is prefixed with a big-endian 64-bit length.
struct Identity(Vec<u8>);

impl Identity {
    fn new(domain: &str) -> Self {
        let mut identity = Self(Vec::new());
        identity.add(domain.as_bytes());
        identity
    }

    fn add(&mut self, field: &[u8]) {
        self.0.extend((field.len() as u64).to_be_bytes());
        self.0.extend(field);
    }

    fn finish(self) -> String {
        sha256(&self.0)
    }
}

fn identify(
    selection: &compile::Instantiation,
    entry: &str,
    artifact: &[u8],
    request: Option<&[u8]>,
    paradigm: Option<CoefficientParadigm>,
) -> Result<SubjectIdentity, Error> {
    let parsed = selection.program();
    let standard = bundled_std().map_err(|error| Error::BundledStd(Box::new(error)))?;
    let mut stdlib = Identity::new("qleisli.analysis.stdlib.v1");
    stdlib.add(standard.manifest().as_bytes());
    let mut standard_modules = standard.modules().collect::<Vec<_>>();
    standard_modules.sort_unstable_by_key(|(name, _)| *name);
    for (name, text) in standard_modules {
        stdlib.add(name.as_bytes());
        stdlib.add(text.as_bytes());
    }
    let stdlib_sha256 = stdlib.finish();
    let mut sources = Identity::new("qleisli.analysis.explicit-modules.v1");
    sources.add(parsed.edition().as_str().as_bytes());
    for name in parsed
        .module_names()
        .filter(|name| !name.starts_with("std::"))
    {
        sources.add(name.as_bytes());
        let text = parsed.source(name).expect("captured module");
        sources.add(text.as_bytes());
        match parsed.module_manifest(name) {
            Some(manifest) => {
                sources.add(b"manifest");
                sources.add(manifest.source().as_bytes());
            }
            None => sources.add(b"explicit-edition"),
        }
    }
    let source_sha256 = sources.finish();
    let mut instance = Identity::new("qleisli.analysis.nat-instance.v1");
    instance.add(source_sha256.as_bytes());
    instance.add(stdlib_sha256.as_bytes());
    instance.add(entry.as_bytes());
    for (name, value) in selection.naturals() {
        instance.add(name.as_bytes());
        instance.add(&value.to_be_bytes());
    }
    Ok(SubjectIdentity {
        edition: parsed.edition(),
        source_sha256,
        stdlib_sha256,
        entry: entry.into(),
        instance_sha256: instance.finish(),
        artifact_sha256: sha256(artifact),
        native_request_sha256: request.map(sha256),
        compiler_release: standard.product_version(),
        coefficient_paradigm: paradigm,
    })
}
