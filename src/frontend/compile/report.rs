//! Read-only observations of source checks, with no acceptance authority.

use crate::interchange::native::NativeDecisionSummary;

/// Diagnostic metadata for a checked source collection. Concrete IR counts
/// exclude symbolic declarations and count each ordinary root once; generic
/// expansions are checked inside their enclosing roots. Native request counts
/// include individual contracts and do not assert whole-source preservation.
#[derive(Clone, Debug)]
pub struct ProjectCheckReport {
    entry_only: bool,
    native_decisions: NativeDecisionSummary,
    entry_request_checked: Option<bool>,
    entry_ordinary_result_checked: bool,
    entry_runtime_result_checked: bool,
    entry_source_body_scope: Option<&'static str>,
    concrete_local_roots: usize,
    concrete_bundled_roots: usize,
}

impl ProjectCheckReport {
    pub(super) fn new(
        result: super::ProjectResult,
        native_decisions: NativeDecisionSummary,
    ) -> Self {
        Self {
            entry_only: result.entry_only,
            entry_source_body_scope: result
                .entry
                .as_ref()
                .and_then(|entry| entry.source_body_scope()),
            entry_runtime_result_checked: result
                .entry
                .as_ref()
                .is_some_and(|entry| entry.runtime_result().is_some()),
            entry_ordinary_result_checked: result
                .entry
                .as_ref()
                .is_some_and(|entry| entry.ordinary_result().is_some()),
            entry_request_checked: result.entry.as_ref().map(|entry| entry.request().is_some()),
            concrete_local_roots: result.concrete_local_roots,
            concrete_bundled_roots: result.concrete_bundled_roots,
            native_decisions,
        }
    }

    /// Whether concrete checks were scoped to main and its dependencies.
    /// The original source judgment always covers the complete project.
    pub fn entry_only(&self) -> bool {
        self.entry_only
    }

    /// Actual successful decisions, including temporary contract checks and
    /// applicable bundled concrete functions. Paths are observed per invocation,
    /// not recanonicalized after checking and not binary identity attestations.
    pub fn native_decisions(&self) -> &NativeDecisionSummary {
        &self.native_decisions
    }

    /// Whether the entry's native decision checked a request. `None` denotes
    /// a library without an entry. Ordinary result metadata is a request too;
    /// this flag does not assert an independent external algorithm specification.
    /// Partial contracts do not set this.
    pub fn entry_request_checked(&self) -> Option<bool> {
        self.entry_request_checked
    }

    /// The native request checked the original declared result, storage order
    /// and all hidden histories. This is not an external algorithm specification.
    pub fn entry_ordinary_result_checked(&self) -> bool {
        self.entry_ordinary_result_checked
    }

    /// The original body profile checked by the entry's actual native decision.
    pub fn entry_source_body_scope(&self) -> Option<&'static str> {
        self.entry_source_body_scope
    }

    /// Full runtime types, actual storage and ordered quantum code spaces were
    /// checked for the original nongeneric interface. This is no body proof.
    pub fn entry_runtime_result_checked(&self) -> bool {
        self.entry_runtime_result_checked
    }

    pub fn concrete_local_roots(&self) -> usize {
        self.concrete_local_roots
    }

    pub fn concrete_bundled_roots(&self) -> usize {
        self.concrete_bundled_roots
    }
}
