//! Bind the exact prepared allocations to the native QDV1 comparison.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::interchange::{
    execution_view::finite,
    native_packet::{Caller, View},
};

impl Prepared {
    pub(super) fn graph(&self) -> finite::Graph<'_> {
        finite::Graph {
            graph: &self.decoded,
            root: &self.decoded.programs[self.decoded.root],
            interface: self.decoded.interface.as_ref(),
            effect: self.derived_effect,
            outputs: &self.output_ports,
        }
    }

    pub(super) fn description(&self) -> Result<Vec<u8>> {
        let graph = self.graph();
        finite::graph(
            graph.graph,
            graph.root,
            graph.interface,
            graph.effect,
            graph.outputs,
        )
    }
}

impl Kernel {
    pub(super) fn check_against_finite_view(
        &self,
        original: &AcceptedProgram,
        artifact: &[u8],
    ) -> Result<Checked> {
        if !original.has_raw_execution_check() || original.edition() != self.edition() {
            return Err(Error::new(
                "decoded_view",
                "the original must retain an ordinary finite execution check for this edition",
            ));
        }
        let expected = original.execution_view_description()?;
        self.rechecking(original.native.context)?
            .check_bound_with_view(
                artifact,
                original.request(),
                original.native.mode(),
                Prepared::description,
                None,
                Some(&expected),
            )
    }

    pub(super) fn check_bound(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        mode: &str,
        describe: impl FnOnce(&Prepared) -> Result<Vec<u8>>,
        caller: Option<&Arc<Caller>>,
    ) -> Result<Checked> {
        self.check_bound_with_view(artifact, request, mode, describe, caller, None)
    }

    pub(super) fn check_bound_with_view(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        mode: &str,
        describe: impl FnOnce(&Prepared) -> Result<Vec<u8>>,
        caller: Option<&Arc<Caller>>,
        expected: Option<&[u8]>,
    ) -> Result<Checked> {
        self.check_bound_admission(artifact, request, mode, describe, caller, expected)
            .map_err(AdmissionFailure::into_diagnostic)
    }

    pub(super) fn check_bound_admission(
        &self,
        artifact: &[u8],
        request: Option<&[u8]>,
        mode: &str,
        describe: impl FnOnce(&Prepared) -> Result<Vec<u8>>,
        caller: Option<&Arc<Caller>>,
        expected: Option<&[u8]>,
    ) -> AdmissionResult<Checked> {
        let subject = self.subject(artifact, request)?;
        Self::check_subject_bound(subject, mode, describe, caller, expected)
    }

    pub(super) fn check_subject_bound(
        subject: Arc<Subject>,
        mode: &str,
        describe: impl FnOnce(&Prepared) -> Result<Vec<u8>>,
        caller: Option<&Arc<Caller>>,
        expected: Option<&[u8]>,
    ) -> AdmissionResult<Checked> {
        let prepared = Prepared::new(Arc::clone(&subject)).and_then(|prepared| {
            let graph = describe(&prepared)?;
            Ok((prepared, graph))
        });
        let (prepared, graph) = match prepared {
            Ok(value) => value,
            Err(error) => {
                // Preserve the original native rejection if both decoders fail.
                // Inspection success cannot expose the failed prepared value.
                Self::submit_subject_admission(subject, mode, None)?;
                return Err(error.into());
            }
        };
        let native = Self::submit_subject_admission(
            subject,
            mode,
            Some(View {
                graph: expected.unwrap_or(&graph),
                caller: caller.map(|origin| origin.parts()),
            }),
        )?;
        // The compared bytes must also describe the actual output allocations.
        if expected.is_some_and(|expected| expected != graph) {
            return Err(Error::new(
                "decoded_view",
                "the retained output does not match the Lean-checked execution view",
            )
            .into());
        }
        prepared
            .bind_with_caller(native, caller.cloned())
            .map_err(AdmissionFailure::from)
    }
}
