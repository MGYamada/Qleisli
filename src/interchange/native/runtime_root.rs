//! Full runtime metadata receives the same fresh original-root and QDV gates.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::interchange::{execution_view::finite::runtime_root, native_packet::View};

#[cfg(test)]
mod tests;

impl Kernel {
    /// Check a complete mixed input/result request against every canonical
    /// classical input and every reconstructed quantum history. The retained
    /// request grants no source-preservation, inverse or controlled capability.
    pub fn check_runtime_root(&self, artifact: &[u8], request: &[u8]) -> Result<Checked> {
        let subject = self.subject(artifact, Some(request))?;
        let request = Arc::new(super::super::runtime_root::Request::decode(
            subject
                .request
                .as_deref()
                .expect("original runtime request"),
        )?);
        let mut budget = crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK);
        let decoded = Arc::new(super::super::decode_subject_with_runtime(
            &subject,
            &mut budget,
            None,
            None,
            None,
            Some(&request),
        )?);
        let (derived_effect, output_ports) = view::metadata(&decoded.programs[decoded.root])?;
        let prepared = Prepared {
            subject: Arc::clone(&subject),
            decoded,
            derived_effect,
            output_ports,
        };
        let graph = runtime_root::complete_bound(
            prepared.graph(),
            &request,
            subject.artifact(),
            subject
                .request
                .as_deref()
                .expect("original runtime request"),
        )?;
        let native = Self::submit_subject(
            subject,
            "--runtime-root-check",
            Some(View {
                graph: &graph,
                caller: None,
            }),
        )?;
        let mut checked = prepared.bind(native)?;
        checked.imported.program.retained_request = RetainedRequest::Runtime(request);
        Ok(checked)
    }
}
