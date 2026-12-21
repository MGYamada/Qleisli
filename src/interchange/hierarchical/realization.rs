//! Exact realization of a live pure hierarchy by a canonical OpenQASM gate.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use std::path::{Path, PathBuf};

use super::equivalence::{comparison_side, pair_frame};
use super::{Kernel, NativeChecked};
use crate::contract::DEFAULT_EXACT_WORK;
use crate::interchange::engineering_openqasm::GateCounts;
use crate::interchange::engineering_openqasm_gate::{MAX_GATES, MAX_TARGET_BYTES, TARGET_PROFILE};
use crate::interchange::native::CoefficientParadigm;
use crate::interchange::native_context::{self, Mode, Reply};
use crate::interchange::native_packet::{self, View};
use crate::interchange::process::{Rejection, TransportLimits};
use crate::interchange::{Error, Result};

/// The original pure hierarchy and one exact target artifact under a checked
/// literal resource allowance. Counts apply to these exact target bytes.
#[derive(Debug)]
pub struct CheckedOpenQasmGateRealization<'a> {
    source: &'a NativeChecked,
    target: &'a [u8],
    paradigm: CoefficientParadigm,
    limits: GateCounts,
    counts: GateCounts,
    wires: usize,
    checker: PathBuf,
    exact_work: usize,
}

impl<'a> CheckedOpenQasmGateRealization<'a> {
    pub fn source(&self) -> &'a NativeChecked {
        self.source
    }

    pub fn target(&self) -> &'a [u8] {
        self.target
    }

    pub fn paradigm(&self) -> CoefficientParadigm {
        self.paradigm
    }

    pub fn target_profile(&self) -> &'static str {
        TARGET_PROFILE
    }

    pub fn limits(&self) -> GateCounts {
        self.limits
    }

    pub fn counts(&self) -> GateCounts {
        self.counts
    }

    pub fn wires(&self) -> usize {
        self.wires
    }

    pub fn checker(&self) -> &Path {
        &self.checker
    }

    pub fn exact_work(&self) -> usize {
        self.exact_work
    }
}

impl Kernel {
    /// Check the original pure composition and its retained view, the exact
    /// ordered gate action, and the literal gate and T/TDG limits in Lean.
    pub fn check_openqasm_gate_realization_native<'a>(
        &self,
        source: &'a NativeChecked,
        target: &'a [u8],
        limits: GateCounts,
    ) -> Result<CheckedOpenQasmGateRealization<'a>> {
        if source.edition() != self.edition {
            return Err(Error::new(
                "edition",
                "realization requires the original edition",
            ));
        }
        let paradigm = source.coefficient_paradigm().ok_or_else(|| {
            Error::new(
                "coefficient_domain",
                "realization requires an explicit coefficient domain",
            )
        })?;
        if target.len() > MAX_TARGET_BYTES || limits.gates > MAX_GATES || limits.t_gates > MAX_GATES
        {
            return Err(Error::limit(
                "canonical OpenQASM gate realization exceeds profile limits",
            ));
        }
        let (payload, graph) = comparison_side(source)?;
        let mut header = *b"QHT1\0\0\0\0\0\0\0\0\0\0\0\0";
        header[4] = paradigm.wire_tag();
        header[8..12].copy_from_slice(&(limits.gates as u32).to_le_bytes());
        header[12..16].copy_from_slice(&(limits.t_gates as u32).to_le_bytes());
        let original = pair_frame(&header, &payload, target)?;
        let (packet, scope) = native_packet::encode(
            self.edition,
            &original,
            Some(View {
                graph: &graph,
                caller: None,
            }),
        )?;
        let checker = std::fs::canonicalize(&self.executable).map_err(|error| {
            Error::new("io", format!("cannot start Lean native checker: {error}"))
        })?;
        let mode = Mode::HierarchyOpenQasm;
        let (exact_work, wires, counts) = TransportLimits::HIERARCHY_REQUEST.invoke_decision(
            &checker,
            packet,
            mode.argument(),
            |reply| match native_context::parse(reply, self.edition, mode, scope)? {
                Reply::Rejected(code) => Ok(Err(Rejection::unlocated(Error::new(
                    if code == "version" { "kernel" } else { code },
                    "Lean rejected the exact OpenQASM gate realization",
                )))),
                Reply::Checked { payload, .. } => parse_counts(&payload, paradigm, limits).map(Ok),
            },
        )?;
        Ok(CheckedOpenQasmGateRealization {
            source,
            target,
            paradigm,
            limits,
            counts,
            wires,
            checker,
            exact_work,
        })
    }
}

fn parse_counts(
    fields: &[&str],
    paradigm: CoefficientParadigm,
    limits: GateCounts,
) -> Result<(usize, usize, GateCounts)> {
    let invalid = || Error::format("invalid native OpenQASM gate realization response");
    let [domain, profile, work, wires, gates, t_gates] = fields else {
        return Err(invalid());
    };
    if *domain != paradigm.as_str() || *profile != TARGET_PROFILE {
        return Err(invalid());
    }
    let count = |text: &str, maximum| {
        text.parse::<usize>()
            .ok()
            .filter(|n| *n <= maximum && n.to_string() == text)
            .ok_or_else(invalid)
    };
    let work = count(work, DEFAULT_EXACT_WORK)?;
    let wires = count(wires, 2)?;
    let gates = count(gates, limits.gates)?;
    let t_gates = count(t_gates, gates.min(limits.t_gates))?;
    if wires == 0 {
        return Err(invalid());
    }
    Ok((work, wires, GateCounts { gates, t_gates }))
}

#[cfg(test)]
mod tests;
