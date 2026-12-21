//! Bind a fresh native sparse comparison to two immutable hierarchy handles.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use std::path::{Path, PathBuf};

use super::{Kernel, NativeChecked, bridge};
use crate::interchange::native::CoefficientParadigm;
use crate::interchange::native_context::{self, Mode, Reply};
use crate::interchange::native_packet::{self, Scope, View};
use crate::interchange::process::{Rejection, TransportLimits};
use crate::interchange::{Error, Result};

/// Exact operator equality on the checked hierarchy interface. Comparing two
/// instruments also establishes identical zero preparation and ordered readout.
/// The handle retains both original execution contexts.
#[derive(Debug)]
pub struct CheckedHierarchyEquivalence<'a> {
    source: &'a NativeChecked,
    output: &'a NativeChecked,
    paradigm: CoefficientParadigm,
    checker: PathBuf,
    exact_work: usize,
}

impl<'a> CheckedHierarchyEquivalence<'a> {
    pub fn source(&self) -> &'a NativeChecked {
        self.source
    }

    pub fn output(&self) -> &'a NativeChecked {
        self.output
    }

    pub fn paradigm(&self) -> CoefficientParadigm {
        self.paradigm
    }

    /// Canonical path selected for the fresh comparison.
    pub fn checker(&self) -> &Path {
        &self.checker
    }

    /// Work used by the checker for both inputs and their comparison.
    pub fn exact_work(&self) -> usize {
        self.exact_work
    }
}

impl Kernel {
    /// Recheck the original requests and execution views in their shared
    /// coefficient domain. For instruments, also compare the ordered preparation
    /// and readout interfaces around the complete exact coherent operators.
    pub fn check_exact_equivalence_native<'a>(
        &self,
        source: &'a NativeChecked,
        output: &'a NativeChecked,
    ) -> Result<CheckedHierarchyEquivalence<'a>> {
        if source.edition() != self.edition || output.edition() != self.edition {
            return Err(Error::new(
                "edition",
                "hierarchy equivalence requires the same explicit edition",
            ));
        }
        let paradigm = source
            .coefficient_paradigm()
            .filter(|domain| output.coefficient_paradigm() == Some(*domain))
            .ok_or_else(|| {
                Error::new(
                    "coefficient_domain",
                    "hierarchy equivalence requires one shared explicit coefficient domain",
                )
            })?;
        let (mode, mut header, (source_payload, source_view), (output_payload, output_view)) =
            match (source.is_instrument(), output.is_instrument()) {
                (false, false) => (
                    Mode::HierarchyEquivalence,
                    *b"QHE1\0\0\0\0",
                    comparison_side(source)?,
                    comparison_side(output)?,
                ),
                (true, true) => (
                    Mode::HierarchyInstrumentEquivalence,
                    *b"QHI1\0\0\0\0",
                    instrument_side(source)?,
                    instrument_side(output)?,
                ),
                _ => {
                    return Err(Error::new(
                        "unsupported",
                        "hierarchy comparison needs matching profiles",
                    ));
                }
            };
        header[4] = paradigm.wire_tag();
        let original = pair_frame(&header, &source_payload, &output_payload)?;
        let graph = pair_frame(b"QHG1", &source_view, &output_view)?;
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
        let exact_work = TransportLimits::HIERARCHY_REQUEST.invoke_decision(
            &checker,
            packet,
            mode.argument(),
            |reply| match native_context::parse(reply, self.edition, mode, scope)? {
                Reply::Rejected(code) => Ok(Err(Rejection::unlocated(Error::new(
                    if code == "version" { "kernel" } else { code },
                    "Lean rejected the exact hierarchy comparison",
                )))),
                Reply::Checked { payload, .. } => {
                    let [domain, work] = payload.as_slice() else {
                        return Err(Error::format("invalid hierarchy equivalence response"));
                    };
                    if *domain != paradigm.as_str() {
                        return Err(Error::format(
                            "native hierarchy equivalence has a different coefficient domain",
                        ));
                    }
                    work.parse::<usize>()
                        .ok()
                        .filter(|used| {
                            *used <= crate::contract::DEFAULT_EXACT_WORK
                                && used.to_string() == *work
                        })
                        .ok_or_else(|| Error::format("invalid hierarchy equivalence work count"))
                        .map(Ok)
                }
            },
        )?;
        Ok(CheckedHierarchyEquivalence {
            source,
            output,
            paradigm,
            checker,
            exact_work,
        })
    }
}

pub(super) fn comparison_side(checked: &NativeChecked) -> Result<(Vec<u8>, Vec<u8>)> {
    let unsupported = || {
        Error::new(
            "unsupported",
            "exact hierarchy checks require a pure composition request",
        )
    };
    if checked.is_instrument()
        || !checked.control_requests().is_empty()
        || checked.context.scope() != Scope::Execution
    {
        return Err(unsupported());
    }
    let request = checked.request().ok_or_else(unsupported)?;
    let decoded = bridge::decode_with_controls(checked.payload(), request, &[])?;
    if decoded.fourier_width.is_some() {
        return Err(unsupported());
    }
    Ok((decoded.bridge, checked.execution()?.view(&[])?))
}

fn instrument_side(checked: &NativeChecked) -> Result<(Vec<u8>, Vec<u8>)> {
    let unsupported = || {
        Error::new(
            "unsupported",
            "exact instrument comparison requires an ordinary execution-scoped instrument request",
        )
    };
    if checked.candidate().is_some() || checked.context.scope() != Scope::Execution {
        return Err(unsupported());
    }
    let request = checked.request().ok_or_else(unsupported)?;
    let decoded = bridge::decode_instrument(checked.payload(), request)?;
    Ok((decoded.bridge, checked.execution()?.view(&[])?))
}

pub(super) fn pair_frame(header: &[u8], source: &[u8], output: &[u8]) -> Result<Vec<u8>> {
    let length = header.len() + 4 + source.len() + output.len();
    if source.is_empty() || output.is_empty() || length > 64 << 20 {
        return Err(Error::limit("hierarchy pair exceeds transport limits"));
    }
    let mut bytes = Vec::with_capacity(length);
    bytes.extend_from_slice(header);
    bytes.extend_from_slice(&(source.len() as u32).to_le_bytes());
    bytes.extend_from_slice(source);
    bytes.extend_from_slice(output);
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::edition::Edition;
    use crate::frontend::compile::ParsedProgram;
    use crate::interchange::verification_trace;
    use std::sync::Arc;

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn hierarchy_inclusion_checks_the_retained_pure_and_instrument_views() {
        let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
        let admit = |source: &str, entry: &str, instrument| {
            let proposal =
                ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into())
                    .unwrap()
                    .instantiate(entry, Default::default(), Default::default())
                    .unwrap()
                    .elaborate_with_sparse_phases()
                    .unwrap()
                    .lower()
                    .unwrap();
            let payload = proposal.payload();
            let request = proposal.comparison_request();
            let domain = CoefficientParadigm::R3;
            if instrument {
                kernel
                    .check_instrument_native_in_paradigm(payload, request, domain)
                    .unwrap()
            } else {
                kernel
                    .check_against_native_in_paradigm(payload, request, domain)
                    .unwrap()
            }
        };
        let mut refusal = Vec::new();
        for (source, replacement, entry, instrument) in [
            (
                include_str!(
                    "../../../tests/fixtures/authoring_sessions/hierarchy-inclusion-v031/attempt-01/pure.qli"
                ),
                include_str!(
                    "../../../tests/fixtures/authoring_sessions/hierarchy-inclusion-v031/attempt-01/pure-other.qli"
                ),
                "main::turn",
                false,
            ),
            (
                include_str!(
                    "../../../tests/fixtures/authoring_sessions/hierarchy-inclusion-v031/attempt-01/instrument.qli"
                ),
                include_str!(
                    "../../../tests/fixtures/authoring_sessions/hierarchy-inclusion-v031/attempt-01/instrument-other.qli"
                ),
                "main::route",
                true,
            ),
        ] {
            let mut source = admit(source, entry, instrument);
            let replacement = admit(replacement, entry, instrument);
            let included = kernel.check_r3_inclusion_native(&source).unwrap();
            assert!(Arc::ptr_eq(&included.payload, &source.payload));
            assert!(Arc::ptr_eq(
                included.request.as_ref().unwrap(),
                source.request.as_ref().unwrap(),
            ));
            assert!(std::ptr::eq(
                included.execution().unwrap(),
                source.execution().unwrap(),
            ));
            assert_eq!(
                included.coefficient_inclusion_source(),
                Some(CoefficientParadigm::R3)
            );
            assert_eq!(
                included.coefficient_paradigm(),
                Some(CoefficientParadigm::RInfinity)
            );
            let legitimate = source.execution().unwrap().view(&[]).unwrap();
            let stale = replacement.execution().unwrap().view(&[]).unwrap();
            assert_ne!(legitimate, stale);
            source.execution = replacement.execution;
            let (result, trace) =
                verification_trace::capture(|| kernel.check_r3_inclusion_native(&source));
            assert_eq!(trace.requests.len(), 1);
            assert_eq!(
                trace.requests[0].obligation,
                "--hierarchy-coefficient-check"
            );
            assert_eq!(trace.requests[0].scope, Some("execution"));
            refusal.push(result.err().map(|error| error.code));
        }
        assert_eq!(refusal, [Some("decoded_view"), Some("decoded_view")]);
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn compared_hierarchies_use_exact_sparse_coefficients_and_original_views() {
        let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
        let proposal = |text: &str| {
            ParsedProgram::parse(Edition::E2026, [("main".into(), text.into())].into())
                .unwrap()
                .instantiate("main::turn", Default::default(), Default::default())
                .unwrap()
                .elaborate_with_sparse_phases()
                .unwrap()
                .lower()
                .unwrap()
        };
        let admit = |source: &str, paradigm| {
            let proposed = proposal(source);
            kernel
                .check_against_native_in_paradigm(
                    proposed.payload(),
                    proposed.comparison_request(),
                    paradigm,
                )
                .unwrap()
        };
        let source_text = include_str!(
            "../../../tests/fixtures/authoring_sessions/sparse-hierarchy-equivalence-v031/attempt-01/phase.qli"
        );
        let output_text = include_str!(
            "../../../tests/fixtures/authoring_sessions/sparse-hierarchy-equivalence-v031/attempt-01/composed.qli"
        );
        let identity_text = include_str!(
            "../../../tests/fixtures/authoring_sessions/sparse-hierarchy-equivalence-v031/attempt-01/identity.qli"
        );
        let shifted_text = include_str!(
            "../../../tests/fixtures/authoring_sessions/sparse-hierarchy-equivalence-v031/attempt-02/global-shift.qli"
        );
        let wide = CoefficientParadigm::RInfinity;
        let mut source = admit(source_text, wide);
        let output = admit(output_text, wide);
        let identity = admit(identity_text, wide);
        assert_ne!(source.payload(), output.payload());
        assert_ne!(source.request(), output.request());
        let (result, trace) =
            verification_trace::capture(|| kernel.check_exact_equivalence_native(&source, &output));
        let receipt = result.unwrap();
        assert!(std::ptr::eq(receipt.source(), &source));
        assert!(std::ptr::eq(receipt.output(), &output));
        assert_eq!(receipt.paradigm(), wide);
        let small_source = admit(&source_text.replace("4095", "2"), CoefficientParadigm::R3);
        let small_output = admit(&output_text.replace("4096", "3"), CoefficientParadigm::R3);
        let small = kernel
            .check_exact_equivalence_native(&small_source, &small_output)
            .unwrap();
        assert_eq!(small.paradigm(), CoefficientParadigm::R3);
        assert_eq!(receipt.exact_work(), small.exact_work());

        let seven = admit(
            "pub unitary fn turn(q: Q<Bits<7>>) -> Q<Bits<7>> { q }",
            wide,
        );
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&seven, &seven)
                .unwrap_err()
                .code,
            "limit"
        );

        assert_eq!(trace.requests.len(), 1);
        assert_eq!(
            trace.requests[0].obligation,
            "--hierarchy-equivalence-check"
        );
        assert_eq!(trace.requests[0].decision, "equivalent");

        let shifted = admit(shifted_text, wide);
        kernel
            .check_exact_equivalence_native(&shifted, &shifted)
            .unwrap();
        for different in [&identity, &shifted] {
            let error = kernel
                .check_exact_equivalence_native(&source, different)
                .unwrap_err();
            assert_eq!(error.code, "contract");
            assert_eq!(
                error.message,
                "Lean rejected the exact hierarchy comparison"
            );
        }

        let restricted = admit(identity_text, CoefficientParadigm::R3);
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&source, &restricted)
                .unwrap_err()
                .code,
            "coefficient_domain"
        );
        let missing = Kernel::new("/missing-hierarchy-comparison-kernel", Edition::E2026);
        assert_eq!(
            missing
                .check_exact_equivalence_native(&source, &output)
                .unwrap_err()
                .code,
            "io"
        );

        source.execution = identity.execution;
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&source, &output)
                .unwrap_err()
                .code,
            "decoded_view"
        );
    }

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn instrument_comparison_binds_ordered_readout_and_original_views() {
        let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
        let program = r#"
            pub observe fn route(left: Q<Bit>, right: Q<Bit>) -> Bits<2> {
                let left = h(left);
                let low = measure_z(left);
                let high = measure_z(right);
                prepend_bit[1](low, prepend_bit[0](high, empty_bits()))
            }
        "#;
        let admit = |source: &str| {
            let proposal =
                ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into())
                    .unwrap()
                    .instantiate("main::route", Default::default(), Default::default())
                    .unwrap()
                    .elaborate()
                    .unwrap()
                    .lower()
                    .unwrap();
            kernel
                .check_instrument_native_in_paradigm(
                    proposal.payload(),
                    proposal.comparison_request(),
                    CoefficientParadigm::RInfinity,
                )
                .unwrap()
        };
        let mut source = admit(program);
        let output = admit(program);
        let swapped = admit(&program.replace(
            "let low = measure_z(left);\n                let high = measure_z(right);",
            "let low = measure_z(right);\n                let high = measure_z(left);",
        ));
        let (result, trace) =
            verification_trace::capture(|| kernel.check_exact_equivalence_native(&source, &output));
        let receipt = result.unwrap();
        assert!(std::ptr::eq(receipt.source(), &source));
        assert!(std::ptr::eq(receipt.output(), &output));
        assert_eq!(trace.requests.len(), 1);
        assert_eq!(
            trace.requests[0].obligation,
            "--hierarchy-instrument-equivalence-check"
        );
        assert_eq!(trace.requests[0].scope, Some("execution"));
        assert_eq!(trace.requests[0].decision, "equivalent");
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&source, &swapped)
                .unwrap_err()
                .code,
            "contract"
        );

        source.execution = swapped.execution;
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&source, &output)
                .unwrap_err()
                .code,
            "decoded_view"
        );
    }
}
