//! Strict native reply context. Parsed context alone issues no accepted handle.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::native::CoefficientParadigm;
use super::native_packet::Scope;
use super::{Error, Result};
use crate::edition::Edition;
use std::borrow::Cow;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    Ordinary,
    FiniteCoefficient(CoefficientParadigm),
    Contract,
    CarrierPure,
    OrdinaryRoot,
    RuntimeRoot,
    QmatchSource,
    QmatchSourceV5,
    OpenQasmPlacement,
    Hierarchy,
    HierarchyRequest,
    HierarchyControl,
    HierarchyFourier,
    Instrument,
    QpeInstrument,
    EngineeringPure,
    EngineeringPureTensor,
    EngineeringInstrument,
    EngineeringOpenQasm,
    EngineeringOpenQasmGate,
    Readout,
    Preparation,
    Coefficient,
    HierarchyCoefficient,
    HierarchyEquivalence,
    HierarchyInstrumentEquivalence,
    HierarchyOpenQasm,
}

impl Mode {
    pub(super) fn argument(self) -> &'static str {
        match self {
            Self::Ordinary => "--qirf-native",
            Self::FiniteCoefficient(CoefficientParadigm::R3) => "--qirf-r3-check",
            Self::FiniteCoefficient(CoefficientParadigm::RInfinity) => "--qirf-r-infty-check",
            Self::Contract => "--qirf-contract",
            Self::CarrierPure => "--carrier-pure-check",
            Self::OrdinaryRoot => "--ordinary-root-check",
            Self::RuntimeRoot => "--runtime-root-check",
            Self::QmatchSource => "--qmatch-source-check",
            Self::QmatchSourceV5 => "--qmatch-source-v5-check",
            Self::OpenQasmPlacement => "--openqasm-placement-check",
            Self::Hierarchy => "--hierarchy-pending",
            Self::HierarchyRequest => "--hierarchy-request-pending",
            Self::HierarchyControl => "--hierarchy-control-pending",
            Self::HierarchyFourier => "--hierarchy-fourier-pending",
            Self::Instrument => "--instrument-pending",
            Self::QpeInstrument => "--qpe-instrument-pending",
            Self::EngineeringPure => "--engineering-pure-check",
            Self::EngineeringPureTensor => "--engineering-pure-tensor-check",
            Self::EngineeringInstrument => "--qirf-engineering-instrument-native",
            Self::EngineeringOpenQasm => "--engineering-openqasm-check",
            Self::EngineeringOpenQasmGate => "--engineering-openqasm-gate-check",
            Self::Readout => "--readout-check",
            Self::Preparation => "--preparation-check",
            Self::Coefficient => "--coefficient-check",
            Self::HierarchyCoefficient => "--hierarchy-coefficient-check",
            Self::HierarchyEquivalence => "--hierarchy-equivalence-check",
            Self::HierarchyInstrumentEquivalence => "--hierarchy-instrument-equivalence-check",
            Self::HierarchyOpenQasm => "--hierarchy-openqasm-check",
        }
    }

    pub(super) fn parse(argument: &str) -> Result<Self> {
        match argument {
            "--qirf-native" => Ok(Self::Ordinary),
            "--qirf-r3-check" => Ok(Self::FiniteCoefficient(CoefficientParadigm::R3)),
            "--qirf-r-infty-check" => Ok(Self::FiniteCoefficient(CoefficientParadigm::RInfinity)),
            "--qirf-contract" => Ok(Self::Contract),
            "--carrier-pure-check" => Ok(Self::CarrierPure),
            "--ordinary-root-check" => Ok(Self::OrdinaryRoot),
            "--runtime-root-check" => Ok(Self::RuntimeRoot),
            "--qmatch-source-check" => Ok(Self::QmatchSource),
            "--qmatch-source-v5-check" => Ok(Self::QmatchSourceV5),
            "--openqasm-placement-check" => Ok(Self::OpenQasmPlacement),
            "--hierarchy-pending" => Ok(Self::Hierarchy),
            "--hierarchy-request-pending" => Ok(Self::HierarchyRequest),
            "--hierarchy-control-pending" => Ok(Self::HierarchyControl),
            "--hierarchy-fourier-pending" => Ok(Self::HierarchyFourier),
            "--instrument-pending" => Ok(Self::Instrument),
            "--qpe-instrument-pending" => Ok(Self::QpeInstrument),
            "--engineering-pure-check" => Ok(Self::EngineeringPure),
            "--engineering-pure-tensor-check" => Ok(Self::EngineeringPureTensor),
            "--qirf-engineering-instrument-native" => Ok(Self::EngineeringInstrument),
            "--engineering-openqasm-check" => Ok(Self::EngineeringOpenQasm),
            "--engineering-openqasm-gate-check" => Ok(Self::EngineeringOpenQasmGate),
            "--readout-check" => Ok(Self::Readout),
            "--preparation-check" => Ok(Self::Preparation),
            "--coefficient-check" => Ok(Self::Coefficient),
            "--hierarchy-coefficient-check" => Ok(Self::HierarchyCoefficient),
            "--hierarchy-equivalence-check" => Ok(Self::HierarchyEquivalence),
            "--hierarchy-instrument-equivalence-check" => Ok(Self::HierarchyInstrumentEquivalence),
            "--hierarchy-openqasm-check" => Ok(Self::HierarchyOpenQasm),
            _ => Err(Error::format("unknown native mode")),
        }
    }

    pub(super) fn supports_finite_selection(self) -> bool {
        matches!(
            self,
            Self::Ordinary
                | Self::Contract
                | Self::CarrierPure
                | Self::OrdinaryRoot
                | Self::RuntimeRoot
                | Self::QmatchSource
                | Self::QmatchSourceV5
        )
    }

    pub(super) fn status(self) -> &'static str {
        match self {
            Self::Ordinary
            | Self::FiniteCoefficient(_)
            | Self::Contract
            | Self::CarrierPure
            | Self::OrdinaryRoot
            | Self::RuntimeRoot
            | Self::QmatchSource
            | Self::QmatchSourceV5 => "accepted",
            Self::Hierarchy
            | Self::HierarchyRequest
            | Self::HierarchyFourier
            | Self::Instrument
            | Self::QpeInstrument
            | Self::HierarchyControl
            | Self::HierarchyCoefficient => "pending",
            Self::HierarchyEquivalence | Self::HierarchyInstrumentEquivalence => "equivalent",
            Self::HierarchyOpenQasm => "realization-checked",
            Self::EngineeringPure
            | Self::EngineeringPureTensor
            | Self::EngineeringInstrument
            | Self::EngineeringOpenQasm
            | Self::EngineeringOpenQasmGate => "engineering-checked",
            Self::Readout | Self::Preparation => "checked",
            Self::Coefficient => "coefficient-checked",
            Self::OpenQasmPlacement => "placement-checked",
        }
    }

    fn permits(self, scope: Scope) -> bool {
        match self {
            Self::Ordinary | Self::FiniteCoefficient(_) | Self::Contract => true,
            Self::Hierarchy
            | Self::HierarchyRequest
            | Self::HierarchyFourier
            | Self::Instrument
            | Self::QpeInstrument => scope != Scope::Caller,
            Self::CarrierPure
            | Self::OrdinaryRoot
            | Self::RuntimeRoot
            | Self::QmatchSource
            | Self::QmatchSourceV5
            | Self::OpenQasmPlacement
            | Self::EngineeringPure
            | Self::EngineeringPureTensor
            | Self::EngineeringInstrument
            | Self::EngineeringOpenQasm
            | Self::EngineeringOpenQasmGate
            | Self::HierarchyControl
            | Self::HierarchyCoefficient
            | Self::HierarchyOpenQasm
            | Self::HierarchyEquivalence
            | Self::HierarchyInstrumentEquivalence => scope == Scope::Execution,
            Self::Readout | Self::Preparation | Self::Coefficient => scope == Scope::Inspection,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FiniteChoice {
    Admit(CoefficientParadigm),
    IncludeR3,
}

impl FiniteChoice {
    pub(super) fn paradigm(self) -> CoefficientParadigm {
        match self {
            Self::Admit(paradigm) => paradigm,
            Self::IncludeR3 => CoefficientParadigm::RInfinity,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Admit(paradigm) => paradigm.as_str(),
            Self::IncludeR3 => "R_3-inclusion",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct VerificationMode {
    pub(super) base: Mode,
    selection: Option<FiniteChoice>,
}

impl From<Mode> for VerificationMode {
    fn from(base: Mode) -> Self {
        Self {
            base,
            selection: None,
        }
    }
}

impl VerificationMode {
    pub(super) fn new(base: Mode, selection: Option<FiniteChoice>) -> Result<Self> {
        if selection.is_some() && !base.supports_finite_selection() {
            return Err(Error::format(
                "native mode does not support a coefficient selection",
            ));
        }
        Ok(Self { base, selection })
    }

    pub(super) fn parse(argument: &str) -> Result<Self> {
        let Some((base, selection)) = argument.split_once('+') else {
            return Ok(Mode::parse(argument)?.into());
        };
        let choice = match selection {
            "R_3" => FiniteChoice::Admit(CoefficientParadigm::R3),
            "R_infty" => FiniteChoice::Admit(CoefficientParadigm::RInfinity),
            "R_3-inclusion" => FiniteChoice::IncludeR3,
            _ => return Err(Error::format("unknown native coefficient selection")),
        };
        Self::new(Mode::parse(base)?, Some(choice))
    }

    pub(super) fn argument(self) -> Cow<'static, str> {
        match self.selection {
            Some(choice) => format!("{}+{}", self.base.argument(), choice.name()).into(),
            None => self.base.argument().into(),
        }
    }
}

/// Context read from a fresh successful reply and matched against the invocation.
/// Its constructor is private; it cannot authorize a subject without its payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CheckedContext {
    edition: Edition,
    mode: VerificationMode,
    scope: Scope,
}

impl CheckedContext {
    pub(super) fn edition(self) -> Edition {
        self.edition
    }

    pub(super) fn mode(self) -> &'static str {
        self.mode.base.argument()
    }

    pub(super) fn finite_selection(self) -> Option<FiniteChoice> {
        self.mode.selection
    }

    pub(super) fn finite_paradigm(self) -> Option<CoefficientParadigm> {
        match self.mode.base {
            Mode::FiniteCoefficient(paradigm) => Some(paradigm),
            _ => self.finite_selection().map(FiniteChoice::paradigm),
        }
    }

    pub(super) fn scope(self) -> Scope {
        self.scope
    }
}

pub(super) enum Reply<'a> {
    Rejected(&'static str),
    Checked {
        context: CheckedContext,
        payload: Vec<&'a str>,
    },
}

/// Require the one current frame before a profile interprets its own payload.
/// No old reply, mismatched claim, implicit edition or trailing frame is accepted.
pub(super) fn parse(
    bytes: &[u8],
    edition: Edition,
    mode: impl Into<VerificationMode>,
    scope: Scope,
) -> Result<Reply<'_>> {
    let mode = mode.into();
    let text =
        std::str::from_utf8(bytes).map_err(|_| Error::format("invalid native response UTF-8"))?;
    let fields: Vec<_> = text.split('\n').collect();
    if fields.first() != Some(&"qleisli.native-result 3") {
        return Err(Error::format("unknown native response protocol"));
    }
    if let [_, "error", code, ""] = fields.as_slice() {
        return Ok(Reply::Rejected(match *code {
            "format" => "format",
            "limit" => "limit",
            "contract" => "contract",
            "clean_workspace" => "clean_workspace",
            "dirty_workspace" => "dirty_workspace",
            "invalid_ir" => "invalid_ir",
            "decoded_view" => "decoded_view",
            "version" => "version",
            "edition" => "edition",
            "coefficient_domain" => "coefficient_domain",
            _ => return Err(Error::format("unknown native rejection")),
        }));
    }
    if fields.len() < 8 || fields.last() != Some(&"") {
        return Err(Error::format("truncated or trailing native response"));
    }
    if !mode.base.permits(scope)
        || mode.selection == Some(FiniteChoice::IncludeR3) && scope == Scope::Inspection
        || fields[1] != mode.base.status()
        || fields[2] != edition.as_str()
        || fields[3] != env!("CARGO_PKG_VERSION")
        || fields[4] != mode.argument()
        || fields[5] != scope.name()
    {
        return Err(Error::format(
            "native reply context disagrees with the invocation",
        ));
    }
    Ok(Reply::Checked {
        context: CheckedContext {
            edition,
            mode,
            scope,
        },
        payload: fields[6..fields.len() - 1].to_vec(),
    })
}

#[derive(Debug)]
pub(super) struct WorkDecision {
    pub(super) context: CheckedContext,
    pub(super) exact_work: usize,
}

pub(super) fn engineering_response(
    bytes: &[u8],
    edition: Edition,
    mode: Mode,
) -> Result<super::process::Reply<WorkDecision>> {
    engineering_decision(bytes, edition, mode, |context, payload| {
        let [work] = payload else {
            return Err(Error::format("malformed/trailing engineering response"));
        };
        let exact_work =
            engineering_count(work, "work count", crate::contract::DEFAULT_EXACT_WORK)?;
        Ok(WorkDecision {
            context,
            exact_work,
        })
    })
}

pub(super) fn engineering_decision<T>(
    bytes: &[u8],
    edition: Edition,
    mode: Mode,
    decode: impl FnOnce(CheckedContext, &[&str]) -> Result<T>,
) -> Result<super::process::Reply<T>> {
    if !matches!(
        mode,
        Mode::EngineeringPure
            | Mode::EngineeringPureTensor
            | Mode::EngineeringInstrument
            | Mode::EngineeringOpenQasm
            | Mode::EngineeringOpenQasmGate
    ) {
        return Err(Error::format(
            "engineering comparison requires an engineering native mode",
        ));
    }
    match parse(bytes, edition, mode, Scope::Execution)? {
        Reply::Checked { context, payload } => decode(context, &payload).map(Ok),
        Reply::Rejected(code) => {
            let code = if code == "version" { "kernel" } else { code };
            Ok(Err(super::process::Rejection::unlocated(Error::new(
                code,
                if code == "kernel" {
                    "native checker product version differs from the Rust package"
                } else {
                    "Lean engineering checker rejected the artifact/request; no fallback"
                },
            ))))
        }
    }
}

pub(super) fn engineering_count(value: &str, field: &str, max: usize) -> Result<usize> {
    if value.is_empty()
        || value.len() > 8
        || !value.bytes().all(|b| b.is_ascii_digit())
        || value.len() > 1 && value.starts_with('0')
    {
        return Err(Error::format(format!("noncanonical engineering {field}")));
    }
    let count = value
        .parse()
        .map_err(|_| Error::format(format!("invalid engineering {field}")))?;
    if count > max {
        return Err(Error::format(format!(
            "engineering {field} exceeds profile"
        )));
    }
    Ok(count)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_mode_requires_its_own_explicit_context_and_claim_class() {
        for mode in [
            Mode::Ordinary,
            Mode::FiniteCoefficient(CoefficientParadigm::R3),
            Mode::FiniteCoefficient(CoefficientParadigm::RInfinity),
            Mode::Contract,
            Mode::CarrierPure,
            Mode::OrdinaryRoot,
            Mode::RuntimeRoot,
            Mode::QmatchSource,
            Mode::QmatchSourceV5,
            Mode::OpenQasmPlacement,
            Mode::Hierarchy,
            Mode::HierarchyRequest,
            Mode::HierarchyEquivalence,
            Mode::HierarchyInstrumentEquivalence,
            Mode::HierarchyOpenQasm,
            Mode::HierarchyControl,
            Mode::HierarchyFourier,
            Mode::Instrument,
            Mode::QpeInstrument,
            Mode::EngineeringPure,
            Mode::EngineeringPureTensor,
            Mode::EngineeringInstrument,
            Mode::EngineeringOpenQasm,
            Mode::EngineeringOpenQasmGate,
            Mode::Readout,
            Mode::Preparation,
        ] {
            assert_eq!(Mode::parse(mode.argument()).unwrap(), mode);
            let scope = if matches!(
                mode,
                Mode::CarrierPure
                    | Mode::OrdinaryRoot
                    | Mode::RuntimeRoot
                    | Mode::QmatchSource
                    | Mode::QmatchSourceV5
                    | Mode::OpenQasmPlacement
                    | Mode::EngineeringPure
                    | Mode::EngineeringPureTensor
                    | Mode::EngineeringInstrument
                    | Mode::EngineeringOpenQasm
                    | Mode::EngineeringOpenQasmGate
                    | Mode::HierarchyControl
                    | Mode::HierarchyEquivalence
                    | Mode::HierarchyInstrumentEquivalence
                    | Mode::HierarchyOpenQasm
            ) {
                Scope::Execution
            } else {
                Scope::Inspection
            };
            let good = format!(
                "qleisli.native-result 3\n{}\n2026\n{}\n{}\n{}\n0\n",
                mode.status(),
                env!("CARGO_PKG_VERSION"),
                mode.argument(),
                scope.name()
            );
            let Reply::Checked { context, payload } =
                parse(good.as_bytes(), Edition::E2026, mode, scope).unwrap()
            else {
                panic!("valid explicit context rejected")
            };
            assert_eq!(context.edition(), Edition::E2026);
            assert_eq!(context.mode(), mode.argument());
            assert_eq!(payload, ["0"]);
            for changed in [
                good.replace("result 3", "result 2"),
                good.replace("\n2026\n", "\n2027\n"),
                good.replace("\n2026\n", "\n02026\n"),
                good.replace(env!("CARGO_PKG_VERSION"), "0.3.0-alpha"),
                good.replace(mode.argument(), "--unknown-native-mode"),
                good.replace(
                    &format!("\n{}\n", scope.name()),
                    if scope == Scope::Inspection {
                        "\nexecution\n"
                    } else {
                        "\ninspection\n"
                    },
                ),
                good.replace(mode.status(), "unverified"),
                good.trim_end().to_owned(),
            ] {
                assert!(parse(changed.as_bytes(), Edition::E2026, mode, scope).is_err());
            }
        }
    }

    #[test]
    fn failures_have_no_success_context_and_legacy_frames_never_fall_back() {
        for code in [
            "format",
            "limit",
            "contract",
            "clean_workspace",
            "dirty_workspace",
            "invalid_ir",
            "decoded_view",
            "version",
            "edition",
        ] {
            let frame = format!("qleisli.native-result 3\nerror\n{code}\n");
            assert!(
                matches!(parse(frame.as_bytes(), Edition::E2026, Mode::Ordinary, Scope::Inspection),
                Ok(Reply::Rejected(actual)) if actual == code)
            );
            assert!(
                parse(
                    format!("{frame}extra\n").as_bytes(),
                    Edition::E2026,
                    Mode::Ordinary,
                    Scope::Inspection
                )
                .is_err()
            );
        }
        for frame in [
            "qleisli.qirf-native 2\naccepted\ninspection\n1\n0\n",
            "qleisli.native-result 3\nerror\nunknown\n",
            "qleisli.native-result 3\nerror\nformat",
        ] {
            assert!(
                parse(
                    frame.as_bytes(),
                    Edition::E2026,
                    Mode::Ordinary,
                    Scope::Inspection
                )
                .is_err()
            );
        }
    }
}
