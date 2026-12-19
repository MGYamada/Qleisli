//! Transport for Lean's exact coefficient admission and base-change decisions.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::{Error, Kernel, Result};
use crate::edition::Edition;
use crate::exact_scalar::MAX_WIRE_BYTES;
use crate::interchange::native_context::{self, Mode, Reply};
use crate::interchange::native_packet;
use crate::interchange::process::{Rejection, TransportLimits};

/// The initial exact domains over the shared sparse cyclotomic representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoefficientParadigm {
    R3,
    RInfinity,
}

impl CoefficientParadigm {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::R3 => "R_3",
            Self::RInfinity => "R_infty",
        }
    }

    pub(crate) fn wire_tag(self) -> u8 {
        match self {
            Self::R3 => 0,
            Self::RInfinity => 1,
        }
    }
}

/// A dyadic phase gate whose exact result the bundled checker accepted.
///
/// Its fields are private to this module, so only an accepted
/// `check_phase_computation` reply can make one.
#[cfg(qleisli_wide_rinf_gmp)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct VerifiedPhase {
    numerator: u32,
    exponent: u32,
    inverse: bool,
}

#[cfg(qleisli_wide_rinf_gmp)]
impl VerifiedPhase {
    pub(crate) fn parameters(self) -> (u32, u32, bool) {
        (self.numerator, self.exponent, self.inverse)
    }
}

/// Immutable scalar decision from a fresh native request. Program acceptance
/// separately checks the complete IR, execution view and request.
#[derive(Clone, Debug)]
pub struct CheckedCoefficient {
    edition: Edition,
    checker: PathBuf,
    paradigm: CoefficientParadigm,
    scalar: Arc<[u8]>,
    inclusion_source: Option<Arc<[u8]>>,
}

impl CheckedCoefficient {
    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Canonical executable path used for this decision.
    pub fn checker(&self) -> &Path {
        &self.checker
    }

    pub fn paradigm(&self) -> CoefficientParadigm {
        self.paradigm
    }

    pub fn scalar(&self) -> &[u8] {
        &self.scalar
    }

    /// The exact R₃ input of an explicit inclusion, when requested.
    pub fn inclusion_source(&self) -> Option<&[u8]> {
        self.inclusion_source.as_deref()
    }
}

impl Kernel {
    /// Ask Lean to decode and admit the canonical scalar in the selected domain.
    pub fn check_coefficient(
        &self,
        paradigm: CoefficientParadigm,
        wire: &[u8],
    ) -> Result<CheckedCoefficient> {
        self.check_coefficient_request(paradigm, wire, None)
    }

    /// Check the canonical R₃ → R∞ inclusion against an explicit output.
    pub fn check_coefficient_inclusion(
        &self,
        original: &[u8],
        candidate: &[u8],
    ) -> Result<CheckedCoefficient> {
        self.check_coefficient_request(CoefficientParadigm::RInfinity, candidate, Some(original))
    }

    fn check_coefficient_request(
        &self,
        paradigm: CoefficientParadigm,
        scalar: &[u8],
        inclusion_source: Option<&[u8]>,
    ) -> Result<CheckedCoefficient> {
        if scalar.len() > MAX_WIRE_BYTES
            || inclusion_source.is_some_and(|source| source.len() > MAX_WIRE_BYTES)
        {
            return Err(Error::limit("coefficient wire exceeds its byte limit"));
        }
        let mut payload = Vec::new();
        let obligation = if let Some(source) = inclusion_source {
            payload.push(2);
            payload.extend_from_slice(&(source.len() as u32).to_le_bytes());
            payload.extend_from_slice(source);
            "R_3-inclusion"
        } else {
            payload.push(paradigm.wire_tag());
            "membership"
        };
        payload.extend_from_slice(scalar);
        self.verify_coefficient_payload(paradigm, scalar, inclusion_source, obligation, &payload)
    }

    /// Ask the checker to recompute a dyadic phase gate's exact result and compare it with
    /// `scalar`. Only an accepted reply yields a [`VerifiedPhase`].
    #[cfg(qleisli_wide_rinf_gmp)]
    pub(crate) fn check_phase_computation(
        &self,
        numerator: u32,
        exponent: u32,
        inverse: bool,
        scalar: &[u8],
    ) -> Result<VerifiedPhase> {
        if scalar.len() > MAX_WIRE_BYTES {
            return Err(Error::limit("phase result exceeds its byte limit"));
        }
        let mut payload = Vec::with_capacity(10 + scalar.len());
        payload.extend_from_slice(&[3, u8::from(inverse)]);
        payload.extend_from_slice(&numerator.to_le_bytes());
        payload.extend_from_slice(&exponent.to_le_bytes());
        payload.extend_from_slice(scalar);
        self.verify_coefficient_payload(
            CoefficientParadigm::RInfinity,
            scalar,
            None,
            "phase-computation",
            &payload,
        )?;
        Ok(VerifiedPhase {
            numerator,
            exponent,
            inverse,
        })
    }

    fn verify_coefficient_payload(
        &self,
        paradigm: CoefficientParadigm,
        scalar: &[u8],
        inclusion_source: Option<&[u8]>,
        obligation: &str,
        payload: &[u8],
    ) -> Result<CheckedCoefficient> {
        let (packet, scope) = native_packet::encode(self.edition, payload, None)?;
        let mode = Mode::Coefficient;
        let checker = std::fs::canonicalize(&self.executable)
            .map_err(|error| Error::new("io", format!("cannot resolve Lean checker: {error}")))?;
        TransportLimits::FINITE.invoke_decision(&checker, packet, mode.argument(), |reply| {
            match native_context::parse(reply, self.edition, mode, scope)? {
                Reply::Checked { context, payload }
                    if payload == [paradigm.as_str(), obligation] =>
                {
                    Ok(Ok(CheckedCoefficient {
                        edition: context.edition(),
                        checker: checker.clone(),
                        paradigm,
                        scalar: Arc::from(scalar),
                        inclusion_source: inclusion_source.map(Arc::from),
                    }))
                }
                Reply::Checked { .. } => Err(Error::format(
                    "native coefficient decision has a different domain or obligation",
                )),
                Reply::Rejected(code) => {
                    let message = match code {
                        "coefficient_domain" => format!(
                            "Lean rejected a coefficient outside {}",
                            if inclusion_source.is_some() {
                                CoefficientParadigm::R3.as_str()
                            } else {
                                paradigm.as_str()
                            }
                        ),
                        "contract" if obligation != "phase-computation" => {
                            "Lean rejected the exact R_3 inclusion because the scalars differ"
                                .to_owned()
                        }
                        _ => "Lean rejected the coefficient request".to_owned(),
                    };
                    Ok(Err(Rejection::unlocated(Error::new(code, message))))
                }
            }
        })
    }
}
