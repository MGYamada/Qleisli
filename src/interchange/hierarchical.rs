//! Fresh conditional hierarchy inspection and finite reconstruction.
//! Additive checked-request reports are not production AcceptedProgram values.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

mod bridge;
mod equivalence;
mod realization;
mod runtime;
pub(crate) use bridge::ControlRequest;
pub use equivalence::CheckedHierarchyEquivalence;
pub use realization::CheckedOpenQasmGateRealization;
use runtime::{CoefficientCheck, Mode};
pub mod execution;

use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::finite_leaf::{
    CheckedSerializedUnitaryLeaf, UnitaryBoundary, check_serialized_with_kernel,
};
use super::json::Value;
use super::{Error, Result, contract_error};
use crate::contract::exact::{Budget, Matrix};
use crate::contract::{BasisType, DEFAULT_EXACT_WORK};
use crate::edition::Edition;
use crate::interchange::native::CoefficientParadigm;
use crate::interchange::native_context::CheckedContext;
use crate::ir::{BasisShape, QuantumPort, TokenId, WireId};

/// Explicitly selected native dependency. The caller must select a built and
/// audited Qleisli kernel; arbitrary executable paths are not evidence.
#[derive(Clone, Debug)]
pub struct Kernel {
    edition: Edition,
    executable: PathBuf,
}

/// Private immutable inputs and candidate execution data, without acceptance.
/// Construct only after the bounded bridge decoder succeeds. Native refusal
/// remains authoritative even when execution preparation returns an error.
struct Prepared {
    edition: Edition,
    payload: Arc<[u8]>,
    request: Option<Arc<[u8]>>,
    candidate: Option<Arc<[u8]>>,
    execution: Result<Arc<execution::Plan>>,
}

impl Prepared {
    fn new(
        edition: Edition,
        payload: &[u8],
        request: Option<&[u8]>,
        candidate: Option<&[u8]>,
        instrument: bool,
    ) -> Self {
        let payload: Arc<[u8]> = Arc::from(payload);
        let execution = execution::Plan::prepare(&payload, instrument).map(Arc::new);
        Self {
            edition,
            payload,
            request: request.map(Arc::from),
            candidate: candidate.map(Arc::from),
            execution,
        }
    }
    fn view(&mut self, controls: &[ControlRequest]) -> Option<Vec<u8>> {
        let result = self
            .execution
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|plan| plan.view(controls));
        match result {
            Ok(bytes) => Some(bytes),
            Err(error) => {
                self.execution = Err(error);
                None
            }
        }
    }
}

/// A completed reconstruction report for the supported conditional profile.
/// No independently requested root or source-adequacy claim is included.
#[derive(Debug)]
pub struct Reconstructed {
    context: CheckedContext,
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "retained in reconstruction diagnostics")
    )]
    checker: PathBuf,
    payload: Arc<[u8]>,
    leaves: Vec<(usize, CheckedSerializedUnitaryLeaf)>,
    structural_work: usize,
    exact_work: usize,
    native_exact_work: usize,
    execution: Result<Arc<execution::Plan>>,
}

impl Reconstructed {
    pub fn edition(&self) -> Edition {
        self.context.edition()
    }
    fn new(
        prepared: Prepared,
        context: CheckedContext,
        checker: PathBuf,
        leaves: Vec<(usize, CheckedSerializedUnitaryLeaf)>,
        structural_work: usize,
        native_exact_work: usize,
        budget: &Budget,
    ) -> Result<Self> {
        if prepared.edition != context.edition() {
            return Err(Error::new(
                "edition",
                "native reconstruction belongs to another edition",
            ));
        }
        Ok(Self {
            context,
            checker,
            payload: prepared.payload,
            leaves,
            structural_work,
            exact_work: DEFAULT_EXACT_WORK - budget.remaining(),
            native_exact_work,
            execution: prepared.execution,
        })
    }

    /// Canonical path actually invoked for this report, not a binary attestation.
    /// Retain it without resolving the configured path or environment again.
    #[cfg(test)]
    pub(crate) fn checker(&self) -> &Path {
        &self.checker
    }

    pub fn payload(&self) -> &[u8] {
        &self.payload
    }
    pub fn leaves(&self) -> &[(usize, CheckedSerializedUnitaryLeaf)] {
        &self.leaves
    }
    pub fn structural_work(&self) -> usize {
        self.structural_work
    }
    pub fn exact_work(&self) -> usize {
        self.exact_work
    }
    /// Native original-QIRF, request and H work under its own shared ceiling.
    /// Reconstructed leaves receive fresh native checks under a separate host
    /// budget. `exact_work` reports those checks plus description decoding;
    /// it is not work performed by a second Rust acceptance implementation.
    pub fn native_exact_work(&self) -> usize {
        self.native_exact_work
    }

    fn execution(&self) -> Result<&execution::Plan> {
        self.execution
            .as_ref()
            .map(Arc::as_ref)
            .map_err(Clone::clone)
    }
}

impl Kernel {
    pub fn new(executable: impl Into<PathBuf>, edition: Edition) -> Self {
        Self {
            edition,
            executable: executable.into(),
        }
    }

    pub fn edition(&self) -> Edition {
        self.edition
    }

    pub fn executable(&self) -> &Path {
        &self.executable
    }

    /// Run a fresh native conditional check, then reconstruct every requested
    /// finite equation from this same immutable decoded artifact. No runtime
    /// response or producer success flag is accepted as an API argument.
    pub fn inspect(&self, payload: &[u8]) -> Result<Reconstructed> {
        let decoded = bridge::decode(payload)?;
        let mut prepared = Prepared::new(self.edition, payload, None, None, false);
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::Inspect,
            prepared.view(&[]).as_deref(),
        )?;
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let leaves = reconstruct(
            &super::native::Kernel::new(&response.checker, response.context.edition()),
            &decoded.value,
            response.indices,
            &mut budget,
        )?;
        Reconstructed::new(
            prepared,
            response.context,
            response.checker,
            leaves,
            response.work,
            response.exact_work,
            &budget,
        )
    }
}

/// Native-only report retaining immutable checked inputs and complete finite
/// obligation coverage. It creates no Rust `AcceptedProgram` or legacy leaf
/// handle. Bounded execution decodes only actual matrices whose original QIRF
/// equality the native checker established. Decoder/native correspondence and
/// the selected audited executable remain explicit assumptions.
#[derive(Debug)]
pub struct NativeChecked {
    context: CheckedContext,
    coefficient_paradigm: Option<CoefficientParadigm>,
    coefficient_inclusion_source: Option<CoefficientParadigm>,
    checker: PathBuf,
    payload: Arc<[u8]>,
    request: Option<Arc<[u8]>>,
    candidate: Option<Arc<[u8]>>,
    controls: Box<[ControlRequest]>,
    instrument: bool,
    structural_work: usize,
    exact_work: usize,
    execution: Result<Arc<execution::Plan>>,
}

impl NativeChecked {
    pub fn edition(&self) -> Edition {
        self.context.edition()
    }
    fn new(
        prepared: Prepared,
        response: &runtime::Response,
        instrument: bool,
        controls: &[ControlRequest],
    ) -> Result<Self> {
        if prepared.edition != response.context.edition() {
            return Err(Error::new(
                "edition",
                "native decision belongs to another edition",
            ));
        }
        let checked_controls = response.mode == Mode::ControlRequest;
        if checked_controls == controls.is_empty() {
            return Err(Error::format(
                "native hierarchy decision has different control obligations",
            ));
        }
        Ok(Self {
            context: response.context,
            coefficient_paradigm: response.paradigm,
            coefficient_inclusion_source: response.inclusion_source,
            checker: response.checker.clone(),
            payload: prepared.payload,
            request: prepared.request,
            candidate: prepared.candidate,
            controls: controls.into(),
            instrument,
            structural_work: response.work,
            exact_work: response.exact_work,
            execution: prepared.execution,
        })
    }
    pub fn payload(&self) -> &[u8] {
        &self.payload
    }
    /// Explicit coefficient paradigm from this native decision.
    pub fn coefficient_paradigm(&self) -> Option<CoefficientParadigm> {
        self.coefficient_paradigm
    }

    /// Source domain of the canonical inclusion recorded by the fresh decision.
    pub fn coefficient_inclusion_source(&self) -> Option<CoefficientParadigm> {
        self.coefficient_inclusion_source
    }

    pub(crate) fn control_requests(&self) -> &[ControlRequest] {
        &self.controls
    }

    /// Canonical path used for this invocation, not a binary attestation.
    /// It is retained without resolving the configured path again.
    pub fn checker(&self) -> &Path {
        &self.checker
    }
    pub fn request(&self) -> Option<&[u8]> {
        self.request.as_deref()
    }
    pub fn candidate(&self) -> Option<&[u8]> {
        self.candidate.as_deref()
    }
    /// Whether the fresh native check covered preparation and ordered readout.
    pub fn is_instrument(&self) -> bool {
        self.instrument
    }
    pub fn structural_work(&self) -> usize {
        self.structural_work
    }
    pub fn exact_work(&self) -> usize {
        self.exact_work
    }

    fn execution(&self) -> Result<&execution::Plan> {
        self.execution
            .as_ref()
            .map(Arc::as_ref)
            .map_err(Clone::clone)
    }
}

impl Kernel {
    /// Check all actual QIRF leaves natively, without invoking Rust acceptance.
    pub fn inspect_native(&self, payload: &[u8]) -> Result<NativeChecked> {
        let decoded = bridge::decode(payload)?;
        let mut prepared = Prepared::new(self.edition, payload, None, None, false);
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::Inspect,
            prepared.view(&[]).as_deref(),
        )?;
        validate_leaves(&decoded.value, &response.indices)?;
        NativeChecked::new(prepared, &response, false, &[])
    }

    /// Native original-QIRF/request checking, including phase-fixed Fourier H.
    pub fn check_against_native(&self, payload: &[u8], request: &[u8]) -> Result<NativeChecked> {
        self.check_against_native_with_controls(payload, request, &[], None)
    }

    /// Check the actual and requested pure hierarchy under an explicit coefficient paradigm.
    pub fn check_against_native_in_paradigm(
        &self,
        payload: &[u8],
        request: &[u8],
        paradigm: CoefficientParadigm,
    ) -> Result<NativeChecked> {
        self.check_against_native_with_controls(payload, request, &[], Some(paradigm))
    }

    /// Recheck a live, explicitly admitted R₃ hierarchy under canonical inclusion.
    /// The fresh decision covers the same artifact, exact request, controls,
    /// and retained execution plan.
    pub fn check_r3_inclusion_native(&self, source: &NativeChecked) -> Result<NativeChecked> {
        if source.edition() != self.edition {
            return Err(Error::new(
                "edition",
                "R_3 inclusion needs the source edition",
            ));
        }
        if source.coefficient_paradigm() != Some(CoefficientParadigm::R3)
            || source.context.scope() != super::native_packet::Scope::Execution
        {
            return Err(Error::new(
                "coefficient_domain",
                "canonical inclusion needs a live explicit R_3 hierarchy admission",
            ));
        }
        let request = source
            .request()
            .ok_or_else(|| Error::format("R_3 inclusion needs the original hierarchy request"))?;
        let execution = source.execution.as_ref().map_err(Clone::clone)?;
        let prepared = Prepared {
            edition: source.edition(),
            payload: Arc::clone(&source.payload),
            request: source.request.clone(),
            candidate: source.candidate.clone(),
            execution: Ok(Arc::clone(execution)),
        };
        let coefficient = Some(CoefficientCheck::IncludeR3);
        if source.is_instrument() {
            let decoded = bridge::decode_instrument(source.payload(), request)?;
            return self.check_prepared_instrument(prepared, decoded, coefficient);
        }
        let controls = source.control_requests();
        let decoded = bridge::decode_with_controls(source.payload(), request, controls)?;
        self.check_prepared_hierarchy(prepared, decoded, controls, coefficient)
    }

    pub(crate) fn check_against_native_with_controls(
        &self,
        payload: &[u8],
        request: &[u8],
        controls: &[ControlRequest],
        paradigm: Option<CoefficientParadigm>,
    ) -> Result<NativeChecked> {
        let decoded = bridge::decode_with_controls(payload, request, controls)?;
        let prepared = Prepared::new(self.edition, payload, Some(request), None, false);
        let coefficient = paradigm.map(CoefficientCheck::Membership);
        self.check_prepared_hierarchy(prepared, decoded, controls, coefficient)
    }

    fn check_prepared_hierarchy(
        &self,
        mut prepared: Prepared,
        decoded: bridge::BoundDecoded,
        controls: &[ControlRequest],
        coefficient: Option<CoefficientCheck>,
    ) -> Result<NativeChecked> {
        let mode = if decoded.fourier_width.is_some() {
            Mode::Fourier
        } else if controls.is_empty() {
            Mode::Request
        } else {
            Mode::ControlRequest
        };
        let view = prepared.view(controls);
        if let (Some(_), Err(error)) = (coefficient, &prepared.execution) {
            return Err(error.clone());
        }
        if !controls.is_empty() && view.is_none() {
            return Err(Error::format(
                "hierarchy source control requires a comparable execution view",
            ));
        }
        let response = runtime::check_with_coefficient(
            &self.executable,
            self.edition,
            decoded.bridge,
            mode,
            view.as_deref(),
            coefficient,
        )?;
        validate_leaves(&decoded.actual, &response.indices)?;
        if let Some(width) = decoded.fourier_width {
            validate_hadamards(&decoded.actual, width, response.pairs.clone())?;
        } else {
            validate_pairs(
                &decoded.actual,
                &decoded.request,
                &decoded.pairs,
                response.pairs.clone(),
            )?;
        }
        NativeChecked::new(prepared, &response, false, controls)
    }

    /// Native composed initialization, finite circuit request and readout.
    pub fn check_instrument_native(&self, payload: &[u8], request: &[u8]) -> Result<NativeChecked> {
        self.check_instrument_native_with_coefficient(payload, request, None)
    }

    /// Check the instrument and its independent circuit request in the selected domain.
    pub fn check_instrument_native_in_paradigm(
        &self,
        payload: &[u8],
        request: &[u8],
        paradigm: CoefficientParadigm,
    ) -> Result<NativeChecked> {
        self.check_instrument_native_with_coefficient(
            payload,
            request,
            Some(CoefficientCheck::Membership(paradigm)),
        )
    }

    fn check_instrument_native_with_coefficient(
        &self,
        payload: &[u8],
        request: &[u8],
        coefficient: Option<CoefficientCheck>,
    ) -> Result<NativeChecked> {
        let decoded = bridge::decode_instrument(payload, request)?;
        let prepared = Prepared::new(self.edition, payload, Some(request), None, true);
        self.check_prepared_instrument(prepared, decoded, coefficient)
    }

    fn check_prepared_instrument(
        &self,
        mut prepared: Prepared,
        decoded: bridge::InstrumentDecoded,
        coefficient: Option<CoefficientCheck>,
    ) -> Result<NativeChecked> {
        let view = prepared.view(&[]);
        if let (Some(_), Err(error)) = (coefficient, &prepared.execution) {
            return Err(error.clone());
        }
        let response = runtime::check_with_coefficient(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::Instrument,
            view.as_deref(),
            coefficient,
        )?;
        validate_leaves(&decoded.pure.actual, &response.indices)?;
        validate_pairs(
            &decoded.pure.actual,
            &decoded.pure.request,
            &decoded.pure.pairs,
            response.pairs.clone(),
        )?;
        NativeChecked::new(prepared, &response, true, &[])
    }

    /// Native named-QPE provider, schedule and exact H checks. No production
    /// verification authority, source theorem or external schema is enabled.
    pub fn check_qpe_instrument_native(
        &self,
        payload: &[u8],
        request: &[u8],
        candidate: &[u8],
    ) -> Result<NativeChecked> {
        let decoded = bridge::decode_qpe_instrument(payload, request, candidate)?;
        let mut prepared =
            Prepared::new(self.edition, payload, Some(request), Some(candidate), true);
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::QpeInstrument,
            prepared.view(&[]).as_deref(),
        )?;
        validate_leaves(&decoded.provider.actual, &response.indices)?;
        validate_pairs(
            &decoded.provider.actual,
            &decoded.provider.request,
            &decoded.provider.pairs,
            response.pairs.clone(),
        )?;
        let returned: std::collections::BTreeSet<_> = response.hadamards.iter().copied().collect();
        if returned.len() != response.hadamards.len() || returned != decoded.hadamards {
            return Err(Error::format(
                "runtime omitted, duplicated or substituted QPE Hadamard obligations",
            ));
        }
        for &index in &response.hadamards {
            validate_hadamards(&decoded.provider.actual, 1, vec![index])?;
        }
        NativeChecked::new(prepared, &response, true, &[])
    }
}

fn validate_leaves(value: &Value, indices: &[usize]) -> Result<()> {
    let proofs = value.field("proofs")?.array()?;
    let mut seen = vec![false; proofs.len()];
    for &index in indices {
        let proof = proofs
            .get(index)
            .ok_or_else(|| Error::format("runtime returned an invalid proof index"))?;
        if seen[index] || proof.field("rule")?.field("tag")?.text()? != "finite" {
            return Err(Error::format(
                "runtime returned duplicate or non-finite proof index",
            ));
        }
        seen[index] = true;
    }
    for (index, proof) in proofs.iter().enumerate() {
        if proof.field("rule")?.field("tag")?.text()? == "finite" && !seen[index] {
            return Err(Error::format(
                "runtime omitted a finite reconstruction obligation",
            ));
        }
    }
    Ok(())
}

fn reconstruct(
    kernel: &super::native::Kernel,
    value: &Value,
    indices: Vec<usize>,
    budget: &mut Budget,
) -> Result<Vec<(usize, CheckedSerializedUnitaryLeaf)>> {
    let proofs = value.field("proofs")?.array()?;
    let definitions = value.field("definitions")?.array()?;
    let meanings = value.field("meanings")?.array()?;
    let mut leaves = Vec::with_capacity(indices.len());
    let mut seen = vec![false; proofs.len()];
    for index in indices {
        let proof = proofs
            .get(index)
            .ok_or_else(|| Error::format("runtime returned an invalid proof index"))?;
        if seen[index] || proof.field("rule")?.field("tag")?.text()? != "finite" {
            return Err(Error::format(
                "runtime returned duplicate or non-finite proof index",
            ));
        }
        seen[index] = true;
        let definition = &definitions[bridge::number(proof.field("implementation")?)? as usize];
        let meaning = &meanings[bridge::number(proof.field("meaning")?)? as usize];
        let db = definition.field("body")?;
        let mb = meaning.field("body")?;
        if db.field("tag")?.text()? != "leaf" || mb.field("tag")?.text()? != "finite" {
            return Err(Error::new(
                "contract",
                "finite request does not name actual finite bodies",
            ));
        }
        let program = db.field("program")?.text()?.as_bytes();
        let description = mb.field("description")?.text()?.as_bytes();
        let boundary = boundary(definition.field("interface")?)?;
        let checked =
            check_serialized_with_kernel(kernel, program, &boundary, description, budget)?;
        leaves.push((index, checked));
    }
    // Every proof is checked by the pure pass, not just the root chain.
    for (index, proof) in proofs.iter().enumerate() {
        if proof.field("rule")?.field("tag")?.text()? == "finite" && !seen[index] {
            return Err(Error::format(
                "runtime omitted a finite reconstruction obligation",
            ));
        }
    }
    Ok(leaves)
}

/// A fresh checked match against caller-supplied meaning for the supported
/// conditional profile. Finite reconstruction retains its Rust correspondence
/// premise; this is not a complete production hierarchy or source guarantee.
#[derive(Debug)]
pub struct CheckedRequest {
    reconstruction: Reconstructed,
    request: Arc<[u8]>,
}

impl CheckedRequest {
    pub fn reconstruction(&self) -> &Reconstructed {
        &self.reconstruction
    }
    pub fn request(&self) -> &[u8] {
        &self.request
    }
}

impl Kernel {
    /// Check the same immutable artifact against an independent request.
    /// The caller must choose the request independently of the proposed IR;
    /// neither serialized success flags nor cached pair results are inputs.
    pub fn check_against(&self, payload: &[u8], request: &[u8]) -> Result<CheckedRequest> {
        let decoded = bridge::decode_request(payload, request)?;
        let mut prepared = Prepared::new(self.edition, payload, Some(request), None, false);
        let mode = if decoded.fourier_width.is_some() {
            Mode::Fourier
        } else {
            Mode::Request
        };
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            mode,
            prepared.view(&[]).as_deref(),
        )?;
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let leaves = reconstruct(
            &super::native::Kernel::new(&response.checker, response.context.edition()),
            &decoded.actual,
            response.indices,
            &mut budget,
        )?;
        if let Some(width) = decoded.fourier_width {
            validate_hadamards(&decoded.actual, width, response.pairs)?;
        } else {
            validate_pairs(
                &decoded.actual,
                &decoded.request,
                &decoded.pairs,
                response.pairs,
            )?;
        }
        Ok(CheckedRequest {
            reconstruction: Reconstructed::new(
                prepared,
                response.context,
                response.checker,
                leaves,
                response.work,
                response.exact_work,
                &budget,
            )?,
            request: Arc::from(request),
        })
    }
}

// Native v3 has already read and compared the exact matrices. This only checks
// transport coverage; a returned index or work count is not semantic evidence.
fn validate_pairs(
    actual: &Value,
    required: &Value,
    pairs: &[(usize, usize)],
    indices: Vec<usize>,
) -> Result<()> {
    let actual = actual.field("meanings")?.array()?;
    let required = required.field("meanings")?.array()?;
    let mut seen = vec![false; pairs.len()];
    for index in indices {
        let &(a, r) = pairs
            .get(index)
            .ok_or_else(|| Error::format("runtime returned invalid meaning pair index"))?;
        if seen[index] {
            return Err(Error::format(
                "runtime returned duplicate meaning pair index",
            ));
        }
        seen[index] = true;
        let a = actual[a].field("body")?;
        let r = required[r].field("body")?;
        if a.field("tag")?.text()? != "finite" || r.field("tag")?.text()? != "finite" {
            return Err(Error::format("runtime returned non-finite meaning pair"));
        }
    }
    for (i, &(a, r)) in pairs.iter().enumerate() {
        if actual[a].field("body")?.field("tag")?.text()? == "finite"
            && required[r].field("body")?.field("tag")?.text()? == "finite"
            && !seen[i]
        {
            return Err(Error::format(
                "runtime omitted finite meaning equality obligation",
            ));
        }
    }
    Ok(())
}

/// A composed initialization, pure circuit and readout report bound to the
/// caller's explicit request. All finite obligations have been reconstructed.
/// This experimental report is not a production `AcceptedProgram`, a source
/// preservation proof, or a proof of a named algorithm such as QPE.
#[derive(Debug)]
pub struct CheckedInstrument {
    reconstruction: Reconstructed,
    request: Arc<[u8]>,
}

impl CheckedInstrument {
    /// Retains the full immutable instrument payload, finite circuit leaves
    /// and work counts for the fresh composed check.
    pub fn reconstruction(&self) -> &Reconstructed {
        &self.reconstruction
    }
    pub fn request(&self) -> &[u8] {
        &self.request
    }
}

impl Kernel {
    /// Check initialization, the independently selected unitary equation and
    /// ordered readout together. No component success flag or cached report
    /// can be supplied in place of a fresh native check.
    pub fn check_instrument(&self, payload: &[u8], request: &[u8]) -> Result<CheckedInstrument> {
        let decoded = bridge::decode_instrument(payload, request)?;
        let mut prepared = Prepared::new(self.edition, payload, Some(request), None, true);
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::Instrument,
            prepared.view(&[]).as_deref(),
        )?;
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let leaves = reconstruct(
            &super::native::Kernel::new(&response.checker, response.context.edition()),
            &decoded.pure.actual,
            response.indices,
            &mut budget,
        )?;
        validate_pairs(
            &decoded.pure.actual,
            &decoded.pure.request,
            &decoded.pure.pairs,
            response.pairs,
        )?;
        Ok(CheckedInstrument {
            reconstruction: Reconstructed::new(
                prepared,
                response.context,
                response.checker,
                leaves,
                response.work,
                response.exact_work,
                &budget,
            )?,
            request: Arc::from(request),
        })
    }

    /// Fresh named-QPE component checking against an independently chosen
    /// provider/layout request and an untrusted structural candidate. All
    /// finite equations, provider pairs and phase-fixed H roles are discharged
    /// under one exact budget. This is not production verification authority
    /// or a source-preservation theorem; the audited native runtime and Rust
    /// finite adapter remain explicit correspondence premises.
    pub fn check_qpe_instrument(
        &self,
        payload: &[u8],
        request: &[u8],
        candidate: &[u8],
    ) -> Result<CheckedQpeInstrument> {
        let decoded = bridge::decode_qpe_instrument(payload, request, candidate)?;
        let mut prepared =
            Prepared::new(self.edition, payload, Some(request), Some(candidate), true);
        let response = runtime::check(
            &self.executable,
            self.edition,
            decoded.bridge,
            Mode::QpeInstrument,
            prepared.view(&[]).as_deref(),
        )?;
        let mut budget = Budget::new(DEFAULT_EXACT_WORK);
        let leaves = reconstruct(
            &super::native::Kernel::new(&response.checker, response.context.edition()),
            &decoded.provider.actual,
            response.indices,
            &mut budget,
        )?;
        validate_pairs(
            &decoded.provider.actual,
            &decoded.provider.request,
            &decoded.provider.pairs,
            response.pairs,
        )?;
        let returned: std::collections::BTreeSet<_> = response.hadamards.iter().copied().collect();
        if returned.len() != response.hadamards.len() || returned != decoded.hadamards {
            return Err(Error::format(
                "runtime omitted, duplicated or substituted QPE Hadamard obligations",
            ));
        }
        for index in response.hadamards {
            validate_hadamards(&decoded.provider.actual, 1, vec![index])?;
        }
        Ok(CheckedQpeInstrument {
            instrument: CheckedInstrument {
                reconstruction: Reconstructed::new(
                    prepared,
                    response.context,
                    response.checker,
                    leaves,
                    response.work,
                    response.exact_work,
                    &budget,
                )?,
                request: Arc::from(request),
            },
            candidate: Arc::from(candidate),
        })
    }
}

/// Checked named-QPE component report with a distinct independent provider
/// request and retained candidate bytes. The contained instrument supports the
/// existing bounded numerical execution/sampling APIs; no external schema,
/// production `AcceptedProgram`, or source theorem is created.
#[derive(Debug)]
pub struct CheckedQpeInstrument {
    instrument: CheckedInstrument,
    candidate: Arc<[u8]>,
}

impl CheckedQpeInstrument {
    pub fn instrument(&self) -> &CheckedInstrument {
        &self.instrument
    }
    pub fn candidate(&self) -> &[u8] {
        &self.candidate
    }
}

/// Transport coverage only. The native checker has reconstructed original QIRF
/// against mathematical H, never a producer-supplied replacement target.
fn validate_hadamards(value: &Value, width: usize, indices: Vec<usize>) -> Result<()> {
    if !(1..=8).contains(&width) || indices.len() != width {
        return Err(Error::format(
            "runtime omitted Fourier Hadamard obligations",
        ));
    }
    let definitions = value.field("definitions")?.array()?;
    let mut seen = vec![false; definitions.len()];
    for index in indices {
        let d = definitions
            .get(index)
            .ok_or_else(|| Error::format("runtime returned invalid H definition index"))?;
        if seen[index] || d.field("body")?.field("tag")?.text()? != "leaf" {
            return Err(Error::format(
                "runtime returned duplicate or non-leaf H index",
            ));
        }
        seen[index] = true;
    }
    Ok(())
}

fn legacy(value: &Value) -> Result<BasisType> {
    let mut stack = Vec::new();
    for atom in value.array()?.iter().rev() {
        match atom.field("tag")?.text()? {
            "unit" => stack.push(BasisType::Unit),
            "bit" => stack.push(BasisType::Bit),
            "bits" => stack.push(BasisType::Bits(bridge::number(atom.field("width")?)?)),
            "tuple" => {
                let arity = bridge::number(atom.field("arity")?)? as usize;
                if arity < 2 || arity > stack.len() {
                    return Err(Error::format("invalid finite type tree"));
                }
                let first = stack.pop().unwrap();
                let second = stack.pop().unwrap();
                let ty = if arity == 2 {
                    BasisType::pair(first, second)
                } else {
                    let mut fields = vec![first, second];
                    fields.extend((2..arity).map(|_| stack.pop().unwrap()));
                    BasisType::Tuple(fields)
                };
                stack.push(ty);
            }
            _ => {
                return Err(Error::new(
                    "contract",
                    "finite boundary requires an explicit legacy type",
                ));
            }
        }
    }
    if stack.len() != 1 {
        return Err(Error::format(
            "finite boundary is not one complete type tree",
        ));
    }
    Ok(stack.pop().unwrap())
}

fn boundary(value: &Value) -> Result<UnitaryBoundary> {
    let port = |side: &Value| -> Result<(BasisType, QuantumPort)> {
        let ports = side.field("quantum")?.array()?;
        if ports.len() != 1 || !side.field("classical")?.array()?.is_empty() {
            return Err(Error::new(
                "contract",
                "finite unitary request requires unary quantum endpoints",
            ));
        }
        let p = &ports[0];
        let ty = legacy(p.field("basis")?)?;
        let bits = ty.bits().map_err(contract_error)?;
        let wires = p
            .field("axes")?
            .array()?
            .iter()
            .map(|v| bridge::number(v).map(WireId))
            .collect::<Result<_>>()?;
        Ok((
            ty,
            QuantumPort {
                token: TokenId(bridge::number(p.field("owner")?)?),
                wires,
                shape: BasisShape { bits: bits as u8 },
            },
        ))
    };
    let (input_type, input) = port(value.field("inputs")?)?;
    let (output_type, output) = port(value.field("outputs")?)?;
    if input_type != output_type {
        return Err(Error::new("contract", "finite endpoint type trees differ"));
    }
    UnitaryBoundary::new(input_type, input, output)
}
