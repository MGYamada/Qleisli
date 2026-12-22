//! Bounded floating-point interpretation of retained, freshly checked actual IR.
//! This adapter does not issue evidence or use requested meanings as a program.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use super::super::json;
use super::{
    CheckedInstrument, CheckedRequest, Error, Matrix, NativeChecked, Result, Value, bridge,
};
use crate::interchange::native::CoefficientParadigm;
use crate::interchange::process::ProjectRequests;
use crate::sim::RandomSource;
use std::collections::BTreeMap;

/// Explicit execution bounds, independent of the acceptance checker budgets.
#[derive(Clone, Copy, Debug)]
pub struct ExecutionLimits {
    /// Peak aggregate complex cells owned by execution, including work buffers
    /// and all returned branches. The caller's input slice is excluded.
    pub max_amplitudes: usize,
    /// Definition visits and coefficient work. Repeats spend work per iteration.
    /// Each exact phase request costs one step before dispatch in addition to
    /// wide adjoint work. Consecutive hits on the last verified rotation
    /// within one execution issue no request.
    pub max_steps: usize,
}

/// Quantum basis varies fastest; reference index is the outer dimension.
/// Coefficients are `[real, imaginary]`, without normalization or phase removal.
#[derive(Debug)]
pub struct StateVector {
    pub amplitudes: Vec<[f64; 2]>,
    pub quantum_bits: usize,
    pub reference_dimension: usize,
    pub steps: usize,
}

/// Every measurement outcome, including zero branches, in actual pack order.
/// Within each branch the residual quantum basis varies before the reference.
#[derive(Debug)]
pub struct InstrumentBranches {
    pub branches: Vec<Vec<[f64; 2]>>,
    pub measured_bits: usize,
    pub residual_quantum_bits: usize,
    pub reference_dimension: usize,
    pub steps: usize,
}

/// Bounds for fresh shots, independent of acceptance and transport limits.
#[derive(Clone, Copy, Debug)]
pub struct SamplingLimits {
    /// The requested number of shots must be positive and no greater than this.
    pub max_shots: usize,
    /// Work is shared by all shots, including phase requests and input/branch
    /// normalization. Each shot starts without a cached phase decision.
    /// Amplitudes include the normalized input, retained shot states, execution
    /// work buffers and one complex-cell allowance per temporary real weight.
    pub execution: ExecutionLimits,
}

/// One actual packed outcome and its normalized joint residual/reference state.
#[derive(Debug)]
pub struct InstrumentSample {
    /// Low-bit-first integer in the same actual pack order as `execute`.
    pub outcome: usize,
    /// Numerically normalized Born probability for this complete outcome.
    pub probability: f64,
    pub amplitudes: Vec<[f64; 2]>,
}

#[derive(Debug)]
pub struct InstrumentSamples {
    pub shots: Vec<InstrumentSample>,
    pub measured_bits: usize,
    pub residual_quantum_bits: usize,
    pub reference_dimension: usize,
    /// The supplied input's finite positive squared norm, before normalization.
    pub input_norm_squared: f64,
    pub steps: usize,
}

/// A failed batch returns no partial result; earlier shots may have consumed RNG
/// words. RNG errors retain the caller's original error value.
#[derive(Debug)]
pub enum SamplingError<E> {
    Execution(Error),
    RandomSource(E),
    Numerical(&'static str),
}

impl<E> From<Error> for SamplingError<E> {
    fn from(error: Error) -> Self {
        Self::Execution(error)
    }
}
impl<E: std::fmt::Display> std::fmt::Display for SamplingError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Execution(error) => error.fmt(f),
            Self::RandomSource(error) => write!(f, "random source failed: {error}"),
            Self::Numerical(reason) => write!(f, "numerical sampling failure: {reason}"),
        }
    }
}
impl<E: std::error::Error + 'static> std::error::Error for SamplingError<E> {}

fn unsupported(message: impl Into<String>) -> Error {
    Error::new("unsupported", message)
}
fn invalid(message: impl Into<String>) -> Error {
    Error::new("execution", message)
}
fn index(v: &Value) -> Result<usize> {
    Ok(bridge::number(v)? as usize)
}
fn width_dimension(width: usize) -> Result<usize> {
    1usize
        .checked_shl(u32::try_from(width).map_err(|_| Error::limit("execution width overflow"))?)
        .ok_or_else(|| Error::limit("execution dimension overflow"))
}
fn product(a: usize, b: usize) -> Result<usize> {
    a.checked_mul(b)
        .ok_or_else(|| Error::limit("execution size/work overflow"))
}
fn wires(side: &Value) -> Result<Vec<usize>> {
    side.field("quantum")?
        .array()?
        .iter()
        .flat_map(|p| match p.field("axes").and_then(Value::array) {
            Ok(a) => a.iter().map(index).collect::<Vec<_>>(),
            Err(e) => vec![Err(e)],
        })
        .collect()
}
fn quantum_only(side: &Value) -> Result<()> {
    if side.field("classical")?.array()?.is_empty() {
        Ok(())
    } else {
        Err(unsupported(
            "reference execution requires quantum-only circuit endpoints",
        ))
    }
}
fn owner_axis(side: &Value, owner: usize) -> Result<usize> {
    let mut offset = 0;
    for p in side.field("quantum")?.array()? {
        let axes = p.field("axes")?.array()?;
        if index(p.field("owner")?)? == owner {
            if axes.len() != 1 {
                return Err(unsupported("phase/measurement target must be one Bit"));
            }
            return Ok(offset);
        }
        offset += axes.len();
    }
    Err(invalid("actual target owner absent from its interface"))
}
fn positions(from: &[usize], to: &[usize]) -> Result<Vec<usize>> {
    to.iter()
        .map(|axis| {
            from.iter()
                .position(|x| x == axis)
                .ok_or_else(|| invalid("actual axis absent from its input interface"))
        })
        .collect()
}
fn permutation(map: Vec<usize>, width: usize) -> Result<Vec<usize>> {
    let mut sorted = map.clone();
    sorted.sort_unstable();
    if sorted != (0..width).collect::<Vec<_>>() {
        return Err(invalid(
            "actual execution map is not a complete permutation",
        ));
    }
    Ok(map)
}
fn finite(values: &[[f64; 2]]) -> Result<()> {
    if values.iter().flatten().all(|x| x.is_finite()) {
        Ok(())
    } else {
        Err(invalid("execution coefficients must remain finite"))
    }
}
fn zeroes(cells: usize) -> Result<Vec<[f64; 2]>> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(cells)
        .map_err(|_| Error::limit("cannot allocate bounded execution amplitudes"))?;
    result.resize(cells, [0.0, 0.0]);
    Ok(result)
}
struct Work {
    limits: ExecutionLimits,
    spent: usize,
    #[cfg(qleisli_wide_rinf_gmp)]
    phase_checker: Option<crate::interchange::native::Kernel>,
    #[cfg(qleisli_wide_rinf_gmp)]
    paradigm: Option<CoefficientParadigm>,
    // Cache only the current execution's native phase decision.
    #[cfg(qleisli_wide_rinf_gmp)]
    last_verified_rotation: Option<crate::interchange::native::VerifiedPhase>,
}
impl Work {
    fn new(limits: ExecutionLimits) -> Self {
        Self {
            limits,
            spent: 0,
            #[cfg(qleisli_wide_rinf_gmp)]
            phase_checker: None,
            #[cfg(qleisli_wide_rinf_gmp)]
            paradigm: None,
            #[cfg(qleisli_wide_rinf_gmp)]
            last_verified_rotation: None,
        }
    }

    fn for_checked(
        limits: ExecutionLimits,
        checker: &std::path::Path,
        edition: crate::edition::Edition,
        paradigm: Option<CoefficientParadigm>,
    ) -> Self {
        let work = Self::new(limits);
        #[cfg(qleisli_wide_rinf_gmp)]
        {
            Self {
                phase_checker: Some(crate::interchange::native::Kernel::new(checker, edition)),
                paradigm,
                ..work
            }
        }
        #[cfg(not(qleisli_wide_rinf_gmp))]
        {
            let _ = (checker, edition, paradigm);
            work
        }
    }

    fn charge(&mut self, amount: usize) -> Result<()> {
        crate::frontend::work::execution(self.limits.max_steps, self.spent, amount);
        self.spent = self
            .spent
            .checked_add(amount)
            .filter(|n| *n <= self.limits.max_steps)
            .ok_or_else(|| Error::limit("reference execution work exhausted"))?;
        Ok(())
    }
    fn cells(&self, amount: usize) -> Result<()> {
        if amount > self.limits.max_amplitudes {
            Err(Error::limit("reference execution amplitude limit exceeded"))
        } else {
            Ok(())
        }
    }
}

fn phase_rotation(work: &mut Work, j: usize, k: usize, inverse: bool) -> Result<[f64; 2]> {
    let exponent = k as u32;
    let numerator = 1u64
        .checked_shl(exponent)
        .map_or(j as u64, |denominator| j as u64 % denominator);
    #[cfg(qleisli_wide_rinf_gmp)]
    if work.paradigm == Some(CoefficientParadigm::RInfinity)
        || (work.paradigm.is_none() && wide_adjoint_bits(numerator, k, inverse) != 0)
    {
        check_exact_phase(work, numerator, k, inverse)?;
    }
    #[cfg(not(qleisli_wide_rinf_gmp))]
    let _ = work;
    Ok(phase_amplitudes(numerator, exponent, inverse))
}

fn phase_amplitudes(numerator: u64, exponent: u32, inverse: bool) -> [f64; 2] {
    // Scale by a normal power first so a subnormal result can survive.
    let first = exponent.min(1022);
    let angle = std::f64::consts::TAU
        * numerator as f64
        * 2_f64.powi(-(first as i32))
        * 2_f64.powi(-((exponent - first) as i32));
    let (im, re) = angle.sin_cos();
    [re, if inverse { -im } else { im }]
}

/// Charge the reflected key only when its reduced width exceeds 64 bits.
#[cfg(qleisli_wide_rinf_gmp)]
fn wide_adjoint_bits(j: u64, k: usize, inverse: bool) -> usize {
    let reduced = k.saturating_sub(j.trailing_zeros() as usize);
    if inverse && j != 0 && reduced > 65 {
        reduced - 1
    } else {
        0
    }
}

#[cfg(qleisli_wide_rinf_gmp)]
fn check_exact_phase(work: &mut Work, j: u64, k: usize, inverse: bool) -> Result<()> {
    use qleisli_rinf_gmp::{DyadicRotation, Error as ScalarError};
    let numerator =
        u32::try_from(j).map_err(|_| invalid("phase numerator exceeds the structural word"))?;
    let exponent = u32::try_from(k)
        .map_err(|_| Error::limit("execution phase exponent exceeds the sparse bound"))?;
    if work
        .last_verified_rotation
        .is_some_and(|verified| verified.parameters() == (numerator, exponent, inverse))
    {
        return Ok(());
    }
    // Reserve the request before constructing its wire or contacting Lean.
    work.charge(1)?;
    work.charge(product(2, wide_adjoint_bits(j, k, inverse))?)?;
    let scalar_error = |error| match error {
        ScalarError::Capacity => Error::limit("wide execution phase exceeded its capacity"),
        ScalarError::InvalidWire => invalid("wide execution phase failed exact reduction"),
    };
    let wire = DyadicRotation::new(numerator, exponent, inverse)
        .and_then(|rotation| rotation.encode_bytes())
        .map_err(scalar_error)?;
    let checker = work.phase_checker.as_ref().ok_or_else(|| {
        Error::new(
            "kernel",
            "wide execution requires the checker that accepted the program",
        )
    })?;
    work.last_verified_rotation =
        Some(checker.check_phase_computation(numerator, exponent, inverse, &wire)?);
    Ok(())
}

mod plan;
#[cfg(test)]
use plan::Node;
pub(super) use plan::Plan;
use plan::{InstrumentPlan, Op, Program};

// Materialize actual finite descriptions as untrusted candidate matrices.
// Every selected proof must subsequently pass the fresh whole-artifact native
// check, including original QIRF equality and complete obligation coverage.
// This performs no Rust IR verification, equality or isometry acceptance.
fn proposed_matrices(actual: &Value, indices: &[usize]) -> Result<BTreeMap<usize, Matrix>> {
    let proofs = actual.field("proofs")?.array()?;
    let definitions = actual.field("definitions")?.array()?;
    let meanings = actual.field("meanings")?.array()?;
    let mut budget = crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK);
    let mut matrices = BTreeMap::new();
    for &proof_index in indices {
        let proof = proofs
            .get(proof_index)
            .ok_or_else(|| invalid("missing native finite proof"))?;
        let implementation = index(proof.field("implementation")?)?;
        let definition = definitions
            .get(implementation)
            .ok_or_else(|| invalid("missing native finite definition"))?;
        let meaning = meanings
            .get(index(proof.field("meaning")?)?)
            .ok_or_else(|| invalid("missing native finite meaning"))?;
        if definition.field("body")?.field("tag")?.text()? != "leaf"
            || meaning.field("body")?.field("tag")?.text()? != "finite"
        {
            return Err(invalid(
                "native finite proof no longer names actual finite bodies",
            ));
        }
        let matrix = super::super::finite_matrix::decode(
            meaning
                .field("body")?
                .field("description")?
                .text()?
                .as_bytes(),
            &mut budget,
        )?;
        // Repeated proofs need no Rust equality decision: native acceptance
        // must check every one against the same original body.
        matrices.entry(implementation).or_insert(matrix);
    }
    Ok(matrices)
}

impl Program {
    fn apply(&self, state: &mut Vec<[f64; 2]>, work: &mut Work) -> Result<()> {
        let mut scratch = zeroes(state.len())?;
        let mut stack = Vec::new();
        reserve_tasks(&mut stack, 1, work)?;
        stack.push(Task {
            node: self.root,
            offset: 0,
            mask: 0,
            value: 0,
            inverse: false,
            repetitions: 1,
        });
        while let Some(mut task) = stack.pop() {
            if task.repetitions == 0 {
                continue;
            }
            work.charge(1)?;
            task.repetitions -= 1;
            if task.repetitions != 0 {
                reserve_tasks(&mut stack, 1, work)?;
                stack.push(task);
            }
            task.repetitions = 1;
            let node = self
                .nodes
                .get(task.node)
                .ok_or_else(|| invalid("missing execution node"))?;
            let push = |stack: &mut Vec<Task>, node, offset, inverse| {
                stack.push(Task {
                    node,
                    offset,
                    inverse,
                    ..task
                })
            };
            match &node.op {
                Op::Sequence(children) => {
                    reserve_tasks(&mut stack, children.len(), work)?;
                    if task.inverse {
                        for child in children {
                            push(&mut stack, *child, task.offset, true);
                        }
                    } else {
                        for child in children.iter().rev() {
                            push(&mut stack, *child, task.offset, false);
                        }
                    }
                }
                Op::Tensor(left, right) => {
                    reserve_tasks(&mut stack, 2, work)?;
                    let left_width = self
                        .nodes
                        .get(*left)
                        .ok_or_else(|| invalid("missing tensor child"))?
                        .width;
                    let right_offset = task
                        .offset
                        .checked_add(left_width)
                        .ok_or_else(|| Error::limit("execution offset overflow"))?;
                    push(&mut stack, *right, right_offset, task.inverse);
                    push(&mut stack, *left, task.offset, task.inverse);
                }
                Op::Repeat(child, count) => {
                    if *count != 0 {
                        reserve_tasks(&mut stack, 1, work)?;
                        stack.push(Task {
                            node: *child,
                            repetitions: *count,
                            ..task
                        });
                    }
                }
                Op::Inverse(child) => {
                    reserve_tasks(&mut stack, 1, work)?;
                    push(&mut stack, *child, task.offset, !task.inverse);
                }
                Op::Control(child, polarity) => {
                    reserve_tasks(&mut stack, 1, work)?;
                    let bit = width_dimension(task.offset)?;
                    stack.push(Task {
                        node: *child,
                        offset: task.offset + 1,
                        mask: task.mask | bit,
                        value: if *polarity {
                            task.value | bit
                        } else {
                            task.value
                        },
                        ..task
                    });
                }
                Op::Permutation(map) => {
                    work.charge(state.len())?;
                    let local_mask = (width_dimension(node.width)? - 1) << task.offset;
                    for (i, amplitude) in state.iter().enumerate() {
                        let mut output = i;
                        if task.active(i) {
                            output &= !local_mask;
                            for (to, from) in map.iter().enumerate() {
                                let (to, from) = if task.inverse {
                                    (*from, to)
                                } else {
                                    (to, *from)
                                };
                                output |= ((i >> (task.offset + from)) & 1) << (task.offset + to);
                            }
                        }
                        scratch[output] = *amplitude;
                    }
                    std::mem::swap(state, &mut scratch);
                }
                Op::Phase { target, j, k } => {
                    work.charge(state.len())?;
                    let phase = phase_rotation(work, *j, *k, task.inverse)?;
                    for (i, amplitude) in state.iter_mut().enumerate() {
                        if task.active(i) && i & width_dimension(task.offset + target)? != 0 {
                            *amplitude = multiply(*amplitude, phase);
                        }
                    }
                    finite(state)?;
                }
                Op::Leaf(matrix) => {
                    let dimension = width_dimension(node.width)?;
                    if matrix.rows() != dimension || matrix.cols() != dimension {
                        return Err(invalid(
                            "finite matrix dimension disagrees with actual node",
                        ));
                    }
                    work.charge(product(state.len(), dimension)?)?;
                    let mask = (dimension - 1) << task.offset;
                    for (output, result) in scratch.iter_mut().enumerate() {
                        if !task.active(output) {
                            *result = state[output];
                            continue;
                        }
                        let row = (output & mask) >> task.offset;
                        *result = [0.0, 0.0];
                        for col in 0..dimension {
                            let (r, c) = if task.inverse { (col, row) } else { (row, col) };
                            let [a, b, c, d] = matrix.entries()[r * dimension + c]
                                .dyadics()
                                .map(|(n, exponent)| n as f64 / 2_f64.powi(exponent as i32));
                            let re = a + b * std::f64::consts::SQRT_2;
                            let im = c + d * std::f64::consts::SQRT_2;
                            let term = multiply(
                                state[(output & !mask) | (col << task.offset)],
                                [re, if task.inverse { -im } else { im }],
                            );
                            result[0] += term[0];
                            result[1] += term[1];
                        }
                    }
                    finite(&scratch)?;
                    std::mem::swap(state, &mut scratch);
                }
            }
        }
        Ok(())
    }
}
#[derive(Clone, Copy)]
struct Task {
    node: usize,
    offset: usize,
    mask: usize,
    value: usize,
    inverse: bool,
    repetitions: usize,
}
// Each pending task requires at least one later charged node visit. Reserve
// its metadata only when that lower bound fits the remaining work budget.
fn reserve_tasks(stack: &mut Vec<Task>, additional: usize, work: &Work) -> Result<()> {
    if work
        .spent
        .checked_add(stack.len())
        .and_then(|n| n.checked_add(additional))
        .is_none_or(|n| n > work.limits.max_steps)
    {
        crate::frontend::work::execution(
            work.limits.max_steps,
            work.spent,
            stack.len().saturating_add(additional),
        );
        return Err(Error::limit(
            "pending execution tasks exceed remaining work",
        ));
    }
    stack
        .try_reserve_exact(additional)
        .map_err(|_| Error::limit("cannot allocate bounded execution tasks"))
}
impl Task {
    fn active(&self, basis: usize) -> bool {
        basis & self.mask == self.value
    }
}
fn multiply(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]
}
fn input_check(input: &[[f64; 2]], width: usize, reference: usize, work: &Work) -> Result<()> {
    if reference == 0 {
        return Err(invalid("reference dimension must be positive"));
    }
    let cells = product(width_dimension(width)?, reference)?;
    if input.len() != cells {
        return Err(invalid("input coefficients have the wrong dimension"));
    }
    work.cells(product(cells, 2)?)?;
    finite(input)
}

fn instrument_input_side(actual: &Value) -> Result<&Value> {
    let preparation = actual.field("preparation")?;
    match preparation.field("initializations")?.array()?.first() {
        Some(first) => first.field("interface")?.field("inputs"),
        None => preparation.field("outputs"),
    }
}

struct SamplingNorm {
    squared: f64,
    magnitude: f64,
}

fn sampling_norm(values: &[[f64; 2]]) -> std::result::Result<SamplingNorm, &'static str> {
    // Keep the sum of squares relative to the largest component seen so far.
    // Even when the squared norm is subnormal, the magnitude retains enough
    // precision to normalize the conditional state. Both need only one scan.
    let mut scale = 0.0;
    let mut sum = 0.0;
    for component in values.iter().flatten() {
        let value = component.abs();
        if !value.is_finite() {
            return Err("nonfinite amplitude");
        }
        if value > scale {
            sum = 1.0 + sum * (scale / value).powi(2);
            scale = value;
        } else if value > 0.0 {
            sum += (value / scale).powi(2);
        }
    }
    let squared = (sum * scale) * scale;
    if squared.is_finite() {
        Ok(SamplingNorm {
            squared,
            magnitude: scale * sum.sqrt(),
        })
    } else {
        Err("squared norm is not representable as finite f64")
    }
}

fn norm_tolerance(steps: usize) -> f64 {
    // A numerical alarm, not a certified forward-error bound. Unused configured
    // work grants no tolerance; even enormous executed work cannot mask 1e-3.
    (1.0 / (1_u64 << 40) as f64 + 16.0 * f64::EPSILON * steps as f64)
        .min(1.0 / (1_u64 << 20) as f64)
}

fn branch_weights<E>(
    branches: &[Vec<[f64; 2]>],
    steps: usize,
) -> std::result::Result<(Vec<SamplingNorm>, f64), SamplingError<E>> {
    let mut weights = Vec::new();
    weights
        .try_reserve_exact(branches.len())
        .map_err(|_| Error::limit("cannot allocate bounded branch weights"))?;
    let mut total = 0.0;
    for branch in branches {
        let norm = sampling_norm(branch).map_err(SamplingError::Numerical)?;
        total += norm.squared;
        weights.push(norm);
    }
    if !total.is_finite() || total <= 0.0 || (total - 1.0).abs() > norm_tolerance(steps) {
        return Err(SamplingError::Numerical(
            "complete branch norm differs from one",
        ));
    }
    Ok((weights, total))
}

fn choose_branch(weights: &[SamplingNorm], total: f64, word: u64) -> usize {
    let unit = (word >> 11) as f64 * (1.0 / (1_u64 << 53) as f64);
    // Rounding the product must not select an empty interval after the last
    // positive branch. `total` is positive/finite and weights are nonnegative.
    let target = (unit * total).min(f64::from_bits(total.to_bits() - 1));
    let mut cumulative = 0.0;
    for (index, weight) in weights.iter().enumerate() {
        cumulative += weight.squared;
        if target < cumulative {
            return index;
        }
    }
    // The caller computed total in this same order; no valid weight list can
    // reach here. Keep the failure explicit rather than inventing an outcome.
    weights.len()
}

impl CheckedRequest {
    /// Apply the retained actual circuit to finite unnormalized coefficients.
    /// No requested meaning is executed, and no execution result is evidence.
    pub fn execute(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        limits: ExecutionLimits,
    ) -> Result<StateVector> {
        let reconstructed = self.reconstruction();
        execute_pure(
            reconstructed.execution()?.pure()?,
            input,
            reference_dimension,
            Work::for_checked(
                limits,
                reconstructed.checker(),
                reconstructed.edition(),
                None,
            ),
        )
    }
}

fn execute_pure(
    program: &Program,
    input: &[[f64; 2]],
    reference_dimension: usize,
    mut work: Work,
) -> Result<StateVector> {
    input_check(input, program.inputs.len(), reference_dimension, &work)?;
    let mut amplitudes = zeroes(input.len())?;
    amplitudes.copy_from_slice(input);
    program.apply(&mut amplitudes, &mut work)?;
    Ok(StateVector {
        amplitudes,
        quantum_bits: program.outputs.len(),
        reference_dimension,
        steps: work.spent,
    })
}

fn execute_instrument(
    plan: &InstrumentPlan,
    input: &[[f64; 2]],
    reference_dimension: usize,
    mut work: Work,
) -> Result<InstrumentBranches> {
    let program = &plan.program;
    input_check(input, plan.input_axes.len(), reference_dimension, &work)?;
    let dimensions = width_dimension(program.inputs.len())?;
    let cells = product(dimensions, reference_dimension)?;
    work.cells(product(cells, 2)?)?;
    work.charge(plan.fresh_axes.len())?;
    work.charge(cells)?;
    let mut state = zeroes(cells)?;
    let input_dimension = width_dimension(plan.input_axes.len())?;
    for (i, coefficient) in input.iter().enumerate() {
        let basis = i % input_dimension;
        let prepared = plan
            .input_positions
            .iter()
            .enumerate()
            .fold(0, |out, (j, position)| {
                out | (((basis >> j) & 1) << position)
            });
        state[(i / input_dimension) * dimensions + prepared] = *coefficient;
    }
    program.apply(&mut state, &mut work)?;
    work.charge(plan.measurements.len())?;
    let outcome_count = width_dimension(plan.pack.len())?;
    let residual_dimension = width_dimension(plan.residual_axes.len())?;
    let branch_cells = product(residual_dimension, reference_dimension)?;
    work.charge(cells)?;
    let mut branches = Vec::new();
    branches
        .try_reserve_exact(outcome_count)
        .map_err(|_| Error::limit("cannot allocate readout branches"))?;
    for _ in 0..outcome_count {
        branches.push(zeroes(branch_cells)?);
    }
    for (i, coefficient) in state.into_iter().enumerate() {
        let select = |positions: &[usize]| {
            positions
                .iter()
                .enumerate()
                .fold(0, |out, (j, position)| out | (((i >> position) & 1) << j))
        };
        let outcome = select(&plan.outcome_positions);
        let residual = select(&plan.residual_positions);
        branches[outcome][(i / dimensions) * residual_dimension + residual] = coefficient;
    }
    Ok(InstrumentBranches {
        branches,
        measured_bits: plan.pack.len(),
        residual_quantum_bits: plan.residual_axes.len(),
        reference_dimension,
        steps: work.spent,
    })
}

impl CheckedInstrument {
    /// Prepare actual fresh zero axes and retain all ordered measurement
    /// branches, including residual/reference coherence and global phase.
    pub fn execute(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        limits: ExecutionLimits,
    ) -> Result<InstrumentBranches> {
        let reconstructed = self.reconstruction();
        execute_instrument(
            reconstructed.execution()?.instrument()?,
            input,
            reference_dimension,
            Work::for_checked(
                limits,
                reconstructed.checker(),
                reconstructed.edition(),
                None,
            ),
        )
    }

    /// Explicitly normalize a finite positive-norm input, then execute each shot
    /// afresh from that same joint input/reference state using one retained
    /// immutable plan. No collapsed state or cached branch execution is reused.
    /// The original norm is returned.
    ///
    /// On success, one RNG word is consumed per outcome (even deterministic
    /// outcomes); its high 53 bits select from the full actual branch weights.
    /// Uniform independent words are a caller premise. Complete output norm
    /// error must be at most min(2^-20, 2^-40 + 16*epsilon*executed_steps), after
    /// which probabilities and the selected conditional state are normalized.
    /// This numerical guard is not evidence or a certified error bound.
    ///
    /// `steps` includes fresh execution for every shot, norm scans, normalization
    /// and a full-outcome selection allowance. Zero/nonfinite/unrepresentable
    /// input norms, invalid output norms and exhausted limits are errors.
    pub fn sample_normalized_shots<R: RandomSource>(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        shots: usize,
        random: &mut R,
        limits: SamplingLimits,
    ) -> std::result::Result<InstrumentSamples, SamplingError<R::Error>> {
        sample_instrument(
            self.reconstruction().execution()?.instrument()?,
            input,
            reference_dimension,
            shots,
            random,
            limits,
            |input, reference, limits| self.execute(input, reference, limits),
        )
    }
}

fn sample_instrument<R: RandomSource>(
    plan: &InstrumentPlan,
    input: &[[f64; 2]],
    reference_dimension: usize,
    shots: usize,
    random: &mut R,
    limits: SamplingLimits,
    execute: impl Fn(&[[f64; 2]], usize, ExecutionLimits) -> Result<InstrumentBranches>,
) -> std::result::Result<InstrumentSamples, SamplingError<R::Error>> {
    if shots == 0 {
        return Err(invalid("shot count must be positive").into());
    }
    if shots > limits.max_shots {
        return Err(Error::limit("sampling shot limit exceeded").into());
    }
    let input_width = plan.input_axes.len();
    let output_width = plan.residual_axes.len();
    let measured_bits = plan.pack.len();
    let branch_cells = product(width_dimension(output_width)?, reference_dimension)?;
    let mut work = Work::new(limits.execution);
    input_check(input, input_width, reference_dimension, &work)?;
    let output_cells = product(shots, branch_cells)?;
    work.cells(
        input
            .len()
            .checked_add(output_cells)
            .ok_or_else(|| Error::limit("sampling retained output size overflow"))?,
    )?;
    work.charge(product(input.len(), 2)?)?;
    let input_norm = sampling_norm(input).map_err(SamplingError::Numerical)?;
    if input_norm.squared <= 0.0 {
        return Err(SamplingError::Numerical("input norm must be positive"));
    }
    let mut normalized = zeroes(input.len())?;
    for (to, from) in normalized.iter_mut().zip(input) {
        *to = [
            from[0] / input_norm.magnitude,
            from[1] / input_norm.magnitude,
        ];
    }
    let mut results = Vec::new();
    results
        .try_reserve_exact(shots)
        .map_err(|_| Error::limit("cannot allocate bounded shot results"))?;
    for shot in 0..shots {
        let retained = input
            .len()
            .checked_add(product(shot, branch_cells)?)
            .ok_or_else(|| Error::limit("sampling retained state overflow"))?;
        let available = ExecutionLimits {
            max_amplitudes: limits.execution.max_amplitudes - retained,
            max_steps: limits.execution.max_steps - work.spent,
        };
        let mut result = {
            let _shot = crate::frontend::work::shot(limits.execution.max_steps, work.spent, None);
            execute(&normalized, reference_dimension, available)?
        };
        work.charge(result.steps)?;
        if result.measured_bits != measured_bits || result.residual_quantum_bits != output_width {
            return Err(invalid("actual shot output shape changed").into());
        }
        let cells = product(result.branches.len(), branch_cells)?;
        work.cells(
            retained
                .checked_add(cells)
                .and_then(|n| n.checked_add(result.branches.len()))
                .ok_or_else(|| Error::limit("sampling branch workspace overflow"))?,
        )?;
        work.charge(cells)?;
        work.charge(result.branches.len())?;
        // Charge before drawing; the selected branch is then normalized and
        // its norm independently scanned without additional allocation.
        work.charge(product(branch_cells, 2)?)?;
        let (weights, total) = branch_weights(&result.branches, result.steps)?;
        let word = random.next_u64().map_err(SamplingError::RandomSource)?;
        let outcome = choose_branch(&weights, total, word);
        let selected = weights
            .get(outcome)
            .filter(|norm| norm.squared > 0.0)
            .ok_or(SamplingError::Numerical(
                "selected branch has zero or invalid norm",
            ))?;
        let mut amplitudes = result.branches.swap_remove(outcome);
        let scale = selected.magnitude;
        for value in &mut amplitudes {
            value[0] /= scale;
            value[1] /= scale;
        }
        let norm = sampling_norm(&amplitudes).map_err(SamplingError::Numerical)?;
        if (norm.squared - 1.0).abs() > norm_tolerance(branch_cells) {
            return Err(SamplingError::Numerical(
                "conditional branch norm differs from one",
            ));
        }
        results.push(InstrumentSample {
            outcome,
            probability: selected.squared / total,
            amplitudes,
        });
    }
    Ok(InstrumentSamples {
        shots: results,
        measured_bits,
        residual_quantum_bits: output_width,
        reference_dimension,
        input_norm_squared: input_norm.squared,
        steps: work.spent,
    })
}

impl NativeChecked {
    /// Execute the actual pure hierarchy accepted by the selected native kernel.
    /// Finite matrices come only from this retained artifact's native-checked
    /// original QIRF equations. One owned plan retains exact matrices and
    /// literal dyadic phase parameters. Execution borrows the same plan whose
    /// encoded view Lean compared byte for byte in execution scope.
    /// Rust performs bounded decoding and simulation without rerunning the
    /// migrated IR, equality or isometry acceptance checks.
    pub fn execute_pure(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        limits: ExecutionLimits,
    ) -> Result<StateVector> {
        if self.instrument {
            return Err(unsupported(
                "instrument report requires instrument execution",
            ));
        }
        let requests = ProjectRequests::for_checker(self.checker());
        let result = execute_pure(
            self.execution()?.pure()?,
            input,
            reference_dimension,
            Work::for_checked(
                limits,
                self.checker(),
                self.edition(),
                self.coefficient_paradigm(),
            ),
        )?;
        requests.finish()?;
        Ok(result)
    }

    /// Execute native-checked preparation, actual hierarchy and ordered readout.
    /// Numerical limits and reference-axis conventions match the compatibility
    /// API; decoder/native correspondence remains an explicit assumption.
    pub fn execute_instrument(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        limits: ExecutionLimits,
    ) -> Result<InstrumentBranches> {
        if !self.instrument {
            return Err(unsupported("pure report has no checked instrument"));
        }
        let requests = ProjectRequests::for_checker(self.checker());
        let result = self.execute_shot(input, reference_dimension, limits)?;
        requests.finish()?;
        Ok(result)
    }

    // Share only transport across shots. Work and the last verified
    // rotation belong to this single execution of the retained program.
    fn execute_shot(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        limits: ExecutionLimits,
    ) -> Result<InstrumentBranches> {
        execute_instrument(
            self.execution()?.instrument()?,
            input,
            reference_dimension,
            Work::for_checked(
                limits,
                self.checker(),
                self.edition(),
                self.coefficient_paradigm(),
            ),
        )
    }

    /// Normalize explicitly and execute every native-checked instrument shot
    /// afresh, preserving the compatibility API's RNG and numerical contracts.
    pub fn sample_normalized_shots<R: RandomSource>(
        &self,
        input: &[[f64; 2]],
        reference_dimension: usize,
        shots: usize,
        random: &mut R,
        limits: SamplingLimits,
    ) -> std::result::Result<InstrumentSamples, SamplingError<R::Error>> {
        if !self.instrument {
            return Err(unsupported("pure report has no checked instrument").into());
        }
        let requests = ProjectRequests::for_checker(self.checker());
        let result = sample_instrument(
            self.execution()?.instrument()?,
            input,
            reference_dimension,
            shots,
            &mut || requests.outside(|| random.next_u64()),
            limits,
            |input, reference, limits| self.execute_shot(input, reference, limits),
        )?;
        requests.finish()?;
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract::exact::Exact;

    fn limits() -> ExecutionLimits {
        ExecutionLimits {
            max_amplitudes: 1024,
            max_steps: 100_000,
        }
    }
    fn run(nodes: Vec<Node>, input: &[[f64; 2]]) -> (Vec<[f64; 2]>, usize) {
        let root = nodes.len() - 1;
        let width = nodes[root].width;
        let program = Program {
            nodes,
            root,
            inputs: (0..width).collect(),
            outputs: (0..width).collect(),
        };
        let mut work = Work::new(limits());
        let mut state = input.to_vec();
        program.apply(&mut state, &mut work).unwrap();
        (state, work.spent)
    }
    fn near(actual: &[[f64; 2]], expected: &[[f64; 2]]) {
        assert_eq!(actual.len(), expected.len());
        for (a, b) in actual.iter().flatten().zip(expected.iter().flatten()) {
            assert!((a - b).abs() < 1e-12, "{actual:?} != {expected:?}");
        }
    }
    fn h() -> Matrix {
        let r = Exact::inv_sqrt2();
        Matrix::new(2, 2, vec![r, r, r, r.neg().unwrap()]).unwrap()
    }

    const PHASES: [(usize, usize); 14] = [
        (0, 0),
        (1, 1),
        (3, 2),
        (5, 3),
        (7, 63),
        (1, 64),
        (u32::MAX as usize, 64),
        (1, 65),
        (2, 66),
        (1, 66),
        (3, 1069),
        ((1 << 40) | 1, 100),
        (1 << 40, 106),
        (usize::MAX, 64),
    ];

    /// Reference conversion of a structural phase into floating-point amplitudes.
    fn reference_phase(j: usize, k: usize, inverse: bool) -> [f64; 2] {
        let numerator = 1u64
            .checked_shl(k as u32)
            .map_or(j as u64, |denominator| j as u64 % denominator);
        phase_amplitudes(numerator, k as u32, inverse)
    }

    #[cfg(not(qleisli_wide_rinf_gmp))]
    #[test]
    fn the_support_build_converts_structural_phases_without_gmp() {
        let mut work = Work::new(limits());
        for (j, k) in PHASES {
            for inverse in [false, true] {
                let actual = phase_rotation(&mut work, j, k, inverse).unwrap();
                assert_eq!(actual, reference_phase(j, k, inverse), "{j} {k} {inverse}");
            }
        }
        assert_eq!(work.spent, 0);
    }

    #[cfg(qleisli_wide_rinf_gmp)]
    #[test]
    fn only_reflected_keys_beyond_u64_incur_the_wide_work_charge() {
        for (j, k, inverse, wide) in [
            (1, 66, true, true),
            (1, 65, true, false),
            (2, 66, true, false),
            (2, 67, true, true),
            (0, 1069, true, false),
            (3, 1069, false, false),
            ((1 << 40) | 1, 106, true, true),
            (1 << 40, 105, true, false),
            (1 << 40, 106, true, true),
        ] {
            assert_eq!(
                wide_adjoint_bits(j, k, inverse) != 0,
                wide,
                "{j} {k} {inverse}"
            );
        }
    }

    #[cfg(qleisli_wide_rinf_gmp)]
    #[test]
    fn legacy_phase_execution_checks_wide_adjoints() {
        let mut work = Work::new(limits());
        for (j, k) in PHASES {
            for inverse in [false, true] {
                let result = phase_rotation(&mut work, j, k, inverse);
                if wide_adjoint_bits(j as u64, k, inverse) != 0 {
                    assert!(result.is_err(), "{j} {k} {inverse}");
                } else {
                    assert_eq!(
                        result.unwrap(),
                        reference_phase(j, k, inverse),
                        "{j} {k} {inverse}"
                    );
                }
            }
        }
        assert!(work.last_verified_rotation.is_none());
    }

    #[cfg(qleisli_wide_rinf_gmp)]
    #[test]
    fn phase_request_spends_work_before_contacting_the_checker() {
        let mut work = Work::new(ExecutionLimits {
            max_steps: 0,
            ..limits()
        });
        work.paradigm = Some(CoefficientParadigm::RInfinity);
        // There is no checker here. Reaching checker selection would give
        // a kernel error instead of a budget refusal.
        assert_eq!(
            phase_rotation(&mut work, 1, 4, false).unwrap_err().code,
            "limit"
        );
        assert_eq!(work.spent, 0);
        assert!(work.last_verified_rotation.is_none());
        work.paradigm = Some(CoefficientParadigm::R3);
        phase_rotation(&mut work, 1, 3, false).unwrap();
        assert_eq!(work.spent, 0);
    }

    #[cfg(qleisli_wide_rinf_gmp)]
    #[test]
    fn explicit_rinf_execution_checks_even_a_small_phase() {
        let mut work = Work::new(limits());
        work.paradigm = Some(CoefficientParadigm::RInfinity);
        for inverse in [false, true] {
            assert!(phase_rotation(&mut work, 1, 3, inverse).is_err());
        }
        work.paradigm = Some(CoefficientParadigm::R3);
        assert_eq!(
            phase_rotation(&mut work, 1, 3, true).unwrap(),
            reference_phase(1, 3, true)
        );
    }

    #[test]
    fn inverse_phase_keeps_a_subnormal_residual() {
        // The angle has 192π units of the smallest positive subnormal.
        assert_eq!(phase_amplitudes(3, 1069, true), [1.0, -f64::from_bits(603)]);
    }

    #[test]
    fn sampling_uses_full_branch_weights_and_never_selects_zero_branches() {
        let branches = vec![
            vec![[0.0, 0.0]],
            vec![[0.0, 0.6]],
            vec![[0.8, 0.0]],
            vec![[0.0, 0.0]],
        ];
        let (weights, total) = branch_weights::<()>(&branches, 0).unwrap();
        assert_eq!(choose_branch(&weights, total, 0), 1);
        assert_eq!(choose_branch(&weights, total, u64::MAX), 2);
        let deterministic = [0.0, 1.0, 0.0].map(|p| sampling_norm(&[[p, 0.0]]).unwrap());
        assert_eq!(choose_branch(&deterministic, 1.0, u64::MAX), 1);
        // A single full-outcome draw keeps both real and imaginary mass; there
        // is no phase removal or norm computed from only a marginal system.
        assert!((weights[1].squared - 0.36).abs() < 1e-15);
    }

    #[test]
    fn sampling_norm_guard_rejects_zero_nonfinite_and_excessive_drift() {
        for value in [0.0, f64::NAN, f64::INFINITY, 1.001] {
            assert!(branch_weights::<()>(&[vec![[value, 0.0]]], usize::MAX).is_err());
        }
        let small_drift = vec![vec![[1.0 + 2e-12, 0.0]]];
        assert!(branch_weights::<()>(&small_drift, 0).is_err());
        assert!(branch_weights::<()>(&small_drift, 12_000).is_ok());
        assert_eq!(norm_tolerance(usize::MAX), 1.0 / (1_u64 << 20) as f64);
    }

    #[test]
    fn sequence_adjoint_retains_complex_phase_and_reference() {
        let h = h();
        // U = S H. U† = H S†; unequal reference coefficients retain phase.
        let nodes = vec![
            Node {
                width: 1,
                op: Op::Leaf(h.clone()),
            },
            Node {
                width: 1,
                op: Op::Phase {
                    target: 0,
                    j: 1,
                    k: 2,
                },
            },
            Node {
                width: 1,
                op: Op::Sequence(vec![0, 1]),
            },
            Node {
                width: 1,
                op: Op::Inverse(2),
            },
        ];
        let (actual, _) = run(nodes, &[[0.0, 0.0], [1.0, 0.0], [0.0, 2.0], [0.0, 0.0]]);
        let r = std::f64::consts::FRAC_1_SQRT_2;
        near(
            &actual,
            &[[0.0, -r], [0.0, r], [0.0, 2.0 * r], [0.0, 2.0 * r]],
        );
    }

    #[test]
    fn tensor_places_left_axes_first_and_control_keeps_global_phase() {
        let negative = Matrix::new(
            2,
            2,
            vec![
                Exact::integer(-1),
                Exact::zero(),
                Exact::zero(),
                Exact::integer(-1),
            ],
        )
        .unwrap();
        let h = h();
        let (actual, _) = run(
            vec![
                Node {
                    width: 1,
                    op: Op::Leaf(h.clone()),
                },
                Node {
                    width: 1,
                    op: Op::Leaf(negative.clone()),
                },
                Node {
                    width: 2,
                    op: Op::Control(1, true),
                },
                Node {
                    width: 3,
                    op: Op::Tensor(0, 2),
                },
            ],
            &[
                [0.0, 0.0],
                [0.0, 0.0],
                [1.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
            ],
        );
        let r = -std::f64::consts::FRAC_1_SQRT_2;
        near(
            &actual,
            &[
                [0.0, 0.0],
                [0.0, 0.0],
                [r, 0.0],
                [r, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
                [0.0, 0.0],
            ],
        );
    }

    #[test]
    fn negative_control_retains_a_zero_qubit_leaf_scalar() {
        let scalar = Matrix::new(1, 1, vec![Exact::integer(-1)]).unwrap();
        let (actual, _) = run(
            vec![
                Node {
                    width: 0,
                    op: Op::Leaf(scalar.clone()),
                },
                Node {
                    width: 1,
                    op: Op::Control(0, false),
                },
            ],
            &[[2.0, 3.0], [4.0, 5.0]],
        );
        assert_eq!(actual, [[-2.0, -3.0], [4.0, 5.0]]);
    }

    #[test]
    fn permutation_direction_inverse_and_zero_width() {
        let input: Vec<_> = (0..8).map(|i| [i as f64, -(i as f64)]).collect();
        let (forward, _) = run(
            vec![Node {
                width: 3,
                op: Op::Permutation(vec![2, 0, 1]),
            }],
            &input,
        );
        for (i, value) in input.iter().enumerate() {
            assert_eq!(
                forward[((i >> 2) & 1) | ((i & 1) << 1) | (((i >> 1) & 1) << 2)],
                *value
            );
        }
        let (back, _) = run(
            vec![
                Node {
                    width: 3,
                    op: Op::Permutation(vec![2, 0, 1]),
                },
                Node {
                    width: 3,
                    op: Op::Inverse(0),
                },
            ],
            &forward,
        );
        assert_eq!(back, input);
        let (empty, _) = run(
            vec![Node {
                width: 0,
                op: Op::Permutation(vec![]),
            }],
            &[[2.0, -3.0]],
        );
        assert_eq!(empty, [[2.0, -3.0]]);
    }

    #[test]
    fn repeats_spend_actual_work_even_under_inactive_control() {
        for count in [0, 1, 4, 17] {
            let nodes = vec![
                Node {
                    width: 1,
                    op: Op::Phase {
                        target: 0,
                        j: 1,
                        k: 2,
                    },
                },
                Node {
                    width: 1,
                    op: Op::Repeat(0, count),
                },
                Node {
                    width: 2,
                    op: Op::Control(1, true),
                },
            ];
            let (actual, steps) = run(nodes, &[[1.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0]]);
            assert_eq!(actual[0], [1.0, 0.0]);
            assert_eq!(steps, 2 + count * 5);
        }
        let p = Program {
            nodes: vec![
                Node {
                    width: 1,
                    op: Op::Phase {
                        target: 0,
                        j: 1,
                        k: 2,
                    },
                },
                Node {
                    width: 1,
                    op: Op::Repeat(0, usize::MAX),
                },
            ],
            root: 1,
            inputs: vec![0],
            outputs: vec![0],
        };
        let mut work = Work::new(ExecutionLimits {
            max_steps: 10,
            ..limits()
        });
        assert_eq!(
            p.apply(&mut vec![[0.0, 0.0]; 2], &mut work)
                .unwrap_err()
                .code,
            "limit"
        );
    }

    #[test]
    fn pending_metadata_is_bounded_before_wide_sequence_enqueue() {
        let program = Program {
            nodes: vec![
                Node {
                    width: 0,
                    op: Op::Permutation(vec![]),
                },
                Node {
                    width: 0,
                    op: Op::Sequence(vec![0; 10_000]),
                },
            ],
            root: 1,
            inputs: vec![],
            outputs: vec![],
        };
        let mut work = Work::new(ExecutionLimits {
            max_steps: 2,
            ..limits()
        });
        assert_eq!(
            program
                .apply(&mut vec![[1.0, 0.0]], &mut work)
                .unwrap_err()
                .code,
            "limit"
        );
        assert_eq!(work.spent, 1);
        let mut tasks = Vec::new();
        assert_eq!(
            reserve_tasks(&mut tasks, usize::MAX, &work)
                .unwrap_err()
                .code,
            "limit"
        );
        assert_eq!(tasks.capacity(), 0);
    }

    #[test]
    fn capability_scan_rejects_unsupported_zero_repeat_children_and_classical_inputs() {
        // Capability-only candidates, without constructing an accepted report.
        let side = r#"{"quantum":[{"owner":0,"basis":[{"tag":"bit"}],"axes":[9]}],"classical":[]}"#;
        let header = format!(r#"{{"inputs":{side},"outputs":{side}}}"#);
        let input = format!(
            r#"{{"definitions":[{{"interface":{header},"effect":"unitary","body":{{"tag":"computed"}}}},{{"interface":{header},"effect":"unitary","body":{{"tag":"repeat","count":0,"definition":0}}}}],"proofs":[],"entry":{{"implementation":1}}}}"#
        );
        let actual = json::parse(input.as_bytes()).unwrap();
        assert!(
            matches!(Program::compile(&actual, BTreeMap::new()), Err(e) if e.code == "unsupported")
        );
        let input = input.replace(
            r#""classical":[]"#,
            r#""classical":[{"value":20,"basis":[{"tag":"bit"}]}]"#,
        );
        let actual = json::parse(input.as_bytes()).unwrap();
        assert!(
            matches!(Program::compile(&actual, BTreeMap::new()), Err(e) if e.code == "unsupported")
        );
    }

    #[test]
    fn explicit_limits_dimensions_and_numeric_overflow() {
        let work = Work::new(limits());
        assert_eq!(
            input_check(&[[1.0, 0.0]], 0, 0, &work).unwrap_err().code,
            "execution"
        );
        assert_eq!(
            input_check(&[[1.0, 0.0]], 1, 1, &work).unwrap_err().code,
            "execution"
        );
        for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert_eq!(
                input_check(&[[x, 0.0]], 0, 1, &work).unwrap_err().code,
                "execution"
            );
        }
        assert_eq!(
            input_check(&[[1.0, 0.0]], usize::MAX, 1, &work)
                .unwrap_err()
                .code,
            "limit"
        );
        assert_eq!(
            input_check(&[[1.0, 0.0]], 1, usize::MAX, &work)
                .unwrap_err()
                .code,
            "limit"
        );
        let work = Work::new(ExecutionLimits {
            max_amplitudes: 3,
            ..limits()
        });
        assert_eq!(
            input_check(&[[1.0, 0.0]; 2], 1, 1, &work).unwrap_err().code,
            "limit"
        );
        let h = h();
        let p = Program {
            nodes: vec![Node {
                width: 1,
                op: Op::Leaf(h.clone()),
            }],
            root: 0,
            inputs: vec![0],
            outputs: vec![0],
        };
        let mut work = Work::new(limits());
        assert_eq!(
            p.apply(&mut vec![[f64::MAX, 0.0]; 2], &mut work)
                .unwrap_err()
                .code,
            "execution"
        );
    }
}
