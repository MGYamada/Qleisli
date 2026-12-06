// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
//! Bounded sparse exact coefficients and their canonical transfer format.

use crate::contract::exact::{Exact, MAX_DENOMINATOR_BITS};
use std::cmp::Ordering;

const VERSION_BYTES: &[u8] = b"rinfty-sparse-v1";
pub(crate) const MAX_EXPONENT: u32 = 1_000_000;
const MAX_TERMS: usize = 4096;
const MAX_PRODUCT_PAIRS: usize = 1_000_000;
const MAX_NORMALIZE_TERMS: usize = 1_000_000;
pub(crate) const MAX_WIRE_BYTES: usize = 256 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarError {
    InvalidWire,
    Capacity,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Phase {
    numerator: u64,
    exponent: u32,
}

const LEGACY_PHASES: [Phase; 4] = [
    Phase::ZERO,
    Phase {
        numerator: 1,
        exponent: 3,
    },
    Phase {
        numerator: 1,
        exponent: 2,
    },
    Phase {
        numerator: 3,
        exponent: 3,
    },
];

impl Phase {
    const ZERO: Self = Self {
        numerator: 0,
        exponent: 0,
    };

    fn valid(self) -> bool {
        if self.numerator == 0 {
            return self.exponent == 0;
        }
        let bits = u64::BITS - self.numerator.leading_zeros();
        self.numerator % 2 == 1 && bits < self.exponent
    }

    fn normalize_basis(self) -> Result<Option<Self>, ScalarError> {
        if self.numerator == 0 {
            return Ok(Some(Self::ZERO));
        }
        let (numerator, exponent) = normalize_denominator(self.numerator as i128, self.exponent);
        let phase = Self {
            numerator: numerator as u64,
            exponent,
        };
        if !phase.valid() {
            return Ok(None);
        }
        if phase.exponent > MAX_EXPONENT {
            return Err(ScalarError::Capacity);
        }
        Ok(Some(phase))
    }

    fn leading_position(self) -> i64 {
        (u64::BITS - self.numerator.leading_zeros()) as i64 - self.exponent as i64
    }

    fn reduce_signed(numerator: i128, exponent: u32) -> Result<(Self, bool), ScalarError> {
        if numerator == 0 {
            return Ok((Self::ZERO, false));
        }
        let (numerator, exponent) = normalize_denominator(numerator, exponent);
        if exponent == 0 {
            return Ok((Self::ZERO, false));
        }
        if exponent > MAX_EXPONENT {
            return Err(ScalarError::Capacity);
        }
        let (remainder, negative) = if exponent <= 128 {
            // The low exponent - 1 bits are the Euclidean remainder. The next
            // bit gives the half-turn quotient's parity, including for negatives.
            let mask = i128::MAX >> (128 - exponent);
            (numerator & mask, (numerator >> (exponent - 1)) % 2 != 0)
        } else {
            // The half-period is at least 2^128. A negative numerator would
            // leave a remainder of at least 2^127, outside the phase key.
            if numerator < 0 {
                return Err(ScalarError::Capacity);
            }
            (numerator, false)
        };
        if remainder > u64::MAX as i128 {
            return Err(ScalarError::Capacity);
        }
        let phase = if remainder == 0 {
            Self::ZERO
        } else {
            Self {
                numerator: remainder as u64,
                exponent,
            }
        };
        Ok((phase, negative))
    }

    fn multiply(left: Self, right: Self) -> Result<(Self, bool), ScalarError> {
        if left.numerator == 0 {
            return Ok((right, false));
        }
        if right.numerator == 0 {
            return Ok((left, false));
        }
        let exponent = left.exponent.max(right.exponent);
        let left_shift = exponent - left.exponent;
        let right_shift = exponent - right.exponent;
        if left_shift > 63 || right_shift > 63 {
            // The coarse key stays at least one coarse step below the half
            // turn. The fine odd numerator cannot reach it or cancel any bits.
            return Err(ScalarError::Capacity);
        }
        let numerator =
            ((left.numerator as u128) << left_shift) + ((right.numerator as u128) << right_shift);
        if numerator > i128::MAX as u128 && exponent > 128 {
            return Err(ScalarError::Capacity);
        }
        // A wrapped signed value differs by a whole number of turns when
        // the denominator divides 2^128.
        Self::reduce_signed(numerator as i128, exponent)
    }
}

impl Ord for Phase {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.numerator == 0 || other.numerator == 0 {
            return self.numerator.cmp(&other.numerator);
        }
        match self.leading_position().cmp(&other.leading_position()) {
            Ordering::Equal => {
                // Equal leading positions bound exponent alignment by the difference
                // in numerator bit lengths, so both aligned values still fit u64.
                let exponent = self.exponent.max(other.exponent);
                (self.numerator << (exponent - self.exponent))
                    .cmp(&(other.numerator << (exponent - other.exponent)))
            }
            order => order,
        }
    }
}

impl PartialOrd for Phase {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Coefficient {
    numerator: i64,
    exponent: u32,
}

fn cancel_denominator_bits(pair: (i128, u32), bits: u32) -> (i128, u32) {
    let (numerator, exponent) = pair;
    let divisor = 1_i128 << bits;
    if exponent >= bits && numerator % divisor == 0 {
        (numerator / divisor, exponent - bits)
    } else {
        pair
    }
}

fn add_coefficients(
    left: Coefficient,
    right: Coefficient,
) -> Result<Option<Coefficient>, ScalarError> {
    let exponent = left.exponent.max(right.exponent);
    let left_shift = exponent - left.exponent;
    let right_shift = exponent - right.exponent;
    if left_shift > 63 || right_shift > 63 {
        return Err(ScalarError::Capacity);
    }
    // Shifting an i64 by at most 63 bits and adding two aligned
    // values fits i128, including when the input signs differ.
    let numerator =
        (i128::from(left.numerator) << left_shift) + (i128::from(right.numerator) << right_shift);
    finish_coefficient(numerator, exponent)
}

fn subtract_coefficients(
    left: Coefficient,
    right: Coefficient,
) -> Result<Option<Coefficient>, ScalarError> {
    let exponent = left.exponent.max(right.exponent);
    let left_shift = exponent - left.exponent;
    let right_shift = exponent - right.exponent;
    if left_shift > 63 || right_shift > 63 {
        return Err(ScalarError::Capacity);
    }
    // Each shifted magnitude is at most 2^126. At least one shift is
    // zero, so the difference fits i128 even at the signed endpoints.
    let numerator =
        (i128::from(left.numerator) << left_shift) - (i128::from(right.numerator) << right_shift);
    finish_coefficient(numerator, exponent)
}

fn normalize_denominator(numerator: i128, exponent: u32) -> (i128, u32) {
    // A nonzero i128 has at most 127 factors of two. Cancel the binary
    // digits of min(exponent, valuation) from greatest to least.
    let pair = cancel_denominator_bits((numerator, exponent), 64);
    let pair = cancel_denominator_bits(pair, 32);
    let pair = cancel_denominator_bits(pair, 16);
    let pair = cancel_denominator_bits(pair, 8);
    let pair = cancel_denominator_bits(pair, 4);
    let pair = cancel_denominator_bits(pair, 2);
    cancel_denominator_bits(pair, 1)
}

fn finish_coefficient(numerator: i128, exponent: u32) -> Result<Option<Coefficient>, ScalarError> {
    if numerator == 0 {
        return Ok(None);
    }
    let (numerator, exponent) = normalize_denominator(numerator, exponent);
    if numerator < i64::MIN as i128 || numerator > i64::MAX as i128 {
        return Err(ScalarError::Capacity);
    }
    Ok(Some(Coefficient {
        numerator: numerator as i64,
        exponent,
    }))
}

fn align_legacy_coefficient(numerator: i128, shift: u32) -> Result<i128, ScalarError> {
    if shift >= 127 {
        return Err(ScalarError::Capacity);
    }
    numerator
        .checked_mul(1i128 << shift)
        .ok_or(ScalarError::Capacity)
}

fn legacy_sum_and_difference(left: i128, right: i128) -> Result<(i128, i128), ScalarError> {
    let sum = left.checked_add(right).ok_or(ScalarError::Capacity)?;
    let difference = right.checked_sub(left).ok_or(ScalarError::Capacity)?;
    Ok((sum, difference))
}

fn legacy_half_sum_and_difference(left: i128, right: i128) -> (i128, i128) {
    let left_half = left / 2;
    let right_half = right / 2;
    let left_remainder = left % 2;
    let right_remainder = right % 2;
    let sum = left_half + right_half + (left_remainder + right_remainder) / 2;
    let difference = right_half - left_half + (right_remainder - left_remainder) / 2;
    (sum, difference)
}

fn legacy_basis_coefficients(
    b: i128,
    b_exponent: u32,
    d: i128,
    d_exponent: u32,
) -> Result<(i128, i128, u32), ScalarError> {
    let exponent = b_exponent.max(d_exponent);
    if b_exponent == d_exponent && exponent != 0 {
        // Both canonical numerators are odd. Remove their shared factor
        // of two before forming either wide sum, including at i128's edge.
        let (sum, difference) = legacy_half_sum_and_difference(b, d);
        return Ok((sum, difference, exponent - 1));
    }
    let b = align_legacy_coefficient(b, exponent - b_exponent)?;
    let d = align_legacy_coefficient(d, exponent - d_exponent)?;
    let (sum, difference) = legacy_sum_and_difference(b, d)?;
    Ok((sum, difference, exponent))
}

fn legacy_phase_index(phase: Phase) -> Option<usize> {
    let mut index = 0;
    while index < LEGACY_PHASES.len() {
        if LEGACY_PHASES[index] == phase {
            return Some(index);
        }
        index += 1;
    }
    None
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Term {
    phase: Phase,
    coefficient: Coefficient,
}

impl Term {
    fn checked_neg(mut self) -> Result<Self, ScalarError> {
        if self.coefficient.numerator == i64::MIN {
            return Err(ScalarError::Capacity);
        }
        self.coefficient.numerator = -self.coefficient.numerator;
        Ok(self)
    }

    fn checked_conj(self) -> Result<Self, ScalarError> {
        let (phase, negative) =
            Phase::reduce_signed(-(self.phase.numerator as i128), self.phase.exponent)?;
        let reflected = Self { phase, ..self };
        if negative {
            reflected.checked_neg()
        } else {
            Ok(reflected)
        }
    }

    fn checked_mul(self, other: Self) -> Result<Option<Self>, ScalarError> {
        let (phase, negative) = Phase::multiply(self.phase, other.phase)?;
        let product =
            i128::from(self.coefficient.numerator) * i128::from(other.coefficient.numerator);
        // Apply the half-turn sign while the product still has its full width.
        let numerator = if negative { -product } else { product };
        let exponent = self.coefficient.exponent + other.coefficient.exponent;
        let Some(coefficient) = finish_coefficient(numerator, exponent)? else {
            return Ok(None);
        };
        if coefficient.exponent > MAX_EXPONENT {
            return Err(ScalarError::Capacity);
        }
        Ok(Some(Self { phase, coefficient }))
    }
}

fn append_legacy_term(
    mut terms: Vec<Term>,
    phase: Phase,
    (numerator, exponent): (i128, u32),
) -> Result<Vec<Term>, ScalarError> {
    if let Some(coefficient) = finish_coefficient(numerator, exponent)? {
        terms.push(Term { phase, coefficient });
    }
    Ok(terms)
}

/// A finite, phase-sorted sequence with nonzero canonical coefficients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SparseScalar(Vec<Term>);

/// One unchecked basis key and dyadic coefficient before sparse normalization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawTerm {
    pub phase_numerator: u64,
    pub phase_exponent: u32,
    pub coefficient_numerator: i128,
    pub coefficient_exponent: u32,
}

impl SparseScalar {
    pub fn zero() -> Self {
        Self(Vec::new())
    }

    pub fn one() -> Self {
        Self::phase_term(Phase::ZERO, false)
    }

    /// Normalize in input order. An out-of-range basis key returns `None`.
    pub fn checked_normalize(raw: &[RawTerm]) -> Result<Option<Self>, ScalarError> {
        if raw.len() > MAX_NORMALIZE_TERMS {
            return Err(ScalarError::Capacity);
        }
        let mut terms = Vec::new();
        let mut index = 0;
        while index < raw.len() {
            let Some(next) = normalize_support_step(terms, raw[index])? else {
                return Ok(None);
            };
            terms = next;
            index += 1;
        }
        Ok(Some(Self(terms)))
    }

    /// Construct the exponential of a signed dyadic turn.
    pub fn checked_phase(numerator: i128, exponent: u32) -> Result<Self, ScalarError> {
        let (phase, negative) = Phase::reduce_signed(numerator, exponent)?;
        Ok(Self::phase_term(phase, negative))
    }

    fn phase_term(phase: Phase, negative: bool) -> Self {
        let coefficient = Coefficient {
            numerator: if negative { -1 } else { 1 },
            exponent: 0,
        };
        let mut scalar = Self::zero();
        scalar.0.push(Term { phase, coefficient });
        scalar
    }

    /// Change the legacy coordinates to powers of the eighth root of unity.
    pub fn checked_from_legacy(value: Exact) -> Result<Self, ScalarError> {
        let [a, (b, b_exponent), c, (d, d_exponent)] = value.dyadics();
        let (sum, difference, exponent) = legacy_basis_coefficients(b, b_exponent, d, d_exponent)?;
        Self::from_legacy_basis(a, (sum, exponent), c, (difference, exponent))
    }

    fn from_legacy_basis(
        a: (i128, u32),
        u: (i128, u32),
        c: (i128, u32),
        v: (i128, u32),
    ) -> Result<Self, ScalarError> {
        let terms = append_legacy_term(Vec::new(), LEGACY_PHASES[0], a)?;
        let terms = append_legacy_term(terms, LEGACY_PHASES[1], u)?;
        let terms = append_legacy_term(terms, LEGACY_PHASES[2], c)?;
        let terms = append_legacy_term(terms, LEGACY_PHASES[3], v)?;
        Ok(Self(terms))
    }

    #[allow(
        clippy::question_mark,
        reason = "Pinned Aeneas extracts explicit Option branches and leaves Option Try methods opaque"
    )]
    fn legacy_basis_coordinates(&self) -> Option<[(i128, u32); 4]> {
        let mut coordinates = [(0, 0); 4];
        let mut index = 0;
        while index < self.0.len() {
            let term = self.0[index];
            let Some(basis_index) = legacy_phase_index(term.phase) else {
                return None;
            };
            coordinates[basis_index] = (
                i128::from(term.coefficient.numerator),
                term.coefficient.exponent,
            );
            index += 1;
        }
        Some(coordinates)
    }

    /// Recover the legacy coordinates. Returns `None` for support outside the four legacy phases.
    pub fn checked_to_legacy(&self) -> Result<Option<Exact>, ScalarError> {
        let Some(coordinates) = self.legacy_basis_coordinates() else {
            return Ok(None);
        };
        let [a, u, c, v] = coordinates;
        Self::from_legacy_inverse_basis(a, u, c, v)
    }

    fn from_legacy_inverse_basis(
        a: (i128, u32),
        (u, u_exponent): (i128, u32),
        c: (i128, u32),
        (v, v_exponent): (i128, u32),
    ) -> Result<Option<Exact>, ScalarError> {
        let exponent = u_exponent.max(v_exponent);
        if u_exponent != v_exponent && exponent >= MAX_DENOMINATOR_BITS {
            // Unequal canonical exponents give odd aligned numerators for
            // both the sum and difference. The inverse adds one denominator bit.
            return Err(ScalarError::Capacity);
        }
        let u = align_legacy_coefficient(u, exponent - u_exponent)?;
        let v = align_legacy_coefficient(v, exponent - v_exponent)?;
        let (d, b) = legacy_sum_and_difference(v, u)?;
        match Exact::from_dyadics([a, (b, exponent + 1), c, (d, exponent + 1)]) {
            Ok(value) => Ok(Some(value)),
            Err(_) => Err(ScalarError::Capacity),
        }
    }

    /// Decode canonical `rinfty-sparse-v1` bytes, with an LF ending each line.
    pub fn decode_bytes(wire: &[u8]) -> Result<Self, ScalarError> {
        decode_wire(wire)
    }

    /// Encode this scalar as canonical `rinfty-sparse-v1` ASCII bytes.
    pub fn encode_bytes(&self) -> Vec<u8> {
        encode_wire(&self.0)
    }

    /// Decode a string containing the canonical ASCII encoding.
    pub fn decode(wire: &str) -> Result<Self, ScalarError> {
        Self::decode_bytes(wire.as_bytes())
    }

    /// Encode this scalar as canonical ASCII text.
    pub fn encode(&self) -> String {
        String::from_utf8(self.encode_bytes()).expect("the wire format is ASCII")
    }

    /// Add exact coefficients at equal phases, removing terms that cancel.
    pub fn checked_add(&self, other: &Self) -> Result<Self, ScalarError> {
        let mut terms = Vec::new();
        let mut left_index = 0;
        let mut right_index = 0;
        while left_index < self.0.len() && right_index < other.0.len() {
            let left = self.0[left_index];
            let right = other.0[right_index];
            match left.phase.cmp(&right.phase) {
                Ordering::Less => {
                    terms.push(left);
                    left_index += 1;
                }
                Ordering::Greater => {
                    terms.push(right);
                    right_index += 1;
                }
                Ordering::Equal => {
                    if let Some(coefficient) =
                        add_coefficients(left.coefficient, right.coefficient)?
                    {
                        terms.push(Term {
                            phase: left.phase,
                            coefficient,
                        });
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        terms.extend_from_slice(&self.0[left_index..]);
        terms.extend_from_slice(&other.0[right_index..]);
        if terms.len() > MAX_TERMS {
            return Err(ScalarError::Capacity);
        }
        Ok(Self(terms))
    }

    /// Reverse each coefficient's sign, preserving the ordered support.
    pub fn checked_neg(&self) -> Result<Self, ScalarError> {
        let mut terms = Vec::new();
        let mut index = 0;
        while index < self.0.len() {
            terms.push(self.0[index].checked_neg()?);
            index += 1;
        }
        Ok(Self(terms))
    }

    /// Subtract equal-phase coefficients before normalization and narrowing.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, ScalarError> {
        let mut terms = Vec::new();
        let mut left_index = 0;
        let mut right_index = 0;
        while right_index < other.0.len() {
            let right = other.0[right_index];
            let order = if left_index < self.0.len() {
                self.0[left_index].phase.cmp(&right.phase)
            } else {
                Ordering::Greater
            };
            match order {
                Ordering::Less => {
                    terms.push(self.0[left_index]);
                    left_index += 1;
                }
                Ordering::Greater => {
                    terms.push(right.checked_neg()?);
                    right_index += 1;
                }
                Ordering::Equal => {
                    let left = self.0[left_index];
                    if let Some(coefficient) =
                        subtract_coefficients(left.coefficient, right.coefficient)?
                    {
                        terms.push(Term {
                            phase: left.phase,
                            coefficient,
                        });
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        terms.extend_from_slice(&self.0[left_index..]);
        if terms.len() > MAX_TERMS {
            return Err(ScalarError::Capacity);
        }
        Ok(Self(terms))
    }

    /// Conjugate into the same half-turn basis.
    pub fn checked_conj(&self) -> Result<Self, ScalarError> {
        let mut terms = Vec::new();
        let mut index = self.0.len();
        let first_nonzero = if index != 0 && self.0[0].phase.numerator == 0 {
            terms.push(self.0[0]);
            1
        } else {
            0
        };
        // On nonzero phase keys, reflection about the half turn reverses order.
        while index > first_nonzero {
            index -= 1;
            terms.push(self.0[index].checked_conj()?);
        }
        Ok(Self(terms))
    }

    /// Multiply and accumulate term pairs in their canonical operand order.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, ScalarError> {
        if self.0.is_empty() || other.0.is_empty() {
            return Ok(Self::zero());
        }
        if self.0.len() > MAX_PRODUCT_PAIRS / other.0.len() {
            return Err(ScalarError::Capacity);
        }
        let mut terms = Vec::new();
        let mut left = 0;
        while left < self.0.len() {
            terms = multiply_row(terms, self.0[left], &other.0)?;
            left += 1;
        }
        Ok(Self(terms))
    }
}

fn normalize_support_step(
    terms: Vec<Term>,
    raw: RawTerm,
) -> Result<Option<Vec<Term>>, ScalarError> {
    let phase = Phase {
        numerator: raw.phase_numerator,
        exponent: raw.phase_exponent,
    };
    let Some(phase) = phase.normalize_basis()? else {
        return Ok(None);
    };
    let Some(coefficient) =
        finish_coefficient(raw.coefficient_numerator, raw.coefficient_exponent)?
    else {
        return Ok(Some(terms));
    };
    if coefficient.exponent > MAX_EXPONENT {
        return Err(ScalarError::Capacity);
    }
    Ok(Some(accumulate_product(
        terms,
        Term { phase, coefficient },
    )?))
}

fn multiply_row(
    mut terms: Vec<Term>,
    left: Term,
    right: &[Term],
) -> Result<Vec<Term>, ScalarError> {
    let mut index = 0;
    while index < right.len() {
        if let Some(product) = left.checked_mul(right[index])? {
            terms = accumulate_product(terms, product)?;
        }
        index += 1;
    }
    Ok(terms)
}

fn product_position(terms: &[Term], phase: Phase) -> usize {
    let mut lower = 0;
    let mut upper = terms.len();
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        if terms[middle].phase < phase {
            lower = middle + 1;
        } else {
            upper = middle;
        }
    }
    lower
}

fn accumulate_product(mut terms: Vec<Term>, term: Term) -> Result<Vec<Term>, ScalarError> {
    let lower = product_position(&terms, term.phase);
    if lower < terms.len() {
        let current = terms[lower];
        if let Ordering::Equal = current.phase.cmp(&term.phase) {
            if let Some(coefficient) = add_coefficients(current.coefficient, term.coefficient)? {
                terms[lower].coefficient = coefficient;
                return Ok(terms);
            }
            let mut remaining = Vec::new();
            remaining.extend_from_slice(&terms[..lower]);
            remaining.extend_from_slice(&terms[lower + 1..]);
            return Ok(remaining);
        }
    }
    if terms.len() == MAX_TERMS {
        return Err(ScalarError::Capacity);
    }
    if lower == terms.len() {
        terms.push(term);
        return Ok(terms);
    }
    terms.insert(lower, term);
    Ok(terms)
}

fn encode_wire(terms: &[Term]) -> Vec<u8> {
    let mut wire = Vec::new();
    wire.extend_from_slice(VERSION_BYTES);
    wire.push(b'\n');
    wire = append_decimal(wire, terms.len() as u64, b'\n');
    append_terms(wire, terms)
}

fn append_terms(mut wire: Vec<u8>, terms: &[Term]) -> Vec<u8> {
    let mut index = 0;
    while index < terms.len() {
        let Term { phase, coefficient } = terms[index];
        wire = append_decimal(wire, phase.numerator, b' ');
        wire = append_decimal(wire, u64::from(phase.exponent), b' ');
        let magnitude = if coefficient.numerator < 0 {
            wire.push(b'-');
            (-i128::from(coefficient.numerator)) as u64
        } else {
            coefficient.numerator as u64
        };
        wire = append_decimal(wire, magnitude, b' ');
        wire = append_decimal(wire, u64::from(coefficient.exponent), b'\n');
        index += 1;
    }
    wire
}

fn append_decimal(mut wire: Vec<u8>, magnitude: u64, separator: u8) -> Vec<u8> {
    let mut divisor = 1;
    // Each multiplication stays at or below magnitude, even at u64::MAX.
    while magnitude / divisor >= 10 {
        divisor *= 10;
    }
    while divisor != 0 {
        let digit = ((magnitude / divisor) % 10) as u8;
        wire.push(b'0' + digit);
        divisor /= 10;
    }
    wire.push(separator);
    wire
}

fn decode_wire(wire: &[u8]) -> Result<SparseScalar, ScalarError> {
    if wire.len() > MAX_WIRE_BYTES {
        return Err(ScalarError::Capacity);
    }
    if wire.is_empty() || wire[wire.len() - 1] != b'\n' {
        return Err(ScalarError::InvalidWire);
    }
    let wire = &wire[..wire.len() - 1];
    let (offset, count) = parse_wire_header(wire)?;
    decode_terms(wire, offset, count)
}

fn parse_wire_header(wire: &[u8]) -> Result<(usize, usize), ScalarError> {
    let mut offset = 0;
    let version = take_field(wire, &mut offset, b'\n').ok_or(ScalarError::InvalidWire)?;
    if !same_bytes(version, VERSION_BYTES) {
        return Err(ScalarError::InvalidWire);
    }
    let count = decimal(take_field(wire, &mut offset, b'\n'), 0, MAX_TERMS as i128)? as usize;
    Ok((offset, count))
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() && left[index] == right[index] {
        index += 1;
    }
    index == left.len()
}

fn decode_terms(wire: &[u8], mut offset: usize, count: usize) -> Result<SparseScalar, ScalarError> {
    let mut terms = Vec::new();
    let mut failure = None;
    let mut previous = None;
    let mut index = 0;
    while index < count && failure.is_none() {
        match parse_wire_term(take_field(wire, &mut offset, b'\n'), previous) {
            Ok(term) => {
                previous = Some(term.phase);
                terms.push(term);
            }
            Err(error) => failure = Some(error),
        }
        index += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    if offset <= wire.len() {
        return Err(ScalarError::InvalidWire);
    }
    Ok(SparseScalar(terms))
}

fn parse_wire_term(line: Option<&[u8]>, previous: Option<Phase>) -> Result<Term, ScalarError> {
    let fields = line.ok_or(ScalarError::InvalidWire)?;
    let mut offset = 0;
    let phase = Phase {
        numerator: decimal(take_field(fields, &mut offset, b' '), 0, u64::MAX as i128)? as u64,
        exponent: decimal(take_field(fields, &mut offset, b' '), 0, u32::MAX as i128)? as u32,
    };
    let coeff = Coefficient {
        numerator: decimal(
            take_field(fields, &mut offset, b' '),
            i64::MIN as i128,
            i64::MAX as i128,
        )? as i64,
        exponent: decimal(take_field(fields, &mut offset, b' '), 0, u32::MAX as i128)? as u32,
    };
    if offset <= fields.len() {
        return Err(ScalarError::InvalidWire);
    }
    if phase.exponent.max(coeff.exponent) > MAX_EXPONENT {
        return Err(ScalarError::Capacity);
    }
    if !phase.valid()
        || coeff.numerator == 0
        || (coeff.exponent != 0 && coeff.numerator % 2 == 0)
        || previous.is_some_and(|previous| previous >= phase)
    {
        return Err(ScalarError::InvalidWire);
    }
    Ok(Term {
        phase,
        coefficient: coeff,
    })
}

// The cursor at the slice length denotes one remaining empty field. A cursor
// one past the length denotes exhaustion. Every slice is bounded by MAX_WIRE_BYTES.
fn take_field<'a>(bytes: &'a [u8], offset: &mut usize, separator: u8) -> Option<&'a [u8]> {
    let start = *offset;
    if start > bytes.len() {
        return None;
    }
    let mut end = start;
    while end < bytes.len() && bytes[end] != separator {
        end += 1;
    }
    *offset = end + 1;
    Some(&bytes[start..end])
}

fn decimal(field: Option<&[u8]>, min: i128, max: i128) -> Result<i128, ScalarError> {
    let field = field.ok_or(ScalarError::InvalidWire)?;
    let negative = min < 0 && !field.is_empty() && field[0] == b'-';
    let digits = if negative { &field[1..] } else { field };
    if digits.is_empty() || (digits[0] == b'0' && (negative || digits.len() != 1)) {
        return Err(ScalarError::InvalidWire);
    }
    // Check spelling before magnitude. An oversized field with an invalid
    // byte is malformed, even if its prefix already exceeds the bound.
    let mut index = 0;
    while index < digits.len() && digits[index].wrapping_sub(b'0') < 10 {
        index += 1;
    }
    if index != digits.len() {
        return Err(ScalarError::InvalidWire);
    }
    // All supported destination types fit in 20 decimal digits. Accumulating
    // that many digits in i128 cannot overflow.
    if digits.len() > 20 {
        return Err(ScalarError::Capacity);
    }
    let mut magnitude = 0i128;
    let mut index = 0;
    while index < digits.len() {
        magnitude = magnitude * 10 + (digits[index] - b'0') as i128;
        index += 1;
    }
    let value = if negative { -magnitude } else { magnitude };
    if value < min || value > max {
        return Err(ScalarError::Capacity);
    }
    Ok(value)
}
