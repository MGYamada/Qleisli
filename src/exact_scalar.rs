// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
//! Bounded sparse exact coefficients and their canonical transfer format.

use std::{cmp::Ordering, collections::BTreeMap, fmt::Write};

const VERSION: &str = "rinfty-sparse-v1";
const MAX_EXPONENT: u32 = 1_000_000;
const MAX_TERMS: usize = 4096;
const MAX_WIRE_BYTES: usize = 256 * 1024;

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

impl Phase {
    fn valid(self) -> bool {
        if self.numerator == 0 {
            return self.exponent == 0;
        }
        let bits = u64::BITS - self.numerator.leading_zeros();
        self.numerator % 2 == 1 && bits < self.exponent
    }

    fn leading_position(self) -> i64 {
        i64::from(u64::BITS - self.numerator.leading_zeros()) - i64::from(self.exponent)
    }
}

impl Ord for Phase {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.numerator == 0 || other.numerator == 0 {
            return self.numerator.cmp(&other.numerator);
        }
        self.leading_position()
            .cmp(&other.leading_position())
            .then_with(|| {
                // Equal leading positions bound exponent alignment by the difference
                // in numerator bit lengths, so both aligned values still fit u64.
                let exponent = self.exponent.max(other.exponent);
                (self.numerator << (exponent - self.exponent))
                    .cmp(&(other.numerator << (exponent - other.exponent)))
            })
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
    if numerator == 0 {
        return Ok(None);
    }
    // A nonzero i128 has at most 127 factors of two. Cancel the binary
    // digits of min(exponent, valuation) from greatest to least.
    let pair = cancel_denominator_bits((numerator, exponent), 64);
    let pair = cancel_denominator_bits(pair, 32);
    let pair = cancel_denominator_bits(pair, 16);
    let pair = cancel_denominator_bits(pair, 8);
    let pair = cancel_denominator_bits(pair, 4);
    let pair = cancel_denominator_bits(pair, 2);
    let (numerator, exponent) = cancel_denominator_bits(pair, 1);
    if numerator < i64::MIN as i128 || numerator > i64::MAX as i128 {
        return Err(ScalarError::Capacity);
    }
    Ok(Some(Coefficient {
        numerator: numerator as i64,
        exponent,
    }))
}

/// A finite, phase-sorted map with nonzero canonical coefficients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SparseScalar(BTreeMap<Phase, Coefficient>);

impl SparseScalar {
    /// Decode only the canonical ASCII encoding, with an LF ending each line.
    pub fn decode(wire: &str) -> Result<Self, ScalarError> {
        decode_wire(wire)
    }

    pub fn encode(&self) -> String {
        let mut wire = format!("{VERSION}\n{}\n", self.0.len());
        for (phase, coeff) in &self.0 {
            writeln!(
                wire,
                "{} {} {} {}",
                phase.numerator, phase.exponent, coeff.numerator, coeff.exponent
            )
            .expect("formatting integers into a String succeeds");
        }
        wire
    }

    /// Add exact coefficients at equal phases, removing terms that cancel.
    pub fn checked_add(&self, other: &Self) -> Result<Self, ScalarError> {
        let mut terms = self.0.clone();
        for (&phase, &coeff) in &other.0 {
            if let Some(left) = terms.get(&phase) {
                match add_coefficients(*left, coeff)? {
                    Some(sum) => {
                        terms.insert(phase, sum);
                    }
                    None => {
                        terms.remove(&phase);
                    }
                }
            } else {
                terms.insert(phase, coeff);
            }
        }
        if terms.len() > MAX_TERMS {
            return Err(ScalarError::Capacity);
        }
        Ok(Self(terms))
    }
}

fn decode_wire(wire: &str) -> Result<SparseScalar, ScalarError> {
    if wire.len() > MAX_WIRE_BYTES {
        return Err(ScalarError::Capacity);
    }
    let mut lines = wire
        .strip_suffix('\n')
        .ok_or(ScalarError::InvalidWire)?
        .split('\n');
    if lines.next() != Some(VERSION) {
        return Err(ScalarError::InvalidWire);
    }
    let count: usize = decimal(lines.next(), false)?;
    if count > MAX_TERMS {
        return Err(ScalarError::Capacity);
    }
    let mut terms = BTreeMap::new();
    let mut status = Ok(());
    for _ in 0..count {
        status = append_wire_term(&mut terms, lines.next());
        if status.is_err() {
            break;
        }
    }
    status?;
    if lines.next().is_some() {
        return Err(ScalarError::InvalidWire);
    }
    Ok(SparseScalar(terms))
}

fn append_wire_term(
    terms: &mut BTreeMap<Phase, Coefficient>,
    line: Option<&str>,
) -> Result<(), ScalarError> {
    let mut fields = line.ok_or(ScalarError::InvalidWire)?.split(' ');
    let phase = Phase {
        numerator: decimal(fields.next(), false)?,
        exponent: decimal(fields.next(), false)?,
    };
    let coeff = Coefficient {
        numerator: decimal(fields.next(), true)?,
        exponent: decimal(fields.next(), false)?,
    };
    if fields.next().is_some() {
        return Err(ScalarError::InvalidWire);
    }
    if phase.exponent.max(coeff.exponent) > MAX_EXPONENT {
        return Err(ScalarError::Capacity);
    }
    if !phase.valid()
        || coeff.numerator == 0
        || (coeff.exponent != 0 && coeff.numerator % 2 == 0)
        || terms
            .last_key_value()
            .is_some_and(|(previous, _)| previous >= &phase)
    {
        return Err(ScalarError::InvalidWire);
    }
    terms.insert(phase, coeff);
    Ok(())
}

fn decimal<T: std::str::FromStr>(field: Option<&str>, signed: bool) -> Result<T, ScalarError> {
    let field = field.ok_or(ScalarError::InvalidWire)?;
    let digits = if signed {
        field.strip_prefix('-').unwrap_or(field)
    } else {
        field
    };
    if digits.is_empty()
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
        || (digits.starts_with('0') && field != "0")
    {
        return Err(ScalarError::InvalidWire);
    }
    field.parse().map_err(|_| ScalarError::Capacity)
}
