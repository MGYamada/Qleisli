// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Hybrid phase keys and sparse R∞ arithmetic for the compiler and the pilot.

mod sparse;

use qleisli_gmp::Integer;
pub use sparse::SparseScalar;
use std::cmp::Ordering;
use std::io::Write;

const MAX_EXPONENT: u32 = 1_000_000;
pub const MAX_WIRE_BYTES: usize = 256 * 1024;
// Provisional bound on wide arithmetic work in the independent pilot.
const MAX_WIDE_BITS: usize = MAX_WIRE_BYTES * 128;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    InvalidWire,
    Capacity,
}

/// Reset the calling thread's explicit GMP object counters for a measurement.
#[cfg(feature = "allocation-counts")]
pub fn reset_gmp_counts() {
    qleisli_gmp::reset_counts();
}

/// Count fresh owned integers and separate comparison temporaries on this thread.
/// These counts do not measure GMP's internal limb allocations.
#[cfg(feature = "allocation-counts")]
pub fn gmp_counts() -> (usize, usize) {
    qleisli_gmp::counts()
}

#[derive(Clone)]
enum Numerator {
    Small(u64),
    Wide(Integer),
}

impl Numerator {
    fn from_gmp(integer: Integer) -> Self {
        match integer.word() {
            Some(word) => Self::Small(word),
            None => Self::Wide(integer),
        }
    }

    fn from_word(value: u128) -> Result<Self, Error> {
        match u64::try_from(value) {
            Ok(word) => Ok(Self::Small(word)),
            Err(_) => Ok(Self::from_gmp(gmp_decimal(&value.to_string())?)),
        }
    }

    fn from_unsigned_decimal(digits: &str) -> Result<Self, Error> {
        match digits.parse::<u64>() {
            Ok(word) => Ok(Self::Small(word)),
            Err(_) => Ok(Self::from_gmp(gmp_decimal(digits)?)),
        }
    }

    fn bit_length(&self) -> usize {
        match self {
            Self::Small(word) => (u64::BITS - word.leading_zeros()) as usize,
            Self::Wide(integer) => integer.bit_length(),
        }
    }

    fn with_gmp<T>(&self, use_integer: impl FnOnce(&Integer) -> T) -> T {
        match self {
            Self::Small(word) => use_integer(&Integer::from_word(*word)),
            Self::Wide(integer) => use_integer(integer),
        }
    }

    fn append_decimal(&self, wire: &mut Vec<u8>, limit: usize) -> Result<(), Error> {
        match self {
            Self::Small(word) => {
                let digits = word.checked_ilog10().unwrap_or(0) + 1;
                if digits as usize > limit {
                    return Err(Error::Capacity);
                }
                write!(wire, "{word}").expect("append to Vec");
                Ok(())
            }
            Self::Wide(integer) => {
                wire.extend_from_slice(&integer.decimal(limit).ok_or(Error::Capacity)?);
                Ok(())
            }
        }
    }
}

#[derive(Clone)]
struct Phase {
    numerator: Numerator,
    exponent: u32,
}

impl Phase {
    fn new(numerator: Numerator, exponent: u32) -> Self {
        let exponent = if matches!(numerator, Numerator::Small(0)) {
            0
        } else {
            exponent
        };
        Self {
            numerator,
            exponent,
        }
    }

    fn is_zero(&self) -> bool {
        matches!(self.numerator, Numerator::Small(0))
    }

    fn reduce_word(numerator: i128, exponent: u32) -> Result<(Self, bool), Error> {
        if numerator == 0 {
            return Ok((Self::new(Numerator::Small(0), 0), false));
        }
        let cancelled = numerator.trailing_zeros().min(exponent);
        let numerator = numerator >> cancelled;
        let exponent = exponent - cancelled;
        if exponent == 0 {
            return Ok((Self::new(Numerator::Small(0), 0), false));
        }
        check_exponent(exponent)?;
        if exponent > 128 && numerator < 0 {
            return Self::reduce_wide(gmp_decimal(&numerator.to_string())?, exponent);
        }
        Self::reduced_word(numerator as u128, exponent)
    }

    fn reduce_unsigned_word(numerator: u128, exponent: u32) -> Result<(Self, bool), Error> {
        let cancelled = numerator.trailing_zeros().min(exponent);
        // Both callers can provide a full 128-bit value. The only shift of
        // 128 would affect zero, which has no nonzero phase.
        let exponent = exponent - cancelled;
        if numerator == 0 || exponent == 0 {
            return Ok((Self::new(Numerator::Small(0), 0), false));
        }
        check_exponent(exponent)?;
        Self::reduced_word(numerator >> cancelled, exponent)
    }

    fn reduced_word(reduced: u128, exponent: u32) -> Result<(Self, bool), Error> {
        let (remainder, reflect) = if exponent <= 128 {
            let bit = exponent - 1;
            (reduced & ((1_u128 << bit) - 1), (reduced >> bit) & 1 == 1)
        } else {
            (reduced, false)
        };
        Ok((
            Self::new(Numerator::from_word(remainder)?, exponent),
            reflect,
        ))
    }

    fn reduce_wide(mut integer: Integer, exponent: u32) -> Result<(Self, bool), Error> {
        let exponent = integer.cancel_twos(exponent);
        if exponent == 0 {
            return Ok((Self::new(Numerator::Small(0), 0), false));
        }
        check_exponent(exponent)?;
        let reflect = integer.reduce_half_turn(exponent - 1);
        Ok((Self::new(Numerator::from_gmp(integer), exponent), reflect))
    }

    fn from_fields(digits: &str, exponent: u32) -> Result<Self, Error> {
        if digits == "0" {
            return if exponent == 0 {
                Ok(Self::new(Numerator::Small(0), 0))
            } else {
                Err(Error::InvalidWire)
            };
        }
        if !canonical_unsigned(digits)
            || digits.as_bytes().last().is_none_or(|d| (d - b'0') % 2 == 0)
        {
            return Err(Error::InvalidWire);
        }
        // A D-digit positive decimal is at least 10^(D-1) and therefore
        // at least 2^(3*(D-1)). Reject impossible keys before GMP parsing.
        if 3 * (digits.len() - 1) >= exponent.saturating_sub(1) as usize {
            return Err(Error::InvalidWire);
        }
        let numerator = Numerator::from_unsigned_decimal(digits)?;
        if numerator.bit_length() >= exponent as usize {
            return Err(Error::InvalidWire);
        }
        Ok(Self::new(numerator, exponent))
    }

    fn conjugate(&self, wide_bits: &mut usize) -> Result<(Self, bool), Error> {
        if self.exponent > 65 {
            charge_width(wide_bits, (self.exponent - 1) as usize)?;
        }
        match &self.numerator {
            Numerator::Small(word) => Self::reduce_word(-i128::from(*word), self.exponent),
            Numerator::Wide(integer) => Self::reduce_wide(integer.negated(), self.exponent),
        }
    }

    fn leading_position(&self) -> i64 {
        self.numerator.bit_length() as i64 - i64::from(self.exponent)
    }

    fn compare(&self, other: &Self) -> Ordering {
        if let (Numerator::Small(left), Numerator::Small(right)) =
            (&self.numerator, &other.numerator)
        {
            return compare_words(*left, self.exponent, *right, other.exponent);
        }
        if self.is_zero() || other.is_zero() {
            return self
                .numerator
                .bit_length()
                .cmp(&other.numerator.bit_length());
        }
        let order = self.leading_position().cmp(&other.leading_position());
        if order != Ordering::Equal {
            return order;
        }
        if self.exponent > other.exponent {
            return other.compare_aligned(self).reverse();
        }
        self.compare_aligned(other)
    }

    fn compare_aligned(&self, other: &Self) -> Ordering {
        let shift = other.exponent - self.exponent;
        self.numerator.with_gmp(|left| {
            other
                .numerator
                .with_gmp(|right| left.compare_shifted(shift, right))
        })
    }

    fn multiply(&self, other: &Self, wide_bits: &mut usize) -> Result<(Self, bool), Error> {
        if self.is_zero() {
            other.charge_copy(wide_bits)?;
            return Ok((other.clone(), false));
        }
        if other.is_zero() {
            self.charge_copy(wide_bits)?;
            return Ok((self.clone(), false));
        }
        let (coarse, fine) = if self.exponent <= other.exponent {
            (self, other)
        } else {
            (other, self)
        };
        let shift = fine.exponent - coarse.exponent;
        if let (Numerator::Small(left), Numerator::Small(right)) =
            (&coarse.numerator, &fine.numerator)
        {
            if shift <= 63 {
                let sum = (u128::from(*left) << shift) + u128::from(*right);
                return Self::reduce_unsigned_word(sum, fine.exponent);
            }
            let sum = 1_u128
                .checked_shl(shift)
                .and_then(|scale| u128::from(*left).checked_mul(scale))
                .and_then(|left| left.checked_add(u128::from(*right)));
            if let Some(sum) = sum {
                return Self::reduce_unsigned_word(sum, fine.exponent);
            }
        }
        let aligned_bits =
            (coarse.numerator.bit_length() + shift as usize).max(fine.numerator.bit_length()) + 1;
        charge_width(wide_bits, aligned_bits)?;
        let sum = coarse.numerator.with_gmp(|coarse| {
            fine.numerator
                .with_gmp(|fine| coarse.add_shifted(shift, fine))
        });
        Self::reduce_wide(sum, fine.exponent)
    }

    fn charge_copy(&self, wide_bits: &mut usize) -> Result<(), Error> {
        if let Numerator::Wide(integer) = &self.numerator {
            charge_width(wide_bits, integer.bit_length())?;
        }
        Ok(())
    }
}

fn compare_words(left: u64, left_exponent: u32, right: u64, right_exponent: u32) -> Ordering {
    if left == 0 || right == 0 {
        return left.cmp(&right);
    }
    let left_position = i64::from(u64::BITS - left.leading_zeros()) - i64::from(left_exponent);
    let right_position = i64::from(u64::BITS - right.leading_zeros()) - i64::from(right_exponent);
    match left_position.cmp(&right_position) {
        Ordering::Equal => {
            // Equal leading positions bound the aligned word to 64 bits.
            let exponent = left_exponent.max(right_exponent);
            (left << (exponent - left_exponent)).cmp(&(right << (exponent - right_exponent)))
        }
        different => different,
    }
}

fn charge_width(remaining: &mut usize, width: usize) -> Result<(), Error> {
    *remaining = remaining.checked_sub(width).ok_or(Error::Capacity)?;
    Ok(())
}

/// An exact, reduced dyadic phase with unit coefficient 1 or -1.
pub struct PhaseScalar {
    key: Phase,
    negative: bool,
}

impl PhaseScalar {
    /// Build a phase from a canonical signed decimal numerator and a power-of-two denominator.
    pub fn from_signed_decimal(digits: &str, exponent: u32) -> Result<Self, Error> {
        if digits.len() > MAX_WIRE_BYTES {
            return Err(Error::Capacity);
        }
        if !canonical_signed(digits) {
            return Err(Error::InvalidWire);
        }
        let (key, negative) = match digits.parse::<i128>() {
            Ok(word) => Phase::reduce_word(word, exponent)?,
            Err(_) => Phase::reduce_wide(gmp_decimal(digits)?, exponent)?,
        };
        Ok(Self { key, negative })
    }

    pub fn conjugate(&self) -> Result<Self, Error> {
        let mut wide_bits = MAX_WIDE_BITS;
        let (key, reflect) = self.key.conjugate(&mut wide_bits)?;
        Ok(Self {
            key,
            negative: self.negative ^ reflect,
        })
    }

    /// Write the existing wire format for this one-term scalar.
    pub fn encode_bytes(&self) -> Result<Vec<u8>, Error> {
        sparse::encode_single(self)
    }

    /// Read only a single term of coefficient 1 or -1.
    pub fn decode_bytes(wire: &[u8]) -> Result<Self, Error> {
        SparseScalar::decode_bytes(wire)?.into_phase()
    }
}

/// An exact structural dyadic gate or its adjoint, before numerical evaluation.
pub struct DyadicRotation(PhaseScalar);

impl DyadicRotation {
    pub fn new(numerator: u32, exponent: u32, inverse: bool) -> Result<Self, Error> {
        let (key, negative) = Phase::reduce_word(i128::from(numerator), exponent)?;
        let value = PhaseScalar { key, negative };
        Ok(Self(if inverse { value.conjugate()? } else { value }))
    }

    pub fn encode_bytes(&self) -> Result<Vec<u8>, Error> {
        self.0.encode_bytes()
    }

    pub fn amplitudes(self) -> Result<[f64; 2], Error> {
        let value = self.0;
        // Evaluate on the near side of the half turn so a tiny residual angle
        // survives conversion even when the canonical numerator is wide.
        let reflected = value.key.exponent > 2
            && value.key.numerator.bit_length() + 1 == value.key.exponent as usize;
        let value = if reflected { value.conjugate()? } else { value };
        let Numerator::Small(numerator) = value.key.numerator else {
            return Err(Error::Capacity);
        };
        let first = value.key.exponent.min(1022);
        let angle = std::f64::consts::TAU
            * numerator as f64
            * 2_f64.powi(-(first as i32))
            * 2_f64.powi(-((value.key.exponent - first) as i32));
        let (im, re) = angle.sin_cos();
        let re = if value.negative { -re } else { re };
        let im = if value.negative ^ reflected { -im } else { im };
        Ok([re, im])
    }
}

pub fn dyadic_rotation(numerator: u32, exponent: u32, inverse: bool) -> Result<[f64; 2], Error> {
    DyadicRotation::new(numerator, exponent, inverse)?.amplitudes()
}

fn canonical_unsigned(digits: &str) -> bool {
    digits == "0"
        || digits
            .as_bytes()
            .first()
            .is_some_and(|digit| (b'1'..=b'9').contains(digit))
            && digits.bytes().all(|digit| digit.is_ascii_digit())
}

fn canonical_signed(digits: &str) -> bool {
    canonical_unsigned(digits)
        || digits
            .strip_prefix('-')
            .is_some_and(|magnitude| magnitude != "0" && canonical_unsigned(magnitude))
}

fn check_exponent(exponent: u32) -> Result<(), Error> {
    if exponent > MAX_EXPONENT {
        return Err(Error::Capacity);
    }
    Ok(())
}

fn gmp_decimal(digits: &str) -> Result<Integer, Error> {
    Integer::from_decimal(digits).ok_or(Error::InvalidWire)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conjugation_crosses_the_word_boundary_in_both_directions() {
        let original = PhaseScalar::from_signed_decimal("1", 66).unwrap();
        assert!(matches!(original.key.numerator, Numerator::Small(1)));
        let reflected = original.conjugate().unwrap();
        assert!(matches!(reflected.key.numerator, Numerator::Wide(_)));
        assert_eq!(
            reflected.encode_bytes().unwrap(),
            b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"
        );
        let round_trip = reflected.conjugate().unwrap();
        assert!(matches!(round_trip.key.numerator, Numerator::Small(1)));
        assert_eq!(
            round_trip.encode_bytes().unwrap(),
            original.encode_bytes().unwrap()
        );
    }

    #[test]
    #[cfg(feature = "allocation-counts")]
    fn sparse_phase_work_refuses_before_wide_construction() {
        let key = PhaseScalar::from_signed_decimal("1", 2048).unwrap().key;
        let coarse = PhaseScalar::from_signed_decimal("1", 3).unwrap().key;
        let mut insufficient = 64;
        reset_gmp_counts();
        assert_eq!(
            key.conjugate(&mut insufficient).err(),
            Some(Error::Capacity)
        );
        assert_eq!(
            coarse.multiply(&key, &mut insufficient).err(),
            Some(Error::Capacity)
        );
        assert_eq!(gmp_counts(), (0, 0));
    }

    #[test]
    #[cfg(feature = "allocation-counts")]
    fn representable_sparse_word_path_never_calls_gmp() {
        const SHORT: &[u8] = b"rinfty-sparse-v1\n3\n0 0 -2 0\n1 7 1 1\n3 4 1 0\n";
        reset_gmp_counts();
        let scalar = SparseScalar::decode_bytes(SHORT).unwrap();
        assert_eq!(scalar.encode_bytes().unwrap(), SHORT);
        scalar.checked_add(&scalar).unwrap().encode_bytes().unwrap();
        scalar.checked_sub(&scalar).unwrap().encode_bytes().unwrap();
        scalar.checked_conj().unwrap().encode_bytes().unwrap();
        scalar.checked_mul(&scalar).unwrap().encode_bytes().unwrap();
        assert_eq!(gmp_counts(), (0, 0));
    }

    #[test]
    fn sparse_subtraction_narrows_the_result_at_each_phase() {
        const ZERO: &[u8] = b"rinfty-sparse-v1\n0\n";
        const MINIMUM: &[u8] =
            b"rinfty-sparse-v1\n1\n36893488147419103231 66 -9223372036854775808 0\n";
        const NEXT: &[u8] =
            b"rinfty-sparse-v1\n1\n36893488147419103231 66 -9223372036854775807 0\n";
        const ONE: &[u8] = b"rinfty-sparse-v1\n1\n36893488147419103231 66 1 0\n";
        let zero = SparseScalar::decode_bytes(ZERO).unwrap();
        let minimum = SparseScalar::decode_bytes(MINIMUM).unwrap();
        let successor = SparseScalar::decode_bytes(NEXT).unwrap();
        let one = SparseScalar::decode_bytes(ONE).unwrap();
        assert_eq!(
            minimum
                .checked_sub(&minimum)
                .unwrap()
                .encode_bytes()
                .unwrap(),
            ZERO
        );
        assert_eq!(
            successor
                .checked_sub(&minimum)
                .unwrap()
                .encode_bytes()
                .unwrap(),
            ONE
        );
        assert_eq!(zero.checked_sub(&minimum).err(), Some(Error::Capacity));
        assert_eq!(one.checked_sub(&minimum).err(), Some(Error::Capacity));
    }

    #[test]
    fn both_cutoff_values_and_wide_input_are_canonical() {
        for (digits, wide) in [
            ("18446744073709551615", false),
            ("18446744073709551617", true),
        ] {
            let scalar = PhaseScalar::from_signed_decimal(digits, 66).unwrap();
            assert_eq!(matches!(scalar.key.numerator, Numerator::Wide(_)), wide);
            let wire = scalar.encode_bytes().unwrap();
            assert_eq!(
                PhaseScalar::decode_bytes(&wire)
                    .unwrap()
                    .encode_bytes()
                    .unwrap(),
                wire
            );
        }
        // -(2^131 + 1) over 2^134 has positive canonical key 3*2^131 - 1.
        let scalar =
            PhaseScalar::from_signed_decimal("-2722258935367507707706996859454145691649", 134)
                .unwrap();
        assert_eq!(
            scalar.encode_bytes().unwrap(),
            b"rinfty-sparse-v1\n1\n8166776806102523123120990578362437074943 134 -1 0\n"
        );
        assert_eq!(
            PhaseScalar::from_signed_decimal("-4", 3)
                .unwrap()
                .encode_bytes()
                .unwrap(),
            b"rinfty-sparse-v1\n1\n0 0 -1 0\n"
        );
    }

    #[test]
    fn pilot_distinguishes_canonical_rejection_from_capacity() {
        let historical =
            include_bytes!("../../../../tests/fixtures/rinf_scalar/phase-negative.wire");
        assert_eq!(
            PhaseScalar::decode_bytes(historical)
                .unwrap()
                .encode_bytes()
                .unwrap(),
            historical
        );
        for row in [
            "01 4 1 0", "2 4 1 0", "5 3 1 0", "0 3 -1 0", "1 3 +1 0", "1 3 1 0 ",
        ] {
            let wire = format!("rinfty-sparse-v1\n1\n{row}\n");
            assert_eq!(
                PhaseScalar::decode_bytes(wire.as_bytes()).err(),
                Some(Error::InvalidWire),
                "{row}"
            );
        }
        assert_eq!(
            PhaseScalar::from_signed_decimal("1", MAX_EXPONENT + 1).err(),
            Some(Error::Capacity)
        );
        assert!(PhaseScalar::from_signed_decimal("2", MAX_EXPONENT + 1).is_ok());
        assert_eq!(
            PhaseScalar::decode_bytes(&vec![b'0'; MAX_WIRE_BYTES + 1]).err(),
            Some(Error::Capacity)
        );
        let wide = PhaseScalar::from_signed_decimal("-1", MAX_EXPONENT).unwrap();
        assert_eq!(wide.encode_bytes().err(), Some(Error::Capacity));
    }
}
#[test]
#[cfg(feature = "allocation-counts")]
fn gate_rotation_keeps_the_residual_through_widening_and_demotion() {
    for exponent in [3, 65, 66, 2048] {
        reset_gmp_counts();
        let forward = dyadic_rotation(1, exponent, false).unwrap();
        assert_eq!(gmp_counts(), (0, 0));
        let backward = dyadic_rotation(1, exponent, true).unwrap();
        assert_eq!(backward, [forward[0], -forward[1]]);
        assert_eq!(gmp_counts().0 > 0, exponent > 65);
    }
    assert_eq!(
        dyadic_rotation(1, 66, true).unwrap()[1],
        -std::f64::consts::TAU * 2_f64.powi(-66)
    );
}
