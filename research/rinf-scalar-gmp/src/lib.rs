// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Hybrid phase-construction and conjugation pilot for the R∞ scalar.

#[allow(unsafe_code)]
mod gmp;

use gmp::Integer;
use std::str;

const MAX_EXPONENT: u32 = 1_000_000;
pub const MAX_WIRE_BYTES: usize = 256 * 1024;
const SINGLE_TERM_HEADER: &[u8] = b"rinfty-sparse-v1\n1\n";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    InvalidWire,
    Capacity,
}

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

    fn decimal(&self, limit: usize) -> Result<Vec<u8>, Error> {
        match self {
            Self::Small(word) => {
                let digits = word.to_string().into_bytes();
                (digits.len() <= limit)
                    .then_some(digits)
                    .ok_or(Error::Capacity)
            }
            Self::Wide(integer) => integer.decimal(limit).ok_or(Error::Capacity),
        }
    }
}

/// An exact, reduced dyadic phase with unit coefficient 1 or -1.
pub struct PhaseScalar {
    numerator: Numerator,
    exponent: u32,
    negative: bool,
}

impl PhaseScalar {
    fn new(numerator: Numerator, exponent: u32, negative: bool) -> Self {
        let exponent = if matches!(numerator, Numerator::Small(0)) {
            0
        } else {
            exponent
        };
        Self {
            numerator,
            exponent,
            negative,
        }
    }

    fn reduce_word(numerator: i128, exponent: u32, negative: bool) -> Result<Self, Error> {
        if numerator == 0 {
            return Ok(Self::new(Numerator::Small(0), 0, negative));
        }
        let cancelled = numerator.trailing_zeros().min(exponent);
        let numerator = numerator >> cancelled;
        let exponent = exponent - cancelled;
        if exponent == 0 {
            return Ok(Self::new(Numerator::Small(0), 0, negative));
        }
        check_exponent(exponent)?;
        let (remainder, reflect) = if exponent <= 128 {
            let bit = exponent - 1;
            let mask = (1_u128 << bit) - 1;
            let bits = numerator as u128;
            (bits & mask, (bits >> bit) & 1 == 1)
        } else if numerator >= 0 {
            (numerator as u128, false)
        } else {
            return Self::reduce_wide(gmp_decimal(&numerator.to_string())?, exponent, negative);
        };
        let key = match u64::try_from(remainder) {
            Ok(word) => Numerator::Small(word),
            Err(_) => Numerator::from_gmp(gmp_decimal(&remainder.to_string())?),
        };
        Ok(Self::new(key, exponent, negative ^ reflect))
    }

    fn reduce_wide(mut integer: Integer, exponent: u32, negative: bool) -> Result<Self, Error> {
        let exponent = integer.cancel_twos(exponent);
        if exponent == 0 {
            return Ok(Self::new(Numerator::Small(0), 0, negative));
        }
        check_exponent(exponent)?;
        let reflect = integer.reduce_half_turn(exponent - 1);
        Ok(Self::new(
            Numerator::from_gmp(integer),
            exponent,
            negative ^ reflect,
        ))
    }

    /// Build a phase from a canonical signed decimal numerator and a power-of-two denominator.
    pub fn from_signed_decimal(digits: &str, exponent: u32) -> Result<Self, Error> {
        if digits.len() > MAX_WIRE_BYTES {
            return Err(Error::Capacity);
        }
        if !canonical_unsigned(digits)
            && !digits
                .strip_prefix('-')
                .is_some_and(|magnitude| magnitude != "0" && canonical_unsigned(magnitude))
        {
            return Err(Error::InvalidWire);
        }
        match digits.parse::<i128>() {
            Ok(word) => Self::reduce_word(word, exponent, false),
            Err(_) => Self::reduce_wide(gmp_decimal(digits)?, exponent, false),
        }
    }

    pub fn conjugate(&self) -> Result<Self, Error> {
        match &self.numerator {
            Numerator::Small(word) => {
                Self::reduce_word(-i128::from(*word), self.exponent, self.negative)
            }
            Numerator::Wide(integer) => {
                Self::reduce_wide(integer.negated(), self.exponent, self.negative)
            }
        }
    }

    /// Write the existing `rinfty-sparse-v1` format for this one-term scalar.
    pub fn encode_bytes(&self) -> Result<Vec<u8>, Error> {
        let coefficient = if self.negative { "-1" } else { "1" };
        let fields = format!(" {} {} 0\n", self.exponent, coefficient);
        let limit = MAX_WIRE_BYTES - SINGLE_TERM_HEADER.len() - fields.len();
        let digits = self.numerator.decimal(limit)?;
        let mut wire = Vec::with_capacity(SINGLE_TERM_HEADER.len() + digits.len() + fields.len());
        wire.extend_from_slice(SINGLE_TERM_HEADER);
        wire.extend_from_slice(&digits);
        wire.extend_from_slice(fields.as_bytes());
        Ok(wire)
    }

    /// Read a canonical one-term unit phase with the same wire and exponent limits.
    pub fn decode_bytes(wire: &[u8]) -> Result<Self, Error> {
        if wire.len() > MAX_WIRE_BYTES {
            return Err(Error::Capacity);
        }
        let line = wire
            .strip_prefix(SINGLE_TERM_HEADER)
            .and_then(|line| line.strip_suffix(b"\n"))
            .ok_or(Error::InvalidWire)?;
        let line = str::from_utf8(line).map_err(|_| Error::InvalidWire)?;
        let (digits, rest) = line.split_once(' ').ok_or(Error::InvalidWire)?;
        let (exponent, coefficient) = rest.split_once(' ').ok_or(Error::InvalidWire)?;
        if !canonical_unsigned(digits) || !canonical_unsigned(exponent) {
            return Err(Error::InvalidWire);
        }
        let negative = match coefficient {
            "1 0" => false,
            "-1 0" => true,
            _ => return Err(Error::InvalidWire),
        };
        let exponent: u32 = exponent.parse().map_err(|_| Error::Capacity)?;
        check_exponent(exponent)?;
        let odd = digits
            .as_bytes()
            .last()
            .is_some_and(|byte| (byte - b'0') % 2 == 1);
        if (digits == "0" && exponent != 0) || (digits != "0" && !odd) {
            return Err(Error::InvalidWire);
        }
        let numerator = Numerator::from_unsigned_decimal(digits)?;
        if digits != "0" && numerator.bit_length() >= exponent as usize {
            return Err(Error::InvalidWire);
        }
        Ok(Self::new(numerator, exponent, negative))
    }
}

fn canonical_unsigned(digits: &str) -> bool {
    digits == "0"
        || digits
            .as_bytes()
            .first()
            .is_some_and(|digit| (b'1'..=b'9').contains(digit))
            && digits.bytes().all(|digit| digit.is_ascii_digit())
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
        assert!(matches!(original.numerator, Numerator::Small(1)));
        let reflected = original.conjugate().unwrap();
        assert!(matches!(reflected.numerator, Numerator::Wide(_)));
        assert_eq!(
            reflected.encode_bytes().unwrap(),
            b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"
        );
        let round_trip = reflected.conjugate().unwrap();
        assert!(matches!(round_trip.numerator, Numerator::Small(1)));
        assert_eq!(
            round_trip.encode_bytes().unwrap(),
            original.encode_bytes().unwrap()
        );
    }

    #[test]
    fn both_cutoff_values_and_wide_input_are_canonical() {
        for (digits, wide) in [
            ("18446744073709551615", false),
            ("18446744073709551617", true),
        ] {
            let scalar = PhaseScalar::from_signed_decimal(digits, 66).unwrap();
            assert_eq!(matches!(scalar.numerator, Numerator::Wide(_)), wide);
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
        let historical = include_bytes!("../../../tests/fixtures/rinf_scalar/phase-negative.wire");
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
