// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{
    Error, MAX_WIDE_BITS, MAX_WIRE_BYTES, Numerator, Phase, PhaseScalar, canonical_signed,
    canonical_unsigned, check_exponent,
};
use std::cmp::Ordering;
use std::io::Write;

const VERSION: &str = "rinfty-sparse-v1";
const MAX_TERMS: usize = 4096;
const MAX_PRODUCT_PAIRS: usize = 1_000_000;

#[derive(Clone, Copy)]
struct Coefficient {
    numerator: i64,
    exponent: u32,
}

impl Coefficient {
    fn finish(numerator: i128, exponent: u32) -> Result<Option<Self>, Error> {
        if numerator == 0 {
            return Ok(None);
        }
        let cancelled = exponent.min(numerator.trailing_zeros());
        let exponent = exponent - cancelled;
        check_exponent(exponent)?;
        let numerator = i64::try_from(numerator >> cancelled).map_err(|_| Error::Capacity)?;
        Ok(Some(Self {
            numerator,
            exponent,
        }))
    }

    fn combine(self, other: Self, subtract: bool) -> Result<Option<Self>, Error> {
        let exponent = self.exponent.max(other.exponent);
        let left_shift = exponent - self.exponent;
        let right_shift = exponent - other.exponent;
        if left_shift > 63 || right_shift > 63 {
            return Err(Error::Capacity);
        }
        let left = i128::from(self.numerator) << left_shift;
        let right = i128::from(other.numerator) << right_shift;
        // Narrow only after combining equal keys. A standalone negation of
        // i64::MIN can fail even when the exact difference fits.
        let combined = if subtract { left - right } else { left + right };
        Self::finish(combined, exponent)
    }

    fn negate_if(self, negate: bool) -> Result<Self, Error> {
        let numerator = if negate {
            self.numerator.checked_neg().ok_or(Error::Capacity)?
        } else {
            self.numerator
        };
        Ok(Self { numerator, ..self })
    }
}

#[derive(Clone)]
struct Term {
    phase: Phase,
    coefficient: Coefficient,
}

impl Term {
    fn product(&self, other: &Self, wide_bits: &mut usize) -> Result<Option<Self>, Error> {
        let (phase, reflected) = self.phase.multiply(&other.phase, wide_bits)?;
        let product =
            i128::from(self.coefficient.numerator) * i128::from(other.coefficient.numerator);
        let numerator = if reflected { -product } else { product };
        let exponent = self.coefficient.exponent + other.coefficient.exponent;
        Ok(
            Coefficient::finish(numerator, exponent)?
                .map(|coefficient| Self { phase, coefficient }),
        )
    }
}

/// A bounded sequence of strictly increasing phase keys with canonical dyadic coefficients.
pub struct SparseScalar(Vec<Term>);

impl SparseScalar {
    /// Report the smallest phase reader profile that can preserve these terms.
    pub fn requires_wide_phase(&self) -> bool {
        self.0
            .iter()
            .any(|term| matches!(term.phase.numerator, Numerator::Wide(_)))
    }

    pub fn decode_bytes(wire: &[u8]) -> Result<Self, Error> {
        if wire.len() > MAX_WIRE_BYTES {
            return Err(Error::Capacity);
        }
        let text = std::str::from_utf8(wire).map_err(|_| Error::InvalidWire)?;
        let mut lines = text
            .strip_suffix('\n')
            .ok_or(Error::InvalidWire)?
            .split('\n');
        if lines.next() != Some(VERSION) {
            return Err(Error::InvalidWire);
        }
        let count: usize = decimal(lines.next().ok_or(Error::InvalidWire)?, false)?;
        if count > MAX_TERMS {
            return Err(Error::Capacity);
        }
        let mut terms = Vec::<Term>::new();
        for _ in 0..count {
            let term = parse_term(lines.next().ok_or(Error::InvalidWire)?)?;
            if terms
                .last()
                .is_some_and(|last| last.phase.compare(&term.phase) != Ordering::Less)
            {
                return Err(Error::InvalidWire);
            }
            terms.push(term);
        }
        if lines.next().is_some() {
            return Err(Error::InvalidWire);
        }
        Ok(Self(terms))
    }

    pub fn encode_bytes(&self) -> Result<Vec<u8>, Error> {
        encode(
            self.0.len(),
            self.0.iter().map(|term| (&term.phase, term.coefficient)),
        )
    }

    pub fn checked_add(&self, other: &Self) -> Result<Self, Error> {
        self.merge(other, false)
    }

    pub fn checked_sub(&self, other: &Self) -> Result<Self, Error> {
        self.merge(other, true)
    }

    fn merge(&self, other: &Self, subtract: bool) -> Result<Self, Error> {
        let mut left = self.0.iter().peekable();
        let mut right = other.0.iter().peekable();
        let mut terms = Vec::new();
        loop {
            let order = match (left.peek(), right.peek()) {
                (Some(a), Some(b)) => a.phase.compare(&b.phase),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => break,
            };
            let (term, coefficient) = match order {
                Ordering::Less => {
                    let term = left.next().expect("left term exists");
                    (term, Some(term.coefficient))
                }
                Ordering::Greater => {
                    let term = right.next().expect("right term exists");
                    (term, Some(term.coefficient.negate_if(subtract)?))
                }
                Ordering::Equal => {
                    let a = left.next().expect("left term exists");
                    let b = right.next().expect("right term exists");
                    (a, a.coefficient.combine(b.coefficient, subtract)?)
                }
            };
            if let Some(coefficient) = coefficient {
                if terms.len() == MAX_TERMS {
                    return Err(Error::Capacity);
                }
                terms.push(Term {
                    phase: term.phase.clone(),
                    coefficient,
                });
            }
        }
        Ok(Self(terms))
    }

    pub fn checked_conj(&self) -> Result<Self, Error> {
        let mut terms = Vec::with_capacity(self.0.len());
        let mut wide_bits = MAX_WIDE_BITS;
        let first = match self.0.first() {
            Some(first) if first.phase.is_zero() => {
                terms.push(first.clone());
                1
            }
            _ => 0,
        };
        // Reflection reverses the order of all nonzero phase keys.
        for term in self.0[first..].iter().rev() {
            let (phase, reflected) = term.phase.conjugate(&mut wide_bits)?;
            terms.push(Term {
                phase,
                coefficient: term.coefficient.negate_if(reflected)?,
            });
        }
        Ok(Self(terms))
    }

    pub fn checked_mul(&self, other: &Self) -> Result<Self, Error> {
        if self.0.len() * other.0.len() > MAX_PRODUCT_PAIRS {
            return Err(Error::Capacity);
        }
        let mut wide_bits = MAX_WIDE_BITS;
        let mut terms = Vec::<Term>::new();
        for left in &self.0 {
            for right in &other.0 {
                let Some(product) = left.product(right, &mut wide_bits)? else {
                    continue;
                };
                match terms.binary_search_by(|term| term.phase.compare(&product.phase)) {
                    Ok(position) => match terms[position]
                        .coefficient
                        .combine(product.coefficient, false)?
                    {
                        Some(coefficient) => terms[position].coefficient = coefficient,
                        None => {
                            terms.remove(position);
                        }
                    },
                    Err(position) => {
                        if terms.len() == MAX_TERMS {
                            return Err(Error::Capacity);
                        }
                        terms.insert(position, product);
                    }
                }
            }
        }
        Ok(Self(terms))
    }

    pub(super) fn into_phase(self) -> Result<PhaseScalar, Error> {
        let [term]: [Term; 1] = self.0.try_into().map_err(|_| Error::InvalidWire)?;
        if term.coefficient.exponent != 0 || !matches!(term.coefficient.numerator, -1 | 1) {
            return Err(Error::InvalidWire);
        }
        Ok(PhaseScalar {
            key: term.phase,
            negative: term.coefficient.numerator < 0,
        })
    }
}

fn decimal<T: std::str::FromStr>(field: &str, signed: bool) -> Result<T, Error> {
    if !(if signed {
        canonical_signed(field)
    } else {
        canonical_unsigned(field)
    }) {
        return Err(Error::InvalidWire);
    }
    field.parse().map_err(|_| Error::Capacity)
}

fn parse_term(line: &str) -> Result<Term, Error> {
    let mut fields = line.split(' ');
    let [
        Some(digits),
        Some(exponent),
        Some(numerator),
        Some(power),
        None,
    ] = std::array::from_fn(|_| fields.next())
    else {
        return Err(Error::InvalidWire);
    };
    if !canonical_unsigned(digits) {
        return Err(Error::InvalidWire);
    }
    let exponent: u32 = decimal(exponent, false)?;
    let coefficient = Coefficient {
        numerator: decimal(numerator, true)?,
        exponent: decimal(power, false)?,
    };
    check_exponent(exponent.max(coefficient.exponent))?;
    if coefficient.numerator == 0 || (coefficient.exponent != 0 && coefficient.numerator % 2 == 0) {
        return Err(Error::InvalidWire);
    }
    Ok(Term {
        phase: Phase::from_fields(digits, exponent)?,
        coefficient,
    })
}

fn encode<'a>(
    count: usize,
    terms: impl Iterator<Item = (&'a Phase, Coefficient)>,
) -> Result<Vec<u8>, Error> {
    let mut wire = format!("{VERSION}\n{count}\n").into_bytes();
    for (phase, coefficient) in terms {
        let mut fields = [0; 64];
        let mut remaining = &mut fields[..];
        writeln!(
            remaining,
            " {} {} {}",
            phase.exponent, coefficient.numerator, coefficient.exponent
        )
        .expect("two u32 fields and one i64 field fit");
        let written = 64 - remaining.len();
        let limit = MAX_WIRE_BYTES
            .checked_sub(wire.len() + written)
            .ok_or(Error::Capacity)?;
        phase.numerator.append_decimal(&mut wire, limit)?;
        wire.extend_from_slice(&fields[..written]);
    }
    Ok(wire)
}

pub(super) fn encode_single(phase: &PhaseScalar) -> Result<Vec<u8>, Error> {
    let coefficient = Coefficient {
        numerator: if phase.negative { -1 } else { 1 },
        exponent: 0,
    };
    encode(1, std::iter::once((&phase.key, coefficient)))
}
