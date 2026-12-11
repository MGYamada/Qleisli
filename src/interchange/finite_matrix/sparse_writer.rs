//! Candidate GMP-free writer for the sparse finite matrix basis in #458.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::super::json::{self, Value};
use super::{Exact, Matrix, Result};

const RADIX: u64 = 1_000_000_000_000_000_000;
const LIMBS: usize = 5;

/// Big-endian decimal limbs. Aligning two signed i128 dyadics whose
/// exponents differ by up to 126 bits and adding them needs at most
/// 255 magnitude bits. Five base-10^18 limbs cover that calculation.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Magnitude([u64; LIMBS]);

impl Magnitude {
    const ZERO: Self = Self([0; LIMBS]);

    fn aligned(numerator: i128, shift: u32) -> Self {
        let mut remaining = numerator.unsigned_abs();
        let mut limbs = [0; LIMBS];
        for limb in limbs.iter_mut().rev() {
            *limb = (remaining % u128::from(RADIX)) as u64;
            remaining /= u128::from(RADIX);
        }
        for _ in 0..shift {
            let mut carry = 0;
            for limb in limbs.iter_mut().rev() {
                let doubled = *limb * 2 + carry;
                *limb = doubled % RADIX;
                carry = doubled / RADIX;
            }
            debug_assert_eq!(carry, 0);
        }
        Self(limbs)
    }

    fn add(self, other: Self) -> Self {
        let mut limbs = self.0;
        let mut carry = 0;
        for (left, right) in limbs.iter_mut().zip(other.0).rev() {
            let sum = *left + right + carry;
            *left = sum % RADIX;
            carry = sum / RADIX;
        }
        debug_assert_eq!(carry, 0);
        Self(limbs)
    }

    fn subtract(self, other: Self) -> Self {
        let mut limbs = self.0;
        let mut borrow = 0;
        for (left, right) in limbs.iter_mut().zip(other.0).rev() {
            let required = right + borrow;
            borrow = u64::from(*left < required);
            *left = *left + borrow * RADIX - required;
        }
        debug_assert_eq!(borrow, 0);
        Self(limbs)
    }

    fn halve(&mut self) {
        let mut carry = 0;
        for limb in &mut self.0 {
            let next = *limb % 2;
            *limb = (*limb + carry * RADIX) / 2;
            carry = next;
        }
        debug_assert_eq!(carry, 0);
    }

    fn decimal(self, negative: bool) -> String {
        use std::fmt::Write as _;
        let mut digits = String::new();
        for limb in self.0.into_iter().skip_while(|&digit| digit == 0) {
            if digits.is_empty() {
                if negative {
                    digits.push('-');
                }
                let _ = write!(digits, "{limb}");
            } else {
                let _ = write!(digits, "{limb:018}");
            }
        }
        digits
    }
}

fn combine(left: (i128, u32), right: (i128, u32), subtract_left: bool) -> (Magnitude, bool, u32) {
    let exponent = left.1.max(right.1);
    let left_negative = (left.0 < 0) ^ subtract_left;
    let right_negative = right.0 < 0;
    let left = Magnitude::aligned(left.0, exponent - left.1);
    let right = Magnitude::aligned(right.0, exponent - right.1);
    let (magnitude, negative) = if left_negative == right_negative {
        (left.add(right), left_negative)
    } else if left >= right {
        (left.subtract(right), left_negative)
    } else {
        (right.subtract(left), right_negative)
    };
    (magnitude, negative, exponent)
}

fn term(
    phase: &str,
    phase_exponent: u64,
    (mut magnitude, negative, mut exponent): (Magnitude, bool, u32),
) -> Option<Value> {
    if magnitude == Magnitude::ZERO {
        return None;
    }
    while exponent != 0 && magnitude.0[LIMBS - 1] % 2 == 0 {
        magnitude.halve();
        exponent -= 1;
    }
    Some(Value::Array(vec![
        Value::String(phase.into()),
        Value::Number(phase_exponent),
        Value::String(magnitude.decimal(negative)),
        Value::Number(u64::from(exponent)),
    ]))
}

fn entry(value: Exact) -> Value {
    let [a, b, c, d] = value.dyadics();
    let direct = |(n, exponent): (i128, u32)| (Magnitude::aligned(n, 0), n < 0, exponent);
    Value::Array(
        [
            term("0", 0, direct(a)),
            term("1", 3, combine(b, d, false)),
            term("1", 2, direct(c)),
            term("3", 3, combine(b, d, true)),
        ]
        .into_iter()
        .flatten()
        .collect(),
    )
}

fn encode(matrix: &Matrix) -> Result<Vec<u8>> {
    json::encode(&Value::object([
        ("format", Value::String(super::FORMAT.into())),
        ("version", Value::Number(2)),
        ("domain", Value::String("rinfty-dyadic".into())),
        ("rows", Value::Number(matrix.rows() as u64)),
        ("cols", Value::Number(matrix.cols() as u64)),
        (
            "entries",
            Value::Array(matrix.entries().iter().copied().map(entry).collect()),
        ),
    ]))
}

#[test]
fn sparse_matrix_writer_keeps_full_width_legacy_values() {
    let scalar =
        Exact::from_dyadics([(i128::MIN, 0), (i128::MIN, 0), (i128::MAX, 0), (1, 126)]).unwrap();
    let matrix = Matrix::new(1, 2, vec![scalar, Exact::zero()]).unwrap();
    let expected = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/rinf_scalar/sparse-matrix-boundary.json"
    ));
    assert_eq!(encode(&matrix).unwrap(), expected);
}

#[test]
fn sparse_matrix_writer_omits_zero_and_reduces_dyadics() {
    let scalar = Exact::from_dyadics([(0, 0), (1, 3), (0, 0), (1, 3)]).unwrap();
    assert_eq!(
        json::encode(&entry(scalar)).unwrap(),
        b"[[\"1\",3,\"1\",2]]\n",
    );
    let negative = Exact::from_dyadics([(0, 0), (1, 0), (0, 0), (-1, 0)]).unwrap();
    assert_eq!(
        json::encode(&entry(negative)).unwrap(),
        b"[[\"3\",3,\"-2\",0]]\n",
    );
}
