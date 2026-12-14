//! GMP-free codec for the sparse finite matrix basis in #458.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::super::json::{self, Value};
use super::super::{Error, Result, contract_error};
use crate::contract::exact::{Budget, Exact, MAX_DENOMINATOR_BITS, MAX_MATRIX_DIMENSION, Matrix};
use crate::contract::{ContractError, DEFAULT_EXACT_WORK};

const FORMAT: &str = "qleisli.finite-matrix";
const RADIX: u64 = 1_000_000_000_000_000_000;
const LIMBS: usize = 7;
const DOMAIN: &str = "rinfty-dyadic";
const PHASE_KEYS: [(&str, u64); 4] = [("0", 0), ("1", 3), ("1", 2), ("3", 3)];
const NUMERATOR_LIMIT: &str =
    "57896044618658097711785492504343953926634992332820282019728792003956564819968"; // 2^255

/// Big-endian decimal limbs. Every basis sum or difference uses at most
/// 255 input magnitude bits, a shift of at most 126 bits and one carry.
/// Seven base-10^18 limbs hold that intermediate before reduction.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Magnitude([u64; LIMBS]);

impl Magnitude {
    const ZERO: Self = Self([0; LIMBS]);

    fn from_u128(mut remaining: u128) -> Self {
        let mut limbs = [0; LIMBS];
        for limb in limbs.iter_mut().rev() {
            *limb = (remaining % u128::from(RADIX)) as u64;
            remaining /= u128::from(RADIX);
        }
        Self(limbs)
    }

    fn from_decimal(digits: &str) -> Result<Self> {
        let mut end = digits.len();
        let mut limbs = [0; LIMBS];
        for limb in limbs.iter_mut().rev().take(digits.len().div_ceil(18)) {
            let start = end.saturating_sub(18);
            *limb = digits[start..end]
                .parse()
                .map_err(|_| Error::format("expected unsigned decimal digits"))?;
            end = start;
        }
        Ok(Self(limbs))
    }

    fn to_u128(self) -> Option<u128> {
        self.0.iter().try_fold(0u128, |value, &limb| {
            value
                .checked_mul(u128::from(RADIX))?
                .checked_add(u128::from(limb))
        })
    }

    fn scaled(mut self, shift: u32) -> Self {
        for _ in 0..shift {
            let mut carry = 0;
            for limb in self.0.iter_mut().rev() {
                let doubled = *limb * 2 + carry;
                *limb = doubled % RADIX;
                carry = doubled / RADIX;
            }
            debug_assert_eq!(carry, 0);
        }
        self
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

#[derive(Clone, Copy)]
struct Dyadic {
    magnitude: Magnitude,
    negative: bool,
    exponent: u32,
}

impl Dyadic {
    const ZERO: Self = Self {
        magnitude: Magnitude::ZERO,
        negative: false,
        exponent: 0,
    };

    fn from_coordinate((numerator, exponent): (i128, u32)) -> Self {
        Self {
            magnitude: Magnitude::from_u128(numerator.unsigned_abs()),
            negative: numerator < 0,
            exponent,
        }
    }

    fn negated(mut self) -> Self {
        self.negative = !self.negative;
        self
    }

    fn add(self, other: Self) -> Self {
        let exponent = self.exponent.max(other.exponent);
        let left = self.magnitude.scaled(exponent - self.exponent);
        let right = other.magnitude.scaled(exponent - other.exponent);
        let (magnitude, negative) = if self.negative == other.negative {
            (left.add(right), self.negative)
        } else if left >= right {
            (left.subtract(right), self.negative)
        } else {
            (right.subtract(left), other.negative)
        };
        Self {
            magnitude,
            negative,
            exponent,
        }
    }

    fn reduced(mut self) -> Self {
        if self.magnitude == Magnitude::ZERO {
            return Self::ZERO;
        }
        while self.exponent != 0 && self.magnitude.0[LIMBS - 1] % 2 == 0 {
            self.magnitude.halve();
            self.exponent -= 1;
        }
        self
    }

    fn half(mut self) -> Self {
        self.exponent += 1;
        self
    }

    fn exact_coordinate(self) -> Result<(i128, u32)> {
        let reduced = self.reduced();
        let capacity = || Error::limit("reconstructed coordinate exceeds finite matrix limits");
        if reduced.exponent > MAX_DENOMINATOR_BITS {
            return Err(capacity());
        }
        let magnitude = reduced.magnitude.to_u128().ok_or_else(capacity)?;
        let numerator = if reduced.negative && magnitude == i128::MIN.unsigned_abs() {
            i128::MIN
        } else {
            let value = i128::try_from(magnitude).map_err(|_| capacity())?;
            if reduced.negative { -value } else { value }
        };
        Ok((numerator, reduced.exponent))
    }
}

fn term((phase, phase_exponent): (&str, u64), value: Dyadic) -> Option<Value> {
    let reduced = value.reduced();
    if reduced.magnitude == Magnitude::ZERO {
        return None;
    }
    Some(Value::Array(vec![
        Value::String(phase.into()),
        Value::Number(phase_exponent),
        Value::String(reduced.magnitude.decimal(reduced.negative)),
        Value::Number(u64::from(reduced.exponent)),
    ]))
}

fn entry(value: Exact) -> Value {
    let [a, b, c, d] = value.dyadics().map(Dyadic::from_coordinate);
    Value::Array(
        PHASE_KEYS
            .into_iter()
            .zip([a, b.add(d), c, d.add(b.negated())])
            .filter_map(|(phase, value)| term(phase, value))
            .collect(),
    )
}

/// Encode exact input without normalizing through machine-word coordinates.
/// Acceptance still requires the native checker to compare the exact matrix
/// with the independently bound request.
pub fn encode(matrix: &Matrix) -> Result<Vec<u8>> {
    json::encode(&Value::object([
        ("format", Value::String(FORMAT.into())),
        ("version", Value::Number(2)),
        ("domain", Value::String(DOMAIN.into())),
        ("rows", Value::Number(matrix.rows() as u64)),
        ("cols", Value::Number(matrix.cols() as u64)),
        (
            "entries",
            Value::Array(matrix.entries().iter().copied().map(entry).collect()),
        ),
    ]))
}

fn read_term(value: &Value) -> Result<(usize, Dyadic)> {
    let [phase_numerator, phase_exponent, numerator, denominator] = value.array()? else {
        return Err(Error::format(
            "expected four fields in a sparse matrix term",
        ));
    };
    let phase = (phase_numerator.text()?, phase_exponent.number()?);
    let index = PHASE_KEYS
        .iter()
        .position(|key| *key == phase)
        .ok_or_else(|| Error::format("phase key is outside the canonical R3 basis"))?;
    let text = numerator.text()?;
    if text.len() > 78 {
        return Err(Error::limit("sparse coefficient exceeds its byte limit"));
    }
    let (digits, negative) = text
        .strip_prefix('-')
        .map_or((text, false), |digits| (digits, true));
    if digits.is_empty() || digits.starts_with('0') || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Error::format("expected a nonzero canonical signed decimal"));
    }
    if digits.len() > NUMERATOR_LIMIT.len()
        || (digits.len() == NUMERATOR_LIMIT.len() && digits >= NUMERATOR_LIMIT)
    {
        return Err(Error::limit(
            "sparse coefficient exceeds its magnitude limit",
        ));
    }
    let exponent = denominator.number()?;
    if exponent > u64::from(MAX_DENOMINATOR_BITS) {
        return Err(Error::limit(
            "sparse coefficient denominator exponent exceeds 126",
        ));
    }
    let magnitude = Magnitude::from_decimal(digits)?;
    if exponent != 0 && magnitude.0[LIMBS - 1] % 2 == 0 {
        return Err(Error::format("expected a reduced dyadic coefficient"));
    }
    Ok((
        index,
        Dyadic {
            magnitude,
            negative,
            exponent: exponent as u32,
        },
    ))
}

fn read_entry(value: &Value) -> Result<Exact> {
    let terms = value.array()?;
    if terms.len() > 4 {
        return Err(Error::format("too many terms for the R3 basis"));
    }
    let mut coefficients = [Dyadic::ZERO; 4];
    let mut previous = None;
    for term in terms {
        let (index, dyadic) = read_term(term)?;
        if previous.is_some_and(|previous| previous >= index) {
            return Err(Error::format(
                "expected strictly increasing sparse phase keys",
            ));
        }
        coefficients[index] = dyadic;
        previous = Some(index);
    }
    let [a, u, c, v] = coefficients;
    Exact::from_dyadics([
        a.exact_coordinate()?,
        u.add(v.negated()).half().exact_coordinate()?,
        c.exact_coordinate()?,
        u.add(v).half().exact_coordinate()?,
    ])
    .map_err(ContractError::from)
    .map_err(contract_error)
}

/// Read one version-2 matrix and charge its size before converting entries.
/// No older matrix wire is tried if decoding fails.
pub fn decode(bytes: &[u8], budget: &mut Budget) -> Result<Matrix> {
    if budget.remaining() > DEFAULT_EXACT_WORK {
        return Err(Error::limit(
            "finite matrix budget exceeds the shared exact-work ceiling",
        ));
    }
    let value = json::parse(bytes)?;
    value.fields(&["format", "version", "domain", "rows", "cols", "entries"])?;
    if value.field("format")?.text()? != FORMAT
        || value.field("version")?.number()? != 2
        || value.field("domain")?.text()? != DOMAIN
    {
        return Err(Error::format("unsupported sparse finite matrix wire"));
    }
    let dimension = |name: &str| {
        let n = value.field(name)?.number()?;
        if n == 0 || n > MAX_MATRIX_DIMENSION as u64 {
            return Err(
                Error::limit("sparse matrix dimension exceeds its finite profile")
                    .at(format!("/{name}")),
            );
        }
        Ok(n as usize)
    };
    let rows = dimension("rows")?;
    let cols = dimension("cols")?;
    let entries = value.field("entries")?.array()?;
    if entries.len() != rows * cols {
        return Err(
            Error::format("sparse matrix entry count differs from rows*cols").at("/entries"),
        );
    }
    budget
        .charge(4 * entries.len())
        .map_err(ContractError::from)
        .map_err(contract_error)?;
    let decoded = entries
        .iter()
        .enumerate()
        .map(|(index, value)| {
            read_entry(value).map_err(|error| error.at(format!("/entries/{index}")))
        })
        .collect::<Result<Vec<_>>>()?;
    Matrix::new(rows, cols, decoded)
        .map_err(ContractError::from)
        .map_err(contract_error)
}

#[test]
fn sparse_matrix_codec_keeps_full_width_legacy_values() {
    let boundary =
        Exact::from_dyadics([(i128::MIN, 0), (i128::MIN, 0), (i128::MAX, 0), (1, 126)]).unwrap();
    let coordinates = [
        (i128::MIN, 0),
        (i128::MAX, 0),
        (i128::MAX, 126),
        (1, 126),
        (-5, 125),
        (3, 1),
        (0, 0),
    ];
    let mut entries = vec![boundary, Exact::zero()];
    for b in coordinates {
        for d in coordinates {
            entries.push(Exact::from_dyadics([(i128::MAX, 50), b, (i128::MIN, 0), d]).unwrap());
        }
    }
    let cols = entries.len();
    let matrix = Matrix::new(1, cols, entries).unwrap();
    let expected = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/rinf_scalar/sparse-matrix-boundary.json"
    ));
    assert_eq!(encode(&matrix).unwrap(), expected);
    let mut budget = Budget::new(4 * cols);
    let recovered = decode(expected, &mut budget).unwrap();
    assert_eq!((recovered.rows(), recovered.cols()), (1, cols));
    assert_eq!(recovered.entries(), matrix.entries());
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn maximum_dense_sparse_matrix_round_trips() {
    let size = MAX_MATRIX_DIMENSION;
    let scalar = Exact::from_dyadics([(1, 0), (1, 0), (1, 0), (2, 0)]).unwrap();
    let matrix = Matrix::new(size, size, vec![scalar; size * size]).unwrap();
    let mut budget = Budget::new(4 * size * size);
    let decoded = decode(&encode(&matrix).unwrap(), &mut budget).unwrap();
    assert_eq!((decoded.rows(), decoded.cols()), (size, size));
    assert_eq!(decoded.entries(), matrix.entries());
    assert_eq!(budget.remaining(), 0);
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

#[test]
fn sparse_matrix_codec_matches_the_finite_lean_refusals() {
    for (terms, code) in [
        (r#"[["0",0,"1",0],["0",0,"1",0]]"#, "format"),
        (r#"[["1",3,"1",0],["0",0,"1",0]]"#, "format"),
        (r#"[["1",4,"1",0]]"#, "format"),
        (r#"[["01",3,"1",0]]"#, "format"),
        (r#"[["0",0,"-0",0]]"#, "format"),
        (r#"[["0",0,"0",0]]"#, "format"),
        (r#"[["0",0,"01",0]]"#, "format"),
        (r#"[["0",0,"+1",0]]"#, "format"),
        (r#"[["0",0,"2",1]]"#, "format"),
        (
            r#"[["0",0,"57896044618658097711785492504343953926634992332820282019728792003956564819968",0]]"#,
            "limit",
        ),
        (
            r#"[["0",0,"170141183460469231731687303715884105728",0]]"#,
            "limit",
        ),
        (r#"[["0",0,"1",127]]"#, "limit"),
        (r#"[["1",3,"1",126]]"#, "limit"),
    ] {
        let value = json::parse(terms.as_bytes()).unwrap();
        assert_eq!(read_entry(&value).unwrap_err().code, code, "{terms}");
    }

    let matrix = Matrix::new(1, 1, vec![Exact::zero()]).unwrap();
    let old_wire = br#"{"format":"qleisli.finite-matrix","version":1,"domain":"zeta8-dyadic-v1","rows":1,"cols":1,"entries":[[{"numerator":"0","denominator_bits":0},{"numerator":"0","denominator_bits":0},{"numerator":"0","denominator_bits":0},{"numerator":"0","denominator_bits":0}]]}"#.to_vec();
    let wire = encode(&matrix).unwrap();
    let wire_text = std::str::from_utf8(&wire).unwrap();
    for malformed in [
        old_wire,
        wire_text
            .replacen(r#"{"cols":1,"#, r#"{"cols":1,"cols":1,"#, 1)
            .into_bytes(),
        wire_text
            .replacen(r#""cols":1"#, r#""cols":2"#, 1)
            .into_bytes(),
        format!("{wire_text}null").into_bytes(),
    ] {
        let mut budget = Budget::new(4);
        assert_eq!(decode(&malformed, &mut budget).unwrap_err().code, "format");
        assert_eq!(budget.remaining(), 4);
    }
    for budget in [3, DEFAULT_EXACT_WORK + 1] {
        let mut budget = Budget::new(budget);
        assert_eq!(decode(&wire, &mut budget).unwrap_err().code, "limit");
    }
}
