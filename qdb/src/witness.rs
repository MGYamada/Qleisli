//! Compare the decoded matrix word in the written output order, with full phase.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{Failure, Value, string};
use crate::{
    analysis::Error,
    contract::exact::{Budget, Exact, ExactError, Matrix},
};

const MAX_WORK: usize = 65_536 + 16;

fn atom(gate: u8) -> Result<Matrix, ExactError> {
    let one = Exact::one();
    let zero = Exact::zero();
    let h = Exact::inv_sqrt2();
    let entries = match gate {
        b'I' => return Matrix::identity(2),
        b'H' => vec![h, h, h, h.neg()?],
        b'X' => vec![zero, one, one, zero],
        b'Z' => vec![one, zero, zero, Exact::integer(-1)],
        _ => unreachable!("validated QDB atom"),
    };
    Matrix::new(2, 2, entries)
}

fn evaluate(rows: &[String], width: usize, budget: &mut Budget) -> Result<Matrix, ExactError> {
    let mut wire = |i: usize| {
        let mut result = Matrix::identity(2)?;
        for row in rows {
            result = result.compose(&atom(row.as_bytes()[i])?, budget)?;
        }
        Ok::<_, ExactError>(result)
    };
    let low = wire(0)?;
    if width == 1 {
        Ok(low)
    } else {
        low.tensor(&wire(1)?, budget)
    }
}

// Each output label selects an input slot. Only the row is reindexed.
fn physical(row: usize, order: &[usize]) -> usize {
    order
        .iter()
        .enumerate()
        .fold(0, |value, (i, slot)| value | (((row >> i) & 1) << slot))
}

pub(super) fn compare(rows: &[String], order: &[usize], claim: &str) -> Result<Value, Failure> {
    let mut budget = Budget::new(MAX_WORK);
    let actual = evaluate(rows, order.len(), &mut budget).map_err(|_| Error::WorkLimit)?;
    let size = actual.rows();
    let expected = if claim == "Z" {
        atom(b'Z')
    } else {
        Matrix::identity(size)
    }
    .map_err(|_| Error::WorkLimit)?;
    let mut first = None;
    let mut negative = true;
    for row in 0..size {
        let decoded = physical(row, order);
        for column in 0..size {
            let a = actual.get(decoded, column).expect("ordered output");
            let b = expected.get(row, column).expect("requested output");
            negative &= a == b.neg().map_err(|_| Error::WorkLimit)?;
            if a != b && first.is_none() {
                first = Some((row, column, decoded, a, b));
            }
        }
    }
    let witness = match first {
        None => Value::Null,
        Some((row, column, decoded, a, b)) => {
            // A permutation alone or a single changed sign need not explain
            // the whole difference. Classify only after checking every entry.
            let kind = if negative {
                "phase"
            } else if actual == expected {
                "axis_order"
            } else {
                "entry"
            };
            Value::object([
                ("kind", string(kind)),
                ("row", Value::Number(row as u64)),
                ("column", Value::Number(column as u64)),
                ("implementation_row", Value::Number(decoded as u64)),
                ("actual", string(a.diagnostic())),
                ("expected", string(b.diagnostic())),
            ])
        }
    };
    Ok(Value::object([
        (
            "outcome",
            string(if witness == Value::Null {
                "equal"
            } else {
                "different"
            }),
        ),
        ("witness", witness),
        ("work_limit", Value::Number(MAX_WORK as u64)),
        (
            "work_used",
            Value::Number((MAX_WORK - budget.remaining()) as u64),
        ),
    ]))
}
