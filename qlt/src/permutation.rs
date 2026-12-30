//! Exact QLT comparison using independent finite references.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    Assurance, CheckedSubject, DRAFT_REPORT_VERSION, Error, Identity, Observation, SubjectIdentity,
};
use crate::contract::{
    self, BasisType, ContractError, EquationCounterexample,
    exact::{Budget, Exact, Matrix},
};
use crate::interchange::native::CoefficientParadigm;
use crate::ir::Effect;

pub const MAX_BITS: usize = 6;
pub const MAX_WORK: usize = 1_000_000;
pub const PROFILE: &str = "exact-permutation-r3-v1";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Assertion {
    Passed,
    Failed(Box<EquationCounterexample>),
}

/// Compare the actual checked body with the independent map `|c> -> |table[c]>`.
/// The reference basis must match the full ordered input and output trees.
pub fn compare_permutation(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    basis: &BasisType,
    table: &[u16],
    work_limit: usize,
) -> Result<Observation<Assertion>, Error> {
    compare(
        subject,
        expected,
        basis,
        Reference::Permutation(table),
        &mut Budget::new(work_limit).observed("qlt_comparison"),
    )
}

pub const DFT_PROFILE: &str = "exact-dft-r3-v1";

/// Compare with the positive, normalized DFT on the ordered basis.
/// No gate synthesis, transform implementation or output reordering is used.
pub fn compare_dft(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    basis: &BasisType,
    dimension: u32,
    work_limit: usize,
) -> Result<Observation<Assertion>, Error> {
    compare(
        subject,
        expected,
        basis,
        Reference::Dft(dimension),
        &mut Budget::new(work_limit).observed("qlt_comparison"),
    )
}

pub(super) enum Reference<'a> {
    Permutation(&'a [u16]),
    Dft(u32),
}

pub(super) fn compare(
    subject: &CheckedSubject,
    expected: &SubjectIdentity,
    basis: &BasisType,
    reference: Reference<'_>,
    budget: &mut Budget,
) -> Result<Observation<Assertion>, Error> {
    let work_limit = budget.remaining();
    subject.require(expected)?;
    let program = &subject.program;
    let bits = basis.bits().map_err(exact_error)?;
    if work_limit > MAX_WORK {
        return Err(Error::WorkLimit);
    }
    if bits > MAX_BITS
        || program.derived_effect() != Effect::Unitary
        || program.coefficient_paradigm() != Some(CoefficientParadigm::R3)
    {
        return Err(Error::Unsupported("expected a small exact R3 unitary"));
    }
    let interface = program.root_interface().ok_or(Error::Unsupported(
        "expected one matching typed quantum input and output",
    ))?;
    if &interface.input != basis || &interface.output != basis {
        return Err(Error::InvalidReference(
            "reference basis differs from the checked basis",
        ));
    }
    let dim = 1 << bits;
    let (expected_matrix, reference, profile) = match reference {
        Reference::Permutation(table) => {
            let (matrix, id) = permutation(dim, table, budget)?;
            (matrix, id, PROFILE)
        }
        Reference::Dft(n) => {
            if n as usize != dim {
                return Err(Error::InvalidReference(
                    "DFT dimension differs from the checked basis",
                ));
            }
            let mut id = Identity::new("qleisli.analysis.positive-dft.v1");
            id.add(&n.to_be_bytes());
            (dft(dim, budget)?, id, DFT_PROFILE)
        }
    };
    let actual = contract::function::verified_meaning(program, &interface.input, budget)
        .map_err(exact_error)?;
    if actual.rows() != dim || actual.cols() != dim {
        return Err(Error::Unsupported(
            "the evaluated matrix has an incompatible shape",
        ));
    }
    let result = match contract::equation_counterexample(
        &actual,
        &expected_matrix,
        &interface.input,
        &interface.output,
    ) {
        Some(entry) => Assertion::Failed(entry),
        None => Assertion::Passed,
    };
    Ok(Observation {
        draft_version: DRAFT_REPORT_VERSION,
        subject: subject.identity().clone(),
        tool_id: "qlt",
        analysis_profile: profile,
        assurance: Assurance::ExactComparison,
        reference_sha256: Some(reference.finish()),
        work_limit,
        work_used: work_limit - budget.remaining(),
        result,
    })
}

/// An independent reference sanity check. There is no Qleisli subject.
pub(super) fn dft_product(
    a: u32,
    b: u32,
    n: u32,
    budget: &mut Budget,
) -> Result<(Assertion, String), Error> {
    if a != b || b != n {
        return Err(Error::InvalidReference(
            "DFT product and identity dimensions differ",
        ));
    }
    let dim = n as usize;
    let left = dft(dim, budget)?;
    let right = dft(dim, budget)?;
    let product = left
        .adjoint(budget)
        .and_then(|m| m.compose(&right, budget))
        .map_err(|_| Error::WorkLimit)?;
    budget.charge(dim * dim).map_err(|_| Error::WorkLimit)?;
    let expected = Matrix::identity(dim).map_err(|_| Error::WorkLimit)?;
    let basis = if dim == 1 {
        BasisType::Unit
    } else {
        BasisType::Bits(dim.trailing_zeros())
    };
    let mut id = Identity::new("qlt.reference.dft-product.v1");
    id.add(&n.to_be_bytes());
    let result = contract::equation_counterexample(&product, &expected, &basis, &basis)
        .map_or(Assertion::Passed, Assertion::Failed);
    Ok((result, id.finish()))
}

fn exact_error(error: ContractError) -> Error {
    if error.is_capacity() {
        Error::WorkLimit
    } else {
        Error::Unsupported("outside the exact unary finite evaluator profile")
    }
}

fn permutation(
    dim: usize,
    table: &[u16],
    budget: &mut Budget,
) -> Result<(Matrix, Identity), Error> {
    if table.len() != dim {
        return Err(Error::InvalidReference(
            "one row index is required per input column",
        ));
    }
    budget
        .charge(dim + 2 * dim * dim)
        .map_err(|_| Error::WorkLimit)?;
    let mut reference = Identity::new("qleisli.analysis.permutation.v1");
    let mut entries = vec![Exact::zero(); dim * dim];
    let mut used_rows = vec![false; dim];
    for (col, &row) in table.iter().enumerate() {
        let used = used_rows
            .get_mut(usize::from(row))
            .ok_or(Error::InvalidReference(
                "permutation row is outside the basis",
            ))?;
        if std::mem::replace(used, true) {
            return Err(Error::InvalidReference(
                "permutation contains a repeated row",
            ));
        }
        entries[usize::from(row) * dim + col] = Exact::one();
        reference.add(&row.to_be_bytes());
    }
    Ok((
        Matrix::new(dim, dim, entries).expect("bounded square reference"),
        reference,
    ))
}

fn dft(dim: usize, budget: &mut Budget) -> Result<Matrix, Error> {
    if !matches!(dim, 1 | 2 | 4 | 8) {
        return Err(Error::Unsupported("DFT requires roots outside R_3"));
    }
    let bits = dim.trailing_zeros() as usize;
    budget
        .charge(bits + 3 * dim * dim)
        .map_err(|_| Error::WorkLimit)?;
    let mut scale = Exact::one();
    for _ in 0..bits {
        scale = scale
            .mul(Exact::inv_sqrt2())
            .map_err(|_| Error::WorkLimit)?;
    }
    let mut entries = Vec::with_capacity(dim * dim);
    for row in 0..dim {
        for col in 0..dim {
            let turns = (row * col % dim) * (8 / dim);
            entries.push(
                Exact::phase(turns as i32)
                    .mul(scale)
                    .map_err(|_| Error::WorkLimit)?,
            );
        }
    }
    Matrix::new(dim, dim, entries).map_err(|_| Error::WorkLimit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_roots_normalization_sign_and_work() {
        for n in [1_usize, 2, 4, 8] {
            let work = n.trailing_zeros() as usize + 3 * n * n;
            assert!(matches!(
                dft(n, &mut Budget::new(work - 1)),
                Err(Error::WorkLimit)
            ));
            let f = dft(n, &mut Budget::new(work)).unwrap();
            assert!(f.is_isometry(&mut Budget::new(MAX_WORK)).unwrap());
        }
        let f = dft(4, &mut Budget::new(MAX_WORK)).unwrap();
        assert_eq!(f.get(1, 1), Some(Exact::new([0, 0, 1, 0], 1).unwrap()));
        assert!(matches!(
            dft(16, &mut Budget::new(MAX_WORK)),
            Err(Error::Unsupported(_))
        ));
    }
}
