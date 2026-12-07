//! Exact QLT comparison using a separately supplied permutation table.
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
    if table.len() != dim {
        return Err(Error::InvalidReference(
            "one row index is required per input column",
        ));
    }
    let mut budget = Budget::new(work_limit);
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
    let expected_matrix = Matrix::new(dim, dim, entries).expect("bounded square reference");
    let actual = contract::function::verified_meaning(program, &interface.input, &mut budget)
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
        analysis_profile: PROFILE,
        assurance: Assurance::ExactComparison,
        reference_sha256: Some(reference.finish()),
        work_limit,
        work_used: work_limit - budget.remaining(),
        result,
    })
}

fn exact_error(error: ContractError) -> Error {
    if error.is_capacity() {
        Error::WorkLimit
    } else {
        Error::Unsupported("outside the exact unary finite evaluator profile")
    }
}
