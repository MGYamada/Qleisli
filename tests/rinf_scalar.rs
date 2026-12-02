// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::exact_scalar::{ScalarError, SparseScalar};

#[test]
fn canonical_addition_matches_the_reference_bytes() {
    let left = include_str!("fixtures/rinf_scalar/left.wire");
    let right = include_str!("fixtures/rinf_scalar/right.wire");
    let sum = include_str!("fixtures/rinf_scalar/sum.wire");
    let a = SparseScalar::decode(left).unwrap();
    let b = SparseScalar::decode(right).unwrap();
    assert_eq!(a.encode(), left);
    assert_eq!(b.encode(), right);
    assert_eq!(a.checked_add(&b).unwrap().encode(), sum);
    assert_eq!(
        b.checked_add(&a).unwrap(),
        SparseScalar::decode(sum).unwrap()
    );
}

#[test]
fn narrowing_checks_the_normalized_sum() {
    let last = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 9223372036854775807 1\n").unwrap();
    let twice = last.checked_add(&last).unwrap();
    assert_eq!(
        twice.encode(),
        "rinfty-sparse-v1\n1\n0 0 9223372036854775807 0\n"
    );
    let one = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 0\n").unwrap();
    assert_eq!(twice.checked_add(&one), Err(ScalarError::Capacity));
    let tiny = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 4096\n").unwrap();
    assert_eq!(one.checked_add(&tiny), Err(ScalarError::Capacity));
    let min = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n").unwrap();
    assert_eq!(
        min.encode(),
        "rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n"
    );
    assert_eq!(min.checked_add(&min), Err(ScalarError::Capacity));
}

#[test]
fn wide_sum_cancels_every_available_denominator_bit() {
    for (exponent, numerator, expected) in [(65, 1, "1 2"), (61, 1, "4 0"), (65, -1, "-1 2")] {
        let last = i64::MAX * numerator;
        let a =
            SparseScalar::decode(&format!("rinfty-sparse-v1\n1\n0 0 {last} {exponent}\n")).unwrap();
        let b = SparseScalar::decode(&format!(
            "rinfty-sparse-v1\n1\n0 0 {numerator} {exponent}\n"
        ))
        .unwrap();
        assert_eq!(
            a.checked_add(&b).unwrap().encode(),
            format!("rinfty-sparse-v1\n1\n0 0 {expected}\n")
        );
    }
}

#[test]
fn transport_rejects_malformed_and_over_capacity_input() {
    for wire in [
        "rinfty-sparse-v1\n0",
        "rinfty-sparse-v1\n0\r\n",
        "rinfty-sparse-v1\n00\n",
        "rinfty-sparse-v1\n0\n\n",
        "rinfty-sparse-v1\n1\n",
        "rinfty-sparse-v1\n1\n0 0 -0 0\n",
        "rinfty-sparse-v1\n1\n0 0 2 1\n",
        "rinfty-sparse-v1\n1\n0 2 1 0\n",
        "rinfty-sparse-v1\n1\n1 1 1 0\n",
        "rinfty-sparse-v1\n1\n2 4 1 0\n",
        "rinfty-sparse-v1\n2\n3 4 1 0\n5 5 1 0\n",
        "rinfty-sparse-v1\n2\n1 3 1 0\n1 3 -1 0\n",
    ] {
        assert_eq!(
            SparseScalar::decode(wire),
            Err(ScalarError::InvalidWire),
            "{wire:?}"
        );
    }
    for wire in [
        "rinfty-sparse-v1\n4097\n",
        "rinfty-sparse-v1\n1\n1 1000001 1 0\n",
        "rinfty-sparse-v1\n1\n0 0 9223372036854775808 0\n",
    ] {
        assert_eq!(SparseScalar::decode(wire), Err(ScalarError::Capacity));
    }
}
