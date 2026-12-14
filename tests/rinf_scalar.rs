// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::contract::exact::Exact;
use qleisli::exact_scalar::{RawTerm, ScalarError, SparseScalar};
use std::fmt::Write;

#[test]
fn byte_transport_matches_the_scalar_wire_fixtures() {
    let left = include_bytes!("fixtures/rinf_scalar/left.wire");
    let right = include_bytes!("fixtures/rinf_scalar/right.wire");
    let sum = include_bytes!("fixtures/rinf_scalar/sum.wire");
    let a = SparseScalar::decode_bytes(left).unwrap();
    let b = SparseScalar::decode_bytes(right).unwrap();
    assert_eq!(a.encode_bytes(), left);
    assert_eq!(b.encode_bytes(), right);
    assert_eq!(a.checked_add(&b).unwrap().encode_bytes(), sum);
    assert_eq!(
        SparseScalar::decode_bytes(b"\xff\n"),
        Err(ScalarError::InvalidWire)
    );
    assert_eq!(
        SparseScalar::decode_bytes(&vec![0xff; 256 * 1024 + 1]),
        Err(ScalarError::Capacity)
    );
}

#[test]
fn the_word_reader_refuses_wide_keys_with_capacity() {
    // 2^64 + 1 over 2^66 is canonical (odd and below the half turn), but its key needs
    // 65 bits. The word codec never reads it; only the bundled checker's wide reader may.
    let wide = b"rinfty-sparse-v1\n1\n18446744073709551617 66 1 0\n";
    assert_eq!(SparseScalar::decode_bytes(wide), Err(ScalarError::Capacity));
    let word = b"rinfty-sparse-v1\n1\n18446744073709551615 66 1 0\n";
    assert_eq!(
        SparseScalar::decode_bytes(word).unwrap().encode_bytes(),
        word
    );
}

#[test]
fn raw_support_normalization_matches_canonical_bytes() {
    let raw =
        |phase_numerator, phase_exponent, coefficient_numerator, coefficient_exponent| RawTerm {
            phase_numerator,
            phase_exponent,
            coefficient_numerator,
            coefficient_exponent,
        };
    let input = [
        raw(1, 2, 2, 1),
        raw(2, 4, -4, 2),
        raw(0, 4096, -6, 2),
        raw(1, 3, 1, 0),
        raw(1, 4096, 8, 2),
        raw(3, 3, 0, 5),
        raw(1, 2, 6, 2),
    ];
    let normalized = SparseScalar::checked_normalize(&input).unwrap().unwrap();
    let expected = include_bytes!("fixtures/rinf_scalar/normalized-support.wire");
    assert_eq!(normalized.encode_bytes(), expected);
    assert_eq!(SparseScalar::decode_bytes(expected).unwrap(), normalized);
    assert_eq!(
        SparseScalar::checked_normalize(&[raw(0, 0, -3, 1), raw(1, 4096, 2, 0), raw(1, 2, 5, 1)]),
        Ok(Some(normalized))
    );
    assert_eq!(
        SparseScalar::checked_normalize(&[raw(1, 1, 0, 0)]),
        Ok(None)
    );
    assert_eq!(
        SparseScalar::checked_normalize(&[raw(0, 0, 1, 1_000_001)]),
        Err(ScalarError::Capacity)
    );
}

#[test]
fn normalization_boundary_pairs_preserve_value_and_canonical_bytes() {
    let coefficient_wire =
        |numerator, exponent| format!("rinfty-sparse-v1\n1\n0 0 {numerator} {exponent}\n");
    let coefficient = |numerator, exponent| {
        SparseScalar::decode_bytes(coefficient_wire(numerator, exponent).as_bytes()).unwrap()
    };
    let one = SparseScalar::one();
    for (numerator, exponent, reduced, reduced_exponent) in [
        (0, 5, 0, 0),
        (2, 0, 2, 0),
        (8, 2, 2, 0),
        (6, 2, 3, 1),
        (-8, 2, -2, 0),
        (-6, 2, -3, 1),
    ] {
        assert_eq!(numerator << reduced_exponent, reduced << exponent);
        let normalized = if numerator == 0 {
            coefficient(1, exponent).checked_add(&coefficient(-1, exponent))
        } else {
            coefficient(numerator, 0).checked_mul(&coefficient(1, exponent))
        }
        .unwrap();
        let expected = if reduced == 0 {
            "rinfty-sparse-v1\n0\n".to_owned()
        } else {
            coefficient_wire(reduced, reduced_exponent)
        };
        let pair = (numerator, exponent);
        assert_eq!(normalized.encode_bytes(), expected.as_bytes(), "{pair:?}");
        assert_eq!(
            SparseScalar::decode_bytes(expected.as_bytes()).unwrap(),
            normalized,
            "{pair:?}"
        );
        assert_eq!(
            normalized.checked_mul(&one).unwrap(),
            normalized,
            "{pair:?}"
        );
        if numerator == 0 || pair != (reduced, reduced_exponent) {
            assert_eq!(
                SparseScalar::decode_bytes(coefficient_wire(numerator, exponent).as_bytes()),
                Err(ScalarError::InvalidWire),
                "{pair:?}"
            );
        }
    }

    for (numerator, exponent, reduced, reduced_exponent) in [
        (0, 4096, 0, 0),
        (2, 4, 1, 3),
        (1, 2, 1, 2),
        (1, 4096, 1, 4096),
    ] {
        assert!(reduced_exponent <= exponent);
        if numerator == 0 {
            assert_eq!(reduced, 0);
        } else {
            assert_eq!(numerator, reduced << (exponent - reduced_exponent));
        }
        let normalized = SparseScalar::checked_phase(numerator, exponent).unwrap();
        let expected = format!("rinfty-sparse-v1\n1\n{reduced} {reduced_exponent} 1 0\n");
        let pair = (numerator, exponent);
        assert_eq!(normalized.encode_bytes(), expected.as_bytes(), "{pair:?}");
        assert_eq!(
            SparseScalar::checked_phase(reduced, reduced_exponent).unwrap(),
            normalized,
            "{pair:?}"
        );
        assert_eq!(
            SparseScalar::decode_bytes(expected.as_bytes()).unwrap(),
            normalized,
            "{pair:?}"
        );
        if pair != (reduced, reduced_exponent) {
            let raw = format!("rinfty-sparse-v1\n1\n{numerator} {exponent} 1 0\n");
            assert_eq!(
                SparseScalar::decode_bytes(raw.as_bytes()),
                Err(ScalarError::InvalidWire),
                "{pair:?}"
            );
        }
    }
    assert_eq!(
        SparseScalar::decode_bytes(b"rinfty-sparse-v1\n1\n1 1 1 0\n"),
        Err(ScalarError::InvalidWire)
    );
}

#[test]
fn legacy_coordinates_match_the_reference_wires_in_both_directions() {
    let half_wide = 1i128 << 126;
    let sample = Exact::new([-6, 20, 7, -2], 3).unwrap();
    let wide = Exact::new([0, half_wide - 1, 0, half_wide + 1], 126).unwrap();
    for (legacy, wire) in [
        (sample, include_str!("fixtures/rinf_scalar/legacy-r3.wire")),
        (
            wide,
            include_str!("fixtures/rinf_scalar/legacy-r3-wide.wire"),
        ),
    ] {
        let sparse = SparseScalar::checked_from_legacy(legacy).unwrap();
        assert_eq!(sparse.encode(), wire);
        let parsed = SparseScalar::decode(wire).unwrap();
        assert_eq!(parsed.checked_to_legacy(), Ok(Some(legacy)));
        assert_eq!(
            SparseScalar::checked_from_legacy(legacy.neg().unwrap()).unwrap(),
            sparse.checked_neg().unwrap()
        );
    }
}

#[test]
fn legacy_phase_corpus_preserves_exact_operations() {
    let convert = |value| SparseScalar::checked_from_legacy(value).unwrap();
    let mut corpus = (0..8).map(Exact::phase).collect::<Vec<_>>();
    corpus.extend([Exact::zero(), Exact::inv_sqrt2()]);
    for &left in &corpus {
        let sparse_left = convert(left);
        assert_eq!(sparse_left.checked_to_legacy(), Ok(Some(left)));
        assert_eq!(
            sparse_left.checked_conj().unwrap(),
            convert(left.conjugate().unwrap())
        );
        for &right in &corpus {
            let sparse_right = convert(right);
            assert_eq!(
                sparse_left.checked_add(&sparse_right).unwrap(),
                convert(left.add(right).unwrap())
            );
            assert_eq!(
                sparse_left.checked_mul(&sparse_right).unwrap(),
                convert(left.mul(right).unwrap())
            );
        }
    }
}

// Advisory mirror only: Rust is not an acceptance authority, and Lean remains
// the sole acceptance authority for the legacy gate constants (#458). This
// pins the Rust legacy table against the canonical sparse constructors.
#[test]
fn legacy_gate_constants_equal_canonical_sparse_constructions() {
    for k in -16..=16 {
        assert_eq!(
            SparseScalar::checked_phase(i128::from(k), 3)
                .unwrap()
                .checked_to_legacy(),
            Ok(Some(Exact::phase(k))),
            "eighth-turn phase {k}"
        );
    }
    let half = |phase_numerator, coefficient_numerator| RawTerm {
        phase_numerator,
        phase_exponent: 3,
        coefficient_numerator,
        coefficient_exponent: 1,
    };
    let hadamard = SparseScalar::checked_from_legacy(Exact::inv_sqrt2()).unwrap();
    assert_eq!(
        hadamard.encode(),
        "rinfty-sparse-v1\n2\n1 3 1 1\n3 3 -1 1\n"
    );
    assert_eq!(
        SparseScalar::checked_normalize(&[half(1, 1), half(3, -1)]),
        Ok(Some(hadamard.clone()))
    );
    assert_eq!(hadamard.checked_to_legacy(), Ok(Some(Exact::inv_sqrt2())));
}

#[test]
fn legacy_bridge_checks_capacity_after_normalization() {
    let reduced = Exact::new([2, 0, 0, 0], 127).unwrap();
    let sparse = SparseScalar::checked_from_legacy(reduced).unwrap();
    assert_eq!(sparse.checked_to_legacy(), Ok(Some(reduced)));
    let shared = SparseScalar::decode("rinfty-sparse-v1\n2\n1 3 1 126\n3 3 1 126\n").unwrap();
    assert_eq!(
        shared.checked_to_legacy(),
        Ok(Some(Exact::new([0, 0, 0, 1], 126).unwrap()))
    );
    assert_eq!(
        SparseScalar::checked_from_legacy(Exact::integer(1i128 << 63)),
        Err(ScalarError::Capacity)
    );
    for wire in [
        "rinfty-sparse-v1\n1\n1 3 1 126\n",
        "rinfty-sparse-v1\n1\n0 0 1 1000000\n",
        "rinfty-sparse-v1\n2\n1 3 4611686018427387904 0\n3 3 1 125\n",
    ] {
        let sparse = SparseScalar::decode(wire).unwrap();
        assert_eq!(sparse.checked_to_legacy(), Err(ScalarError::Capacity));
    }
    assert_eq!(
        SparseScalar::checked_phase(1, 4)
            .unwrap()
            .checked_to_legacy(),
        Ok(None)
    );
}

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
fn canonical_negation_and_subtraction_match_the_reference_bytes() {
    let a = SparseScalar::decode(include_str!("fixtures/rinf_scalar/left.wire")).unwrap();
    let b = SparseScalar::decode(include_str!("fixtures/rinf_scalar/right.wire")).unwrap();
    let negative = a.checked_neg().unwrap();
    assert_eq!(
        negative.encode(),
        include_str!("fixtures/rinf_scalar/negative-left.wire")
    );
    assert_eq!(negative.checked_neg().unwrap(), a);
    let difference = a.checked_sub(&b).unwrap();
    assert_eq!(
        difference.encode(),
        include_str!("fixtures/rinf_scalar/left-minus-right.wire")
    );
    assert_eq!(
        b.checked_sub(&a).unwrap(),
        difference.checked_neg().unwrap()
    );
}

#[test]
fn signed_phase_reduces_before_applying_capacity() {
    let one = SparseScalar::one();
    let zero = SparseScalar::zero();
    assert_eq!(zero.encode(), "rinfty-sparse-v1\n0\n");
    assert_eq!(one.encode(), "rinfty-sparse-v1\n1\n0 0 1 0\n");
    assert_eq!(SparseScalar::checked_phase(0, u32::MAX).unwrap(), one);
    assert_eq!(SparseScalar::checked_phase(i128::MIN, 127).unwrap(), one);
    assert_eq!(SparseScalar::checked_phase(-1, 0).unwrap(), one);
    assert_eq!(
        SparseScalar::checked_phase(-1, 1).unwrap(),
        one.checked_neg().unwrap()
    );
    for (numerator, exponent) in [(-3, 5), (-6, 6), (29, 5), (-35, 5)] {
        assert_eq!(
            SparseScalar::checked_phase(numerator, exponent)
                .unwrap()
                .encode(),
            include_str!("fixtures/rinf_scalar/phase-negative.wire")
        );
    }
    assert_eq!(
        SparseScalar::checked_phase(i128::MIN + 1, 128)
            .unwrap()
            .encode(),
        "rinfty-sparse-v1\n1\n1 128 -1 0\n"
    );
    assert_eq!(
        SparseScalar::checked_phase(2, 1_000_001).unwrap().encode(),
        "rinfty-sparse-v1\n1\n1 1000000 1 0\n"
    );
    for (numerator, exponent) in [(-1, 4096), (1, 1_000_001), (i128::MIN + 1, 129)] {
        assert_eq!(
            SparseScalar::checked_phase(numerator, exponent),
            Err(ScalarError::Capacity)
        );
    }
}

#[test]
fn conjugation_reuses_signed_phase_reduction_and_preserves_order() {
    let input =
        SparseScalar::decode(include_str!("fixtures/rinf_scalar/conjugation-input.wire")).unwrap();
    let conjugate = input.checked_conj().unwrap();
    assert_eq!(
        conjugate.encode(),
        include_str!("fixtures/rinf_scalar/conjugation-output.wire")
    );
    assert_eq!(conjugate.checked_conj().unwrap(), input);
    let zero = SparseScalar::zero();
    assert_eq!(zero.checked_conj().unwrap(), zero);
    let positive = SparseScalar::checked_phase(3, 5).unwrap();
    assert_eq!(
        positive.checked_conj().unwrap(),
        SparseScalar::checked_phase(-3, 5).unwrap()
    );
    for wire in [
        "rinfty-sparse-v1\n1\n1 4096 1 0\n",
        "rinfty-sparse-v1\n1\n1 3 -9223372036854775808 0\n",
    ] {
        assert_eq!(
            SparseScalar::decode(wire).unwrap().checked_conj(),
            Err(ScalarError::Capacity)
        );
    }
}

#[test]
fn multiplication_accumulates_exactly_and_removes_cancelling_terms() {
    let left =
        SparseScalar::decode(include_str!("fixtures/rinf_scalar/product-left.wire")).unwrap();
    let right =
        SparseScalar::decode(include_str!("fixtures/rinf_scalar/product-right.wire")).unwrap();
    let product = include_str!("fixtures/rinf_scalar/product.wire");
    assert_eq!(left.checked_mul(&right).unwrap().encode(), product);
    assert_eq!(right.checked_mul(&left).unwrap().encode(), product);
    let one = SparseScalar::one();
    let zero = SparseScalar::zero();
    assert_eq!(left.checked_mul(&one).unwrap(), left);
    assert_eq!(zero.checked_mul(&left).unwrap(), zero);
    assert_eq!(left.checked_mul(&zero).unwrap(), zero);

    let root = SparseScalar::checked_phase(1, 4096).unwrap();
    assert_eq!(
        root.checked_mul(&root).unwrap(),
        SparseScalar::checked_phase(1, 4095).unwrap()
    );
    let coarse = SparseScalar::checked_phase(1, 3).unwrap();
    assert_eq!(root.checked_mul(&coarse), Err(ScalarError::Capacity));
    let near_half = SparseScalar::checked_phase(u64::MAX as i128, 65).unwrap();
    let fine = SparseScalar::checked_phase(u64::MAX as i128, 128).unwrap();
    assert_eq!(
        near_half.checked_mul(&fine).unwrap().encode(),
        "rinfty-sparse-v1\n1\n9223372036854775807 128 -1 0\n"
    );
    let too_fine = SparseScalar::checked_phase(u64::MAX as i128, 129).unwrap();
    assert_eq!(near_half.checked_mul(&too_fine), Err(ScalarError::Capacity));
}

#[test]
fn multiplication_narrows_after_sign_and_coefficient_normalization() {
    let half = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 9223372036854775807 1\n").unwrap();
    let two = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 2 0\n").unwrap();
    assert_eq!(
        half.checked_mul(&two).unwrap().encode(),
        "rinfty-sparse-v1\n1\n0 0 9223372036854775807 0\n"
    );
    let quarter = SparseScalar::decode("rinfty-sparse-v1\n1\n1 2 4611686018427387904 0\n").unwrap();
    let twice_i = SparseScalar::decode("rinfty-sparse-v1\n1\n1 2 2 0\n").unwrap();
    assert_eq!(
        quarter.checked_mul(&twice_i).unwrap().encode(),
        "rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n"
    );
    let smallest = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 1000000\n").unwrap();
    let one_half = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 1\n").unwrap();
    assert_eq!(smallest.checked_mul(&one_half), Err(ScalarError::Capacity));
    assert_eq!(
        smallest.checked_mul(&two).unwrap().encode(),
        "rinfty-sparse-v1\n1\n0 0 1 999999\n"
    );
}

#[test]
fn subtraction_checks_the_aligned_difference_before_narrowing() {
    let zero = SparseScalar::decode("rinfty-sparse-v1\n0\n").unwrap();
    let min = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n").unwrap();
    let one = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 0\n").unwrap();
    let tiny = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 4096\n").unwrap();
    let last = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 9223372036854775807 1\n").unwrap();
    assert_eq!(zero.checked_neg().unwrap(), zero);
    assert_eq!(min.checked_neg(), Err(ScalarError::Capacity));
    assert_eq!(zero.checked_sub(&min), Err(ScalarError::Capacity));
    assert_eq!(min.checked_sub(&min).unwrap(), zero);
    assert_eq!(min.checked_sub(&zero).unwrap(), min);
    assert_eq!(one.checked_sub(&tiny), Err(ScalarError::Capacity));
    assert_eq!(
        last.checked_sub(&last.checked_neg().unwrap())
            .unwrap()
            .encode(),
        "rinfty-sparse-v1\n1\n0 0 9223372036854775807 0\n"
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

#[test]
fn wire_error_precedence_and_ascii_fields_are_stable() {
    for (term, expected) in [
        ("0 0 9999999999999999999999x 0", ScalarError::InvalidWire),
        ("0 0 99999999999999999999999 0 extra", ScalarError::Capacity),
        ("0 0 1 1000001 extra", ScalarError::InvalidWire),
        ("0 0 1 1000001", ScalarError::Capacity),
        ("0 0 1 0 ", ScalarError::InvalidWire),
        ("0 0  1 0", ScalarError::InvalidWire),
        ("0 0 1\t0", ScalarError::InvalidWire),
        ("0 0 １ 0", ScalarError::InvalidWire),
        ("0 0 1\u{a0}0", ScalarError::InvalidWire),
    ] {
        let wire = format!("rinfty-sparse-v1\n1\n{term}\n");
        assert_eq!(SparseScalar::decode(&wire), Err(expected), "{term:?}");
    }
    let wide_phase = "rinfty-sparse-v1\n1\n18446744073709551615 65 -9223372036854775808 0\n";
    assert_eq!(
        SparseScalar::decode(wide_phase).unwrap().encode(),
        wide_phase
    );
}

#[test]
fn ordered_merge_measures_the_support_after_cancellation() {
    let mut full = String::from("rinfty-sparse-v1\n4096\n");
    let mut expected = String::from("rinfty-sparse-v1\n4096\n0 0 1 0\n");
    for numerator in (1..8192).step_by(2) {
        writeln!(full, "{numerator} 14 1 0").unwrap();
        if numerator != 8191 {
            writeln!(expected, "{numerator} 14 1 0").unwrap();
        }
    }
    let full = SparseScalar::decode(&full).unwrap();
    let only_new_term = SparseScalar::decode("rinfty-sparse-v1\n1\n0 0 1 0\n").unwrap();
    assert_eq!(full.checked_add(&only_new_term), Err(ScalarError::Capacity));
    let update = SparseScalar::decode("rinfty-sparse-v1\n2\n0 0 1 0\n8191 14 -1 0\n").unwrap();
    assert_eq!(full.checked_add(&update).unwrap().encode(), expected);
    assert_eq!(update.checked_add(&full).unwrap().encode(), expected);
    assert_eq!(full.checked_sub(&only_new_term), Err(ScalarError::Capacity));
    assert_eq!(
        full.checked_sub(&update.checked_neg().unwrap())
            .unwrap()
            .encode(),
        expected
    );
    assert_eq!(full.checked_mul(&SparseScalar::one()).unwrap(), full);
    let distinct_factor = SparseScalar::decode("rinfty-sparse-v1\n2\n0 0 1 0\n1 15 1 0\n").unwrap();
    assert_eq!(
        full.checked_mul(&distinct_factor),
        Err(ScalarError::Capacity)
    );
    assert_eq!(full.checked_mul(&full), Err(ScalarError::Capacity));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_coefficient_admission_uses_the_canonical_phase_level() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let eighth = SparseScalar::checked_phase(2, 4).unwrap().encode_bytes();
    let legacy = SparseScalar::checked_from_legacy(Exact::phase(1))
        .unwrap()
        .encode_bytes();
    assert_eq!(eighth, legacy);
    let even_integer = b"rinfty-sparse-v1\n1\n0 0 2 0\n";
    let small_dyadic = b"rinfty-sparse-v1\n1\n0 0 1 1000000\n";
    let zero = b"rinfty-sparse-v1\n0\n";
    for wire in [&eighth[..], even_integer, small_dyadic, zero] {
        for domain in [Domain::R3, Domain::RInfinity] {
            let checked = kernel.check_coefficient(domain, wire).unwrap();
            assert_eq!(checked.edition(), Edition::E2026);
            assert_eq!(checked.paradigm(), domain);
            assert_eq!(checked.scalar(), wire);
            assert_eq!(checked.inclusion_source(), None);
        }
    }

    for exponent in [4, 4096] {
        let wire = SparseScalar::checked_phase(1, exponent)
            .unwrap()
            .encode_bytes();
        assert_eq!(
            kernel
                .check_coefficient(Domain::R3, &wire)
                .unwrap_err()
                .code,
            "coefficient_domain"
        );
        let checked = kernel.check_coefficient(Domain::RInfinity, &wire).unwrap();
        assert_eq!(checked.scalar(), wire);
        assert!(wire.len() < 40);
    }

    let malformed = [
        "rinfty-sparse-v1\n1\n0 1 1 0\n",
        "rinfty-sparse-v1\n1\n0 0 0 1\n",
        "rinfty-sparse-v1\n1\n2 4 1 0\n",
        "rinfty-sparse-v1\n1\n1 1 1 0\n",
    ];
    for wire in malformed {
        for domain in [Domain::R3, Domain::RInfinity] {
            assert_eq!(
                kernel
                    .check_coefficient(domain, wire.as_bytes())
                    .unwrap_err()
                    .code,
                "format"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_coefficient_inclusion_binds_both_exact_operands() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let phase = |numerator, exponent| {
        SparseScalar::checked_phase(numerator, exponent)
            .unwrap()
            .encode_bytes()
    };
    let i = phase(1, 2);
    let one = phase(0, 0);
    let negate_i = phase(-1, 2);
    let sixteenth = phase(1, 4);
    let checked = kernel.check_coefficient_inclusion(&i, &i).unwrap();
    assert_eq!(checked.paradigm(), Domain::RInfinity);
    assert_eq!(checked.scalar(), i);
    assert_eq!(checked.inclusion_source(), Some(i.as_slice()));

    // Each output is valid on its own. Neither is the input's exact value.
    for other in [&one, &negate_i] {
        kernel.check_coefficient(Domain::RInfinity, other).unwrap();
        assert_eq!(
            kernel
                .check_coefficient_inclusion(&i, other)
                .unwrap_err()
                .code,
            "contract"
        );
    }
    assert_eq!(
        kernel
            .check_coefficient_inclusion(&sixteenth, &sixteenth)
            .unwrap_err()
            .code,
        "coefficient_domain"
    );
}

fn one_row(numerator: &str, exponent: u32, coefficient: i64) -> String {
    format!("rinfty-sparse-v1\n1\n{numerator} {exponent} {coefficient} 0\n")
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_rinf_membership_uses_the_wide_profile_directly() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let first_wide = ((1u128 << 64) + 1).to_string();
    let reflected = ((1u128 << 65) - 1).to_string();
    let last_word = u64::MAX.to_string();
    // 2^130 + 1 does not fit a u128.
    let beyond = "1361129467683753853853498429727072845825";
    for wire in [
        one_row(&first_wide, 66, 1),
        one_row(&reflected, 66, -1),
        one_row(beyond, 136, -1),
        one_row(&last_word, 66, 1),
    ] {
        let checked = kernel
            .check_coefficient(Domain::RInfinity, wire.as_bytes())
            .unwrap();
        assert_eq!(checked.paradigm(), Domain::RInfinity);
        assert_eq!(checked.scalar(), wire.as_bytes());
        assert_eq!(checked.inclusion_source(), None);
    }
    // The wide reader rejects even nonzero keys. The section 2 counterexample also pins
    // refusal precedence: the malformed first row wins over the second row's exponent limit.
    for wire in [
        &include_bytes!("fixtures/rinf_scalar/refusals/even-wide-key.wire")[..],
        &include_bytes!("fixtures/rinf_scalar/refusals/section-2-counterexample.wire")[..],
    ] {
        assert_eq!(
            kernel
                .check_coefficient(Domain::RInfinity, wire)
                .unwrap_err()
                .code,
            "format"
        );
    }
    let wide_exponent = one_row(&first_wide, 1_000_001, 1);
    assert_eq!(
        kernel
            .check_coefficient(Domain::RInfinity, wide_exponent.as_bytes())
            .unwrap_err()
            .code,
        "limit"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_r3_and_inclusion_keep_the_word_limit_for_wide_keys() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let wide = one_row(&((1u128 << 64) + 1).to_string(), 66, 1);
    assert_eq!(
        kernel
            .check_coefficient(Domain::R3, wide.as_bytes())
            .unwrap_err()
            .code,
        "limit"
    );
    assert_eq!(
        kernel
            .check_coefficient(Domain::R3, one_row(&u64::MAX.to_string(), 66, 1).as_bytes())
            .unwrap_err()
            .code,
        "coefficient_domain"
    );
    let legacy = include_bytes!("fixtures/rinf_scalar/legacy-r3.wire");
    kernel.check_coefficient(Domain::R3, legacy).unwrap();
    assert_eq!(
        kernel
            .check_coefficient_inclusion(legacy, wide.as_bytes())
            .unwrap_err()
            .code,
        "limit"
    );
}

/// Send `original` to `checker` in an inspection-scope QLV3 envelope inside a QLR1 request, as
/// `tests/pure_leaf.rs` builds one, and return the exit code and the reply.
fn verify_original(
    checker: &std::path::Path,
    original: &[u8],
    work: usize,
) -> (Option<i32>, String) {
    let mut packet = b"QLV3".to_vec();
    for field in [
        qleisli::edition::Edition::E2026.as_u32(),
        0,
        original.len() as u32,
        0,
        0,
        0,
    ] {
        packet.extend_from_slice(&field.to_le_bytes());
    }
    packet.extend_from_slice(original);
    verify_request(checker, b"--coefficient-check", &packet, work)
}

/// Send one QLR1 request with this product version and return the exit code and the reply.
fn verify_request(
    checker: &std::path::Path,
    selector: &[u8],
    packet: &[u8],
    work: usize,
) -> (Option<i32>, String) {
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let product = env!("CARGO_PKG_VERSION").as_bytes();
    let mut request = b"QLR1".to_vec();
    for field in [
        u32::try_from(work).unwrap(),
        product.len() as u32,
        selector.len() as u32,
    ] {
        request.extend_from_slice(&field.to_le_bytes());
    }
    request.extend_from_slice(product);
    request.extend_from_slice(selector);
    request.extend_from_slice(packet);
    let mut child = Command::new(checker)
        .arg("--verify-request")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&request).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.stderr.is_empty(), "{output:?}");
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

/// The tag-3 original: `[3, inverse, u32 LE numerator, u32 LE exponent, proposal]`.
fn phase_original(inverse: u8, numerator: u32, exponent: u32, proposal: &[u8]) -> Vec<u8> {
    let mut original = vec![3, inverse];
    original.extend_from_slice(&numerator.to_le_bytes());
    original.extend_from_slice(&exponent.to_le_bytes());
    original.extend_from_slice(proposal);
    original
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_phase_computation_admits_the_exact_adjoint() {
    use qleisli::contract::DEFAULT_EXACT_WORK;
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let checked = kernel
        .check_coefficient(Domain::RInfinity, b"rinfty-sparse-v1\n0\n")
        .unwrap();
    // The inverse of the 2^-66 turn is the reflected key 2^65 - 1, beyond the word range.
    let reflected = one_row(&((1u128 << 65) - 1).to_string(), 66, -1);
    let forward = SparseScalar::checked_phase(1, 66).unwrap().encode_bytes();
    for original in [
        phase_original(1, 1, 66, reflected.as_bytes()),
        phase_original(0, 1, 66, &forward),
    ] {
        let (status, reply) = verify_original(checked.checker(), &original, DEFAULT_EXACT_WORK);
        let lines: Vec<_> = reply.lines().collect();
        assert_eq!(status, Some(0), "{reply}");
        assert_eq!(lines.get(2), Some(&"coefficient-checked"), "{reply}");
        assert_eq!(
            lines.get(7..9),
            Some(&["R_infty", "phase-computation"][..]),
            "{reply}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_phase_computation_refuses_wrong_or_oversized_requests() {
    use qleisli::contract::DEFAULT_EXACT_WORK;
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let checked = kernel
        .check_coefficient(Domain::RInfinity, b"rinfty-sparse-v1\n0\n")
        .unwrap();
    let key = ((1u128 << 65) - 1).to_string();
    let reflected = one_row(&key, 66, -1);
    let proposal = reflected.as_bytes();
    let positive = one_row(&key, 66, 1).into_bytes();
    let beyond = one_row("1", 1_000_001, 1).into_bytes();
    let adjoint = phase_original(1, 1, 66, proposal);
    let work = DEFAULT_EXACT_WORK;
    let cases = [
        // A changed numerator, direction or result, a malformed direction, and j.log2 >= k.
        (phase_original(1, 3, 66, proposal), work, "format"),
        (phase_original(0, 1, 66, proposal), work, "format"),
        (phase_original(1, 1, 66, &positive), work, "format"),
        (phase_original(2, 1, 66, proposal), work, "format"),
        (phase_original(1, 5, 2, proposal), work, "format"),
        // An exponent beyond maxExponent, a proposal that the wide reader refuses for capacity
        // (a row exponent beyond maxExponent), and less work than the original size.
        (phase_original(1, 1, 1_000_001, proposal), work, "limit"),
        (phase_original(1, 1, 66, &beyond), work, "limit"),
        (adjoint.clone(), adjoint.len() - 1, "limit"),
    ];
    for (original, work, code) in cases {
        let (status, reply) = verify_original(checked.checker(), &original, work);
        let lines: Vec<_> = reply.lines().collect();
        assert_eq!(status, Some(1), "{reply}");
        assert_eq!(lines.get(2..4), Some(&["error", code][..]), "{reply}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_rinf_control_wide_step_reaches_the_later_view_comparison() {
    use qleisli::contract::DEFAULT_EXACT_WORK;
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm as Domain, Kernel};

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let checked = kernel
        .check_coefficient(Domain::RInfinity, b"rinfty-sparse-v1\n0\n")
        .unwrap();
    // An R_infty control request for turn(ctrl q) with adjoint(phase[1,66]), whose supplied
    // view has one changed byte. Word arithmetic refused it with limit before the view was
    // compared; wide arithmetic reaches the comparison (#823, D5).
    let envelope = include_bytes!("fixtures/rinf_scalar/refusals/rinf-control-mismatched-view.bin");
    let (status, reply) = verify_request(
        checked.checker(),
        b"--hierarchy-coefficient-check",
        envelope,
        DEFAULT_EXACT_WORK,
    );
    let lines: Vec<_> = reply.lines().collect();
    assert_eq!(status, Some(1), "{reply}");
    assert_eq!(
        lines.get(2..4),
        Some(&["error", "decoded_view"][..]),
        "{reply}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_phase_requests_share_execution_and_shot_budgets() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::{
        Kernel, NativeChecked,
        execution::{ExecutionLimits, SamplingError, SamplingLimits},
    };
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let limits = ExecutionLimits {
        max_amplitudes: 128,
        max_steps: 10_000,
    };
    // The same actual program is valid in both paradigms. R3 provides
    // the definition, amplitude and sampling work without phase requests.
    for (angles, checks) in [([1, 3, 1, 3], 4), ([1, 1, 1, 1], 1)] {
        let mut gates = String::new();
        for j in angles {
            writeln!(gates, "let q = phase[{j},3](q);").unwrap();
        }
        let propose = |source: String| {
            ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)]))
                .unwrap()
                .instantiate("main::route", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate_with_sparse_phases()
                .unwrap()
                .lower()
                .unwrap()
        };
        let pure = propose(format!(
            "pub unitary fn route(q: Q<Bit>) -> Q<Bit> {{ {gates} q }}"
        ));
        let r3 = kernel
            .check_against_native_in_paradigm(pure.payload(), pure.comparison_request(), Domain::R3)
            .unwrap();
        let wide = kernel.check_r3_inclusion_native(&r3).unwrap();
        let input = [[0.0, 0.0], [1.0, 0.0]];
        let run = |program: &NativeChecked, max_steps| {
            program.execute_pure(
                &input,
                1,
                ExecutionLimits {
                    max_steps,
                    ..limits
                },
            )
        };
        let base = run(&r3, limits.max_steps).unwrap();
        let budget = base.steps + checks;
        let result = run(&wide, budget).unwrap();
        assert_eq!(result.amplitudes, base.amplitudes);
        assert_eq!(result.steps, budget);
        assert_eq!(run(&wide, budget - 1).unwrap_err().code, "limit");

        let instrument = propose(format!(
            "pub observe fn route() -> Bits<1> {{
                let q = h(init0()); {gates}
                prepend_bit[0](measure_z(h(q)), empty_bits())
            }}"
        ));
        let r3 = kernel
            .check_instrument_native_in_paradigm(
                instrument.payload(),
                instrument.comparison_request(),
                Domain::R3,
            )
            .unwrap();
        let wide = kernel.check_r3_inclusion_native(&r3).unwrap();
        let shots = 3;
        let sample = |program: &NativeChecked, max_steps| {
            program.sample_normalized_shots(
                &[[1.0, 0.0]],
                1,
                shots,
                &mut || Ok::<u64, ()>(0),
                SamplingLimits {
                    max_shots: shots,
                    execution: ExecutionLimits {
                        max_steps,
                        ..limits
                    },
                },
            )
        };
        let base = sample(&r3, limits.max_steps).unwrap();
        let budget = base.steps + shots * checks;
        let result = sample(&wide, budget).unwrap();
        assert_eq!(result.steps, budget);
        assert_eq!(result.shots.len(), shots);
        for (actual, expected) in result.shots.iter().zip(base.shots) {
            assert_eq!(actual.outcome, expected.outcome);
            assert_eq!(actual.amplitudes, expected.amplitudes);
        }
        assert!(matches!(
            sample(&wide, budget - 1),
            Err(SamplingError::Execution(error)) if error.code == "limit"
        ));
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_large_phases_require_the_explicit_sparse_scope() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    for exponent in [1075, 4096, 1_000_000] {
        let source =
            format!("pub unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ phase[1,{exponent}](q) }}");
        let proposal =
            ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)]))
                .unwrap()
                .instantiate("main::turn", BTreeMap::new(), BTreeMap::new())
                .unwrap()
                .elaborate_with_sparse_phases()
                .unwrap()
                .lower()
                .unwrap();
        let artifact = proposal.payload();
        let request = proposal.comparison_request();
        assert_eq!(
            kernel.inspect_native(artifact).unwrap_err().code,
            "invalid_ir"
        );
        assert_eq!(
            kernel
                .check_against_native(artifact, request)
                .unwrap_err()
                .code,
            "invalid_ir"
        );
        assert_eq!(
            kernel
                .check_against_native_in_paradigm(artifact, request, Domain::R3)
                .unwrap_err()
                .code,
            "coefficient_domain"
        );
        let checked = kernel
            .check_against_native_in_paradigm(artifact, request, Domain::RInfinity)
            .unwrap();
        assert_eq!(checked.payload(), artifact);
        assert_eq!(checked.request(), Some(request));
        assert_eq!(checked.coefficient_paradigm(), Some(Domain::RInfinity));
        assert!(checked.exact_work() < 1000);
        let limits = ExecutionLimits {
            max_amplitudes: 4,
            max_steps: 32,
        };
        let sample = checked
            .execute_pure(&[[0.0, 0.0], [1.0, 0.0]], 1, limits)
            .unwrap();
        assert_eq!(sample.amplitudes[1][0], 1.0);
        if exponent == 1075 {
            assert!(sample.amplitudes[1][1] > 0.0);
        }
        if exponent == 1_000_000 {
            let beyond = |bytes: &[u8]| {
                let original = std::str::from_utf8(bytes).unwrap();
                assert!(original.contains("\"k\":1000000"));
                original.replace("\"k\":1000000", "\"k\":1000001")
            };
            let artifact = beyond(artifact);
            let request = beyond(request);
            assert_eq!(
                kernel
                    .check_against_native_in_paradigm(
                        artifact.as_bytes(),
                        request.as_bytes(),
                        Domain::RInfinity,
                    )
                    .unwrap_err()
                    .code,
                "limit"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_hierarchy_rejects_identity_against_the_original_quarter_turn() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::Kernel;
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let proposal = |literal| {
        let source = format!("pub unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ phase[{literal}](q) }}");
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)]))
            .unwrap()
            .instantiate("main::turn", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate_with_sparse_phases()
            .unwrap()
            .lower()
            .unwrap()
    };
    let original = proposal("1,2");
    let identity = proposal("0,0");
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    for program in [&original, &identity] {
        kernel
            .check_against_native_in_paradigm(
                program.payload(),
                program.comparison_request(),
                Domain::RInfinity,
            )
            .unwrap();
    }
    assert_eq!(
        kernel
            .check_against_native_in_paradigm(
                identity.payload(),
                original.comparison_request(),
                Domain::RInfinity,
            )
            .unwrap_err()
            .code,
        "contract"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn hierarchy_r3_inclusion_rechecks_the_live_source_context() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let source =
        include_str!("fixtures/authoring_sessions/rinf-control-sectors-v031/attempt-01/main.qli")
            .replace("phase[1,4](q)", "phase[1,2](q)");
    let program = ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)]))
        .unwrap()
        .instantiate("main::route", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate_with_sparse_phases()
        .unwrap()
        .lower_hierarchy_with_controls()
        .unwrap();
    let request = program.comparison_request();
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let r3 = program
        .check_pure_in_paradigm_with_native(&kernel, request, Domain::R3)
        .unwrap();
    let included = kernel.check_r3_inclusion_native(&r3).unwrap();
    assert_eq!(included.payload(), r3.payload());
    assert_eq!(included.request(), r3.request());
    assert_eq!(included.coefficient_paradigm(), Some(Domain::RInfinity));
    assert_eq!(included.coefficient_inclusion_source(), Some(Domain::R3));

    let limits = ExecutionLimits {
        max_amplitudes: 4,
        max_steps: 32,
    };
    let one = [[0.0, 0.0], [1.0, 0.0]];
    let r3_result = r3.execute_pure(&one, 1, limits).unwrap();
    let rinf_result = included.execute_pure(&one, 1, limits).unwrap();
    assert_eq!(r3_result.amplitudes, rinf_result.amplitudes);

    let legacy = program.check_pure_with_native(&kernel, request).unwrap();
    for other in [&legacy, &included] {
        assert_eq!(
            kernel.check_r3_inclusion_native(other).unwrap_err().code,
            "coefficient_domain"
        );
    }
    let missing = Kernel::new("/missing/qleisli-inclusion-checker", Edition::E2026);
    assert_eq!(
        missing.check_r3_inclusion_native(&r3).unwrap_err().code,
        "io"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_hierarchy_compares_independent_exact_dyadic_turns() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::Kernel;
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let actual = include_str!(
        "fixtures/authoring_sessions/dyadic-phase-comparison-v031/attempt-01/actual.qli"
    );
    let required = include_str!(
        "fixtures/authoring_sessions/dyadic-phase-comparison-v031/attempt-01/required.qli"
    );
    let propose = |source: &str| {
        ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([("main".into(), source.to_owned())]),
        )
        .unwrap()
        .instantiate("main::turn", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate_with_sparse_phases()
        .unwrap()
        .lower()
        .unwrap()
    };
    let original = propose(actual);
    let reduced = propose(required);
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let artifact = original.payload();
    let request = reduced.comparison_request();
    for domain in [Domain::R3, Domain::RInfinity] {
        let checked = kernel
            .check_against_native_in_paradigm(artifact, request, domain)
            .unwrap();
        assert_eq!(checked.payload(), artifact);
        assert_eq!(checked.request(), Some(request));
        assert_eq!(checked.coefficient_paradigm(), Some(domain));
    }
    assert_eq!(
        kernel
            .check_against_native(artifact, request)
            .unwrap_err()
            .code,
        "contract"
    );

    let zero = propose(&actual.replace("2,4", "0,1000000"));
    let zero_request = propose(&required.replace("1,3", "0,0"));
    kernel
        .check_against_native_in_paradigm(
            zero.payload(),
            zero_request.comparison_request(),
            Domain::R3,
        )
        .unwrap();

    let controlled = "use std::gate::controlled_phase;
        pub unitary fn turn(s: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
            controlled_phase[2,4096](s,q)
        }";
    let sparse = propose(controlled);
    let equal = propose(&controlled.replace("2,4096", "1,4095"));
    let different = propose(&controlled.replace("2,4096", "1,4096"));
    let artifact = sparse.payload();
    let request = equal.comparison_request();
    kernel
        .check_against_native_in_paradigm(artifact, request, Domain::RInfinity)
        .unwrap();
    for (request, domain, code) in [
        (request, Domain::R3, "coefficient_domain"),
        (
            different.comparison_request(),
            Domain::RInfinity,
            "contract",
        ),
    ] {
        assert_eq!(
            kernel
                .check_against_native_in_paradigm(artifact, request, domain)
                .unwrap_err()
                .code,
            code
        );
    }

    let malformed = std::str::from_utf8(zero_request.comparison_request())
        .unwrap()
        .replace("\"k\":0", "\"k\":1000001");
    assert_eq!(
        kernel
            .check_against_native_in_paradigm(
                zero.payload(),
                malformed.as_bytes(),
                Domain::RInfinity
            )
            .unwrap_err()
            .code,
        "contract"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_instrument_checks_exact_circuit_request_and_typed_inclusion() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    use qleisli::interchange::native::CoefficientParadigm as Domain;
    use std::collections::BTreeMap;

    let source = include_str!(
        "fixtures/authoring_sessions/explicit-instrument-coefficients-v031/attempt-02/main.qli"
    );
    let propose = |angle: &str| {
        let source = source.replace("1,4", angle);
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)]))
            .unwrap()
            .instantiate("main::route", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate_with_sparse_phases()
            .unwrap()
            .lower()
            .unwrap()
    };
    let actual = propose("2,4");
    let required = propose("1,3");
    let different = propose("1,4");
    let artifact = actual.payload();
    let request = required.comparison_request();
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);

    let r3 = kernel
        .check_instrument_native_in_paradigm(artifact, request, Domain::R3)
        .unwrap();
    assert!(r3.is_instrument());
    assert_eq!(r3.coefficient_paradigm(), Some(Domain::R3));
    let included = kernel.check_r3_inclusion_native(&r3).unwrap();
    assert!(included.is_instrument());
    assert_eq!(included.payload(), artifact);
    assert_eq!(included.request(), Some(request));
    assert_eq!(included.coefficient_paradigm(), Some(Domain::RInfinity));
    assert_eq!(included.coefficient_inclusion_source(), Some(Domain::R3));

    let limits = ExecutionLimits {
        max_amplitudes: 64,
        max_steps: 128,
    };
    let input = [[1.0, 0.0]];
    let original = r3.execute_instrument(&input, 1, limits).unwrap();
    let embedded = included.execute_instrument(&input, 1, limits).unwrap();
    assert_eq!(embedded.measured_bits, 1);
    assert_eq!(embedded.residual_quantum_bits, 0);
    assert_eq!(embedded.branches, original.branches);
    let theta = std::f64::consts::TAU / 8.0;
    let wanted = [
        [(1.0 + theta.cos()) / 2.0, theta.sin() / 2.0],
        [(1.0 - theta.cos()) / 2.0, -theta.sin() / 2.0],
    ];
    assert_eq!(embedded.branches.len(), wanted.len());
    for (branch, expected) in embedded.branches.iter().zip(wanted) {
        assert_eq!(branch.len(), 1);
        for (actual, expected) in branch[0].iter().zip(expected) {
            assert!((actual - expected).abs() < 1e-12, "{branch:?}");
        }
    }

    assert_eq!(
        kernel
            .check_instrument_native_in_paradigm(
                artifact,
                different.comparison_request(),
                Domain::RInfinity,
            )
            .unwrap_err()
            .code,
        "contract"
    );
    let request = std::str::from_utf8(request).unwrap();
    let (before, readout) = request.split_once("\"readout\":").unwrap();
    let (readout_prefix, owners) = readout.split_once("\"owners\":[").unwrap();
    let (owner, after) = owners.split_once(']').unwrap();
    assert!(!owner.is_empty());
    let missing_owner = format!("{before}\"readout\":{readout_prefix}\"owners\":[]{after}");
    assert_eq!(
        kernel
            .check_instrument_native_in_paradigm(
                artifact,
                missing_owner.as_bytes(),
                Domain::RInfinity,
            )
            .unwrap_err()
            .code,
        "contract"
    );
}
