"""Independent exact dyadic inputs for finite matrix tests and corpus tools.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from fractions import Fraction

PHASE_KEYS = (("0", 0), ("1", 3), ("1", 2), ("3", 3))


def sparse_matrix(rows, cols, phase_entries):
    """Encode ordered coordinates in 1, ζ8, i and ζ8³."""
    if len(phase_entries) != rows * cols:
        raise ValueError("wrong number of matrix entries")
    entries = []
    for entry in phase_entries:
        terms = []
        for (phase, level), coefficient in zip(PHASE_KEYS, entry, strict=True):
            coefficient = Fraction(coefficient)
            if coefficient.denominator.bit_count() != 1:
                raise ValueError("expected a dyadic coefficient")
            if coefficient:
                terms.append([phase, level, str(coefficient.numerator),
                              coefficient.denominator.bit_length() - 1])
        entries.append(terms)
    return dict(format="qleisli.finite-matrix", version=2, domain="rinfty-dyadic",
                rows=rows, cols=cols, entries=entries)


def from_finite_coordinates(rows, cols, entries):
    """Change independently computed 1, sqrt(2), i and i*sqrt(2) coordinates."""
    return sparse_matrix(rows, cols, [(a, b + d, c, d - b) for a, b, c, d in entries])


def sparse_entries(matrix):
    """Recover the ordered sparse coefficients used by test-side oracles."""
    if (matrix["format"], matrix["version"], matrix["domain"]) != (
            "qleisli.finite-matrix", 2, "rinfty-dyadic"):
        raise ValueError("expected the sparse matrix profile")
    entries = []
    for row in matrix["entries"]:
        terms = {(key, level): Fraction(int(n), 2 ** exponent) for key, level, n, exponent in row}
        entries.append(tuple(terms.get(key, Fraction(0)) for key in PHASE_KEYS))
    return entries


def negated_matrix(matrix):
    """Preserve the sparse keys and shape while negating all coefficients."""
    return dict(matrix, entries=[[[key, level, str(-int(n)), exponent]
                                  for key, level, n, exponent in entry]
                                 for entry in matrix["entries"]])


def finite_coordinates(matrix):
    """Recover 1, sqrt(2), i and i*sqrt(2) coordinates for exact oracles."""
    return [(a, (u - v) / 2, c, (u + v) / 2) for a, u, c, v in sparse_entries(matrix)]
