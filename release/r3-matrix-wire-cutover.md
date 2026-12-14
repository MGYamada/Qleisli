# Retiring the version-1 finite matrix wire

[Issue #458](https://github.com/MGYamada/Qleisli/issues/458) records the
decision to retire `zeta8-dyadic-v1` and keep `qleisli-tooling` GMP-free.
The Rust and Lean request paths use the
[sparse finite matrix reader](../docs/src/reference/execution-view.md#the-sparse-finite-matrix-reader).
The maintainer approved the cutover for v0.3.3 on 2026-12-14 as an explicit
exception to the earlier v0.4.0 target. The version-1 reader and writer retire
together. When upgrading, reissue matrix-bearing requests in version 2 and use
the checker and tooling built from the same cutover. Published packages and
their original receipt inputs remain available at their original versions.
The [v0.3.2 caller inventory](v0.3.2-tooling-inventory.md) traces the
production codec through the Rust and Lean entry points and identifies
the shared code included in the normalized support crate.

## Candidate format

A finite matrix has a `qleisli.finite-matrix` envelope with version `2` and
domain `rinfty-dyadic`. Like version 1, it has `rows`, `cols` and `entries`.
The dimensions and entry order follow the existing finite matrix profile.
Each entry is an array of terms. Each term is a four-element array containing
the phase numerator as decimal text, its exponent as a JSON natural, the
signed coefficient numerator as decimal text and its denominator exponent as
a JSON natural. It denotes the coefficient times the corresponding root of
unity. Zero is an empty entry. Terms occur in strictly increasing phase
order. An entry may not repeat a phase, spell a zero term or include an
unreduced coefficient.

The current finite profile reads the four phase keys `(0, 0)`, `(1, 3)`,
`(1, 2)`, and `(3, 3)`. Here a phase key `(p, k)` denotes
`exp(2πi p / 2^k)`. These keys give the existing canonical R₃ basis.
The coefficient uses a nonzero canonical decimal numerator with fewer than
`2^255` in magnitude and at most 78 bytes of text including its sign.
The denominator exponent is at most 126. Large sparse numerators are needed
even for values within the old finite profile. Aligning a signed i128
integer with a coefficient over `2^126` can already require over 250 bits.
The existing `rinfty-sparse-v1` scalar wire cannot represent all those
coefficients under its signed 64-bit coefficient bound.

This finite matrix profile retains the 1 through 256 dimension bound.
It charges four work units per entry before reading its terms. The JSON
scanner allows 1,524,288 values, accounting for eight additional values per
entry of one maximum-size matrix. The 16 MiB document cap remains in effect. On decoding, the
four sparse coordinates give the original exact value by the checked inverse
basis change. The resulting executable coordinates must satisfy the existing
finite matrix admission bounds. The parsed matrix supplies mathematical
input to the checker. The caller still needs a fresh decision on its actual
artifact and independent request.

## Implementation stages

1. The [Lean conformance reader](../tests/fixtures/rinf_scalar/FiniteSparseMatrixConformance.lean)
   checks the JSON envelope, phase keys, canonical numerators, order and
   shape under the existing work allowance. It reuses the checked inverse
   in the sparse scalar library. The tests cover old i128 extremes,
   alignment across 126 denominator bits, phase boundaries, malformed
   descriptions, exhausted work and refusal of a valid version-1 matrix.
   The fixture exercises the production reader in CI.
2. The [Rust codec](../src/interchange/finite_matrix/sparse.rs)
   reads and writes the existing exact matrix type using bounded decimal
   arithmetic and the same phase order. A single
   [fixture](../tests/fixtures/rinf_scalar/sparse-matrix-boundary.json) checks
   51 entries across Rust and Lean, including mixed scales. The expected
   sparse coefficients were computed with rational arithmetic using
   `b + d` and `d - b`. Both readers check the work consumed, and the Rust
   writer must match the fixture byte for byte.
3. The native validation accepts the sparse requests and refuses the paired
   version-1 inputs. The version 2 snapshots were computed independently from
   the frozen VM-22 dyadics using rational arithmetic. The original fixtures
   remain associated with the release that produced them.
4. Inspect the normalized support crate and the pinned qlirgo dependency
   graph. Exercise packaged qlirgo and the external checker with GMP absent
   from the tooling build, including wide coefficient transport, malformed
   requests and checker identity. Then qualify each supported distribution
   route and update the release requirements for the chosen version.

The toolbox may keep and transfer a large canonical coefficient without
performing GMP arithmetic. Where arbitrary-precision normalization or
calculation is needed, use the matching external executable. The Lean
checker retains the acceptance decision. Fixed-width R₃ selection, exact
inclusion and the independent Clifford+T gate accounting keep their existing
scope.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
