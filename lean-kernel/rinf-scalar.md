# Sparse exact scalar addition

The [Julia scalar reference](../julia/src/RInfScalar.jl) at commit
`c94fbe9436a3c21a317c5df2dd03e48043c6f754` defines the `rinfty-sparse-v1` bytes.
The three files are deterministic fixtures with no random input. The existing
Julia suite retains seed `339`. CI pins Julia 1.13.1, Lean 4.30.0 and the pinned
primary Rust toolchain, with an independent Rust MSRV lane.

Both compiled implementations decode [left.wire](../tests/fixtures/rinf_scalar/left.wire)
and [right.wire](../tests/fixtures/rinf_scalar/right.wire), check the
original bytes after encoding, then add the scalars and produce `sum.wire` in
either operand order. The inputs cover an integer coefficient, a cancelling
pair, unequal phases with the same leading binary position, and a single phase
with denominator exponent 4096. Julia independently checks the expected bytes.
The Rust and Lean tests also exercise their typed capacity error and malformed
wire refusal.

The executable profile admits at most 4,096 terms and 256 KiB of wire data.
It admits phase numerators in `u64`, coefficient numerators in `i64` and
exponents through 1,000,000. Alignment in addition is bounded by 63 bits for
nonzero inputs at the same phase. An unequal exponent gives the term at the
larger exponent an odd numerator. A gap of at least 64 bits then forces an odd
sum outside `i64` even after the maximum possible cancellation. At equal
exponents the normalization happens before the final numerator capacity check.
Phase ordering only aligns quantities with the same leading binary position,
so the shift depends on numerator width.

The Lean kernel replays the value preservation theorem on the executable
coefficient normalizer. Verifying the actual Rust source against its Lean model
remains a prerequisite for the #339 pilot gate. A candidate is Charon/Aeneas with
its Lean backend in a separate proof environment. The next verification work
must pin the translator and toolchain, determine coverage of fixed-width
arithmetic and codec dependencies, and record the owner, source commit, build
features and verified operations in #339. Full scalar operations, the R₃ bridge
and total representation equivalence also remain open.

The scalar component produces values and typed errors. Existing production
acceptance continues to go through the current native checker. This fixture
asserts exact coefficient arithmetic and transport and creates no acceptance
claim under QS, PR, RS or EXACT.

[Issue #339](https://github.com/MGYamada/Qleisli/issues/339) ·
[Aeneas source-to-Lean walkthrough](https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md)
