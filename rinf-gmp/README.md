# GMP crates for wide R∞ phase numerators

[Qleisli #823](https://github.com/MGYamada/Qleisli/issues/823) moves wide
phase keys out of the research pilot. This workspace holds its two
unpublished crates:

- [`qleisli-gmp`](backend/Cargo.toml): owned GMP 6.3.0 integers behind a
  private C shim, [`mpz.c`](backend/mpz.c). Its [`ffi` module](backend/src/ffi.rs)
  is the only Rust code in these crates that may use `unsafe`.
- [`qleisli-rinf-gmp`](arithmetic/Cargo.toml): the wide codec. Phase keys
  are `u64` when they fit and GMP integers otherwise, in the existing
  `rinfty-sparse-v1` wire format. It forbids `unsafe`.

The ordinary compiler depends on `qleisli-rinf-gmp` by path. For an adjoint
phase key beyond `u64`, it builds an exact proposal using GMP and checks it
with the native checker that accepted the program. The `qleisli-tooling`
support crate that qlirgo links uses only the registry dependencies. The research pilot in
[`research/rinf-scalar-gmp`](../research/rinf-scalar-gmp/README.md)
path-depends on these crates.

## FFI contract

- Each Rust `Integer` owns one shim object through an opaque pointer type. Read-only
  calls borrow it, mutating calls need an exclusive borrow, and drop frees it
  exactly once. `Integer` is neither `Send` nor `Sync`.
- GMP parses only `CanonicalDigits`: `0`, or digits without a leading zero after
  an optional `-`. The shim checks the same rule again, because `mpz_set_str`
  alone also accepts whitespace, `+` and leading zeros.
- The linked GMP version is checked once per process.
- Word export checks sign and width before it writes its `u64`. The decimal
  buffer is sized from GMP's bound for the same object, including the sign and
  the NUL byte, and the shim checks the caller's capacity before writing.
- GMP aborts the process when an allocation fails. Every allocating entry point
  states the wire, exponent or work bound its callers check first. The
  arithmetic crate reports those bounds as typed capacity errors.
- The `allocation-counts` feature adds thread-local object counters for tests
  and the research benchmark. Release builds leave it out.

The crate denies `unsafe_op_in_unsafe_fn`, `clippy::undocumented_unsafe_blocks`
and `clippy::missing_safety_doc`. Under D7 the shim and the FFI module are
untrusted and outside the proof obligations. The checker's per-invocation
recheck is the evidence for results. Memory safety is a review and test duty.

## Building

Build against the pinned GMP from
[`build_pinned_gmp.py`](../scripts/build_pinned_gmp.py): set
`QLEISLI_GMP_PREFIX` to its install prefix and `QLEISLI_GMP_RECEIPT` to its
`gmp-build.json`. Before compiling the shim, the build script uses `python3`
(3.11 or later, standard library only) to parse the version 1 receipt. It
checks the exact byte length and SHA-256 of `libgmp.a` against `library.size`
and `library.sha256`. Keep the receipt from the trusted build. This local
comparison cannot authenticate a replacement of both files. The paired
build also checks the header, target and final link. On macOS set
`MACOSX_DEPLOYMENT_TARGET`.
GMP stays out of the crate's rlib (`static:-bundle`), so the final link reads
the pinned archive and its link map can name it.

```bash
cargo test --locked --manifest-path rinf-gmp/Cargo.toml --workspace \
  --features qleisli-rinf-gmp/allocation-counts
```

## Checks

- [`check_gmp_boundary.py`](../scripts/check_gmp_boundary.py) checks the lint
  levels, the single `allow(unsafe_code)`, that `unsafe`, `extern` and `#[link]`
  appear only in `ffi.rs`, and that the Rust externs equal the shim's exports
  and the reviewed list in [`REVIEW.json`](backend/REVIEW.json). The record
  binds the reviewed files by SHA-256 and names the shim functions the
  execution path reaches. Ordinary CI requires a recorded maintainer D7
  approval (`approved`, with the reviewer's name) in the `distribution`
  job's `ci-preflight` checks. When any reviewed file changes,
  `--write-digests` updates the hashes, clears the reviewer and reopens the
  review as `pending`. The command then exits with a failure, as does CI
  until the new review is recorded. The check cannot authenticate the
  reviewer's identity or establish memory safety.
- [`check_rinf_limits.py`](../scripts/check_rinf_limits.py) checks that the
  wire, exponent, term, product and work limits agree across the word codec,
  this crate and the Lean kernel.
- [`check_wide_dependencies.py`](../scripts/check_wide_dependencies.py) runs in
  `check-qleisli` on locked Cargo metadata for the ordinary compiler and its
  staged support crate. Both must resolve the same registry graph. Only the
  compiler may add the two local GMP crates, both with no features enabled.
- [`check_wide_phase_cross.py`](../scripts/check_wide_phase_cross.py) compares
  the codec, through its [wire tool example](arithmetic/examples/wire_tool.rs), with exact
  rational arithmetic and a built checker.
- The `distribution` job checks the boundary and limits. `check-qleisli`
  cross-checks the codec. The `rust` and `rust-msrv` jobs run the crate tests
  on Rust 1.99.1 and 1.85.0, with Valgrind in `rust`. The paired package
  rehearsal checks the staged payload against the published v0.3.1 checker.
