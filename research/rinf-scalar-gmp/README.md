# Hybrid GMP phase numerator pilot

[Qleisli #823](https://github.com/MGYamada/Qleisli/issues/823) requires an
executed pilot and independent review of the narrow FFI boundary before
production adoption. This independent Cargo package exercises signed phase
construction, conjugation, sparse addition, subtraction and multiplication with the existing
`rinfty-sparse-v1` format. The Rust key uses a
`u64` for small values and an owned GMP integer for larger ones. Signed
reduction returns a `u64` key whenever its result fits, including after a
second conjugation. The pilot uses the in-tree bindings for GMP and the
compiler library for independent coefficient inspection and the benchmark
comparison. The shared arithmetic crate depends only on the private GMP
backend.

## FFI contract

The unpublished [`qleisli-gmp` crate](backend/Cargo.toml) owns the C shim
and the only [Rust module](backend/src/ffi.rs) with an unsafe-code allowance.
The pilot calls its safe API under `unsafe_code = "forbid"`. The C shim owns
`mpz_t` and uses the installed GMP header for its ABI. Each Rust
`Integer` owns one pointer, read-only calls borrow it, and mutable calls
require an exclusive borrow. Drop clears and frees the original GMP object.
Word export checks sign and width before writing its `u64` output. The
decimal buffer is sized from GMP's same-object bound, including the sign
and NUL byte. The shim checks the caller's capacity before writing.
Allocation failure follows the native allocator's abort behavior;
the pilot applies wire and exponent limits before the corresponding large
operations and reports a typed capacity error for those limits.

The backend's default feature set contains the integer operations. The pilot
selects `allocation-counts` for its thread-local measurements.

The sparse path imports a small word using all 64 bits in native byte order.
The shim shifts in a temporary integer when it must compare across
denominators, and returns a fresh owned integer for a shifted sum.
[GMP import and export](https://gmplib.org/manual/Integer-Import-and-Export.html)
[GMP arithmetic](https://gmplib.org/manual/Integer-Arithmetic.html)
[GMP comparison](https://gmplib.org/manual/Integer-Comparisons.html)

Signed normalization cancels at most the input's binary trailing zeros.
For an already reduced numerator with denominator `2^e` and `e > 0`,
`mpz_fdiv_r_2exp` at `e - 1` computes the Euclidean half-turn remainder.
`mpz_tstbit` at `e - 1` gives the quotient parity using GMP's two's-complement
semantics for negative operands. The pure Lean reference uses a whole-turn
remainder. Its `turnSplit_eq_halfTurn` theorem proves agreement of that split
with the Euclidean remainder and parity for every signed integer and
positive half-turn divisor. The differential check compares native Rust and
Lean executions to exact integer expectations and to each other's bytes.
[GMP division](https://gmplib.org/manual/Integer-Division.html)
[GMP bit operations](https://gmplib.org/manual/Integer-Logic-and-Bit-Fiddling.html)

Sparse subtraction combines equal-phase coefficients in `i128` before narrowing.
Two minimum signed coefficients can cancel. An unmatched right coefficient
whose negation exceeds `i64` produces a typed capacity refusal.

Sparse products align the numerators to the larger denominator, add them and
apply the half-turn sign before narrowing the coefficient. The pure Lean
`alignedSum` theorem verifies that alignment and addition preserve the
dyadic sum. The cross-check compares mixed pairs and equal-phase
cancellation against Lean and independent Python rational arithmetic.
The codec retains the term order, coefficient range and canonical decimal
spelling.

The product checks the bound of one million pairs first, and the sparse
operations retain at most 4,096 terms. The pilot charges 33,554,432 bits of
wide arithmetic work per multiplication or conjugation. It charges the sum's
aligned width including a possible carry, the width of a copied wide operand
when the other phase is zero, or the half-turn width before reflecting a
potentially wide phase. The wire and normalized exponent limits apply
separately. This provisional work limit covers these charged operations.

Production adoption requires review of the isolated unsafe-code policy,
mechanically checked refinement of the executed foreign path, full
mixed-version and legacy acceptance checks, and final package verification on
the declared hosts. The stock Lean used by this reference has its own runtime
provenance. The results cover the research pilot.

The candidate compiler integration stages the bound CLI build from a Git
commit and gives that staged Cargo manifest the `wide-rinf-gmp` feature.
The support crate uses the ordinary registry dependency graph. In the
candidate CLI, the hierarchy interpreter uses the shared exact Rust phase
operations before converting the reduced angle to numerical amplitudes.
The native Lean checker independently checks the execution view and original
control sectors. Before an adjoint with a wide phase key is evaluated,
the bound checker also recomputes its exact signed turn and checks the
canonical Rust proposal. After that check, the interpreter normalizes the
original word-sized numerator and uses the signed short angle for numerical
simulation.

```sh
python3 scripts/stage_wide_cli.py --commit "$candidate_commit" "$compiler_source"
QLEISLI_GMP_PILOT_PREFIX="$verified_gmp_prefix" \
QLEISLI_PACKAGED_KERNEL_SHA256="$kernel_sha256" \
QLEISLI_PACKAGED_KERNEL_BYTES="$kernel_bytes" \
  cargo build --manifest-path "$compiler_source/Cargo.toml" --offline --locked \
    --release --bin qleisli --features wide-rinf-gmp
```

Use an independently built paired checker that supports wide coefficients.
The staging receipt identifies the source tree and the exact generated Cargo
files. The feature needs the same reviewed FFI and final-package qualification
as the native wide phase path.

## Replay

Build GMP 6.3.0 from the [GNU source archive](https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz)
in a temporary directory, checking its SHA-256 before extraction. The static
archive below is for local pilot runs. The release's linkage and redistribution
policy require their own review. [GMP license](https://gmplib.org/manual/Copying.html)

```bash
pilot_dir=$(mktemp -d)
curl --fail --location --output "$pilot_dir/gmp-6.3.0.tar.xz" \
  https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz
(cd "$pilot_dir" &&
  printf '%s  gmp-6.3.0.tar.xz\n' a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898 | shasum -a 256 -c - &&
  tar -xf gmp-6.3.0.tar.xz && mkdir native && cd native &&
  ../gmp-6.3.0/configure --disable-shared --enable-static --without-readline --prefix="$pilot_dir/install" &&
  make && make check && make install)
```

From the repository root, use the installed GMP archive for Rust and the
repository's Lean toolchain to compile and execute the independent reference.

```bash
export QLEISLI_GMP_PILOT_PREFIX="$pilot_dir/install"
export PATH="$(dirname "$(rustup which --toolchain 1.99.1 rustc)"):$PATH"
export CARGO_PROFILE_RELEASE_STRIP=none
cargo test --offline --locked --workspace --all-targets --manifest-path research/rinf-scalar-gmp/Cargo.toml
cargo test --offline --locked -p qleisli-gmp --no-default-features --manifest-path research/rinf-scalar-gmp/Cargo.toml
cargo build --release --offline --locked --bins --example benchmark \
  --manifest-path research/rinf-scalar-gmp/Cargo.toml
(cd lean-kernel &&
  lake env lean -DwarningAsError=true --root=../research/rinf-scalar-gmp \
    -c "$pilot_dir/Reference.c" ../research/rinf-scalar-gmp/Reference.lean &&
  lake env leanc -O2 -o "$pilot_dir/phase-reference" "$pilot_dir/Reference.c")
python3 research/rinf-scalar-gmp/check.py \
  --rust research/rinf-scalar-gmp/target/release/phase_pilot --lean "$pilot_dir/phase-reference" \
  --benchmark research/rinf-scalar-gmp/target/release/examples/benchmark --repetitions 3000
```

The cross-check includes the 65-bit conjugate `36893488147419103231 / 2^66`
with coefficient `-1`, canonical keys on both sides of `2^64`, a signed
input and remainder both wider than 128 bits, a 2,047-bit inverse phase,
all 14 historical scalar wires, 24 mixed and small sparse operand pairs,
malformed encodings, and independent capacity refusals. Rust unit tests
check promotion, demotion and refusal before allocating wide integers.

## Local benchmarks

The table records median nanoseconds per operation across three runs of
3,000 repetitions on Apple Silicon with macOS 27.2.1. The baseline is
Qleisli's original Rust word path, and the hybrid was compiled with
Rust 1.99.1 against the verified GMP 6.3.0 archive. The independent reference
was compiled with Lean 4.35.0 and `leanc -O2`. Arithmetic workloads include
encoding the result. Codec workloads decode and reproduce the same bytes.
The small multiplication uses 24 terms in each operand. The mixed inputs
include keys on both sides of the word cutoff and a 2,047-bit key.

| Workload | Rust word, ns | Rust hybrid, ns | Lean reference, ns | Hybrid GMP owners per operation | Hybrid comparison temporaries per operation |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small add | 977 | 1,997 | | 0 | 0 |
| Small multiply | 10,223 | 20,315 | | 0 | 0 |
| Small codec | 894 | 1,691 | | 0 | 0 |
| Mixed add | | 1,749 | 225,392 | 2 | 1 |
| Mixed multiply | | 12,808 | 1,814,225 | 38 | 17 |
| Mixed codec | | 2,845 | 603,158 | 2 | 1 |
| 65-bit conjugate | | 260 | 3,121 | 1 | 0 |
| 2,047-bit conjugate | | 1,412 | 228,304 | 1 | 0 |

The small hybrid cases use no GMP objects. They take about twice the
baseline time for these inputs. The counters cover explicit owned GMP
integers and comparison temporaries. GMP's internal limb allocations need
separate measurement. The Lean timings are for the independent reference.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
