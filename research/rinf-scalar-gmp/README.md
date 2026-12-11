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

The production crates now live in [`rinf-gmp`](../../rinf-gmp/README.md),
which states their current FFI contract, and this pilot path-depends on them.
The unpublished [`qleisli-gmp` crate](../../rinf-gmp/backend/Cargo.toml) owns the C shim
and the only [Rust module](../../rinf-gmp/backend/src/ffi.rs) with an unsafe-code allowance.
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

The ordinary compiler and the paired CLI use the same wide phase code.
The paired build stages the exact Git commit and binds the bundled checker
using the `packaged-kernel` feature. The support crate uses only the registry
dependency graph. In either compiler build, the hierarchy interpreter
performs exact phase verification before converting the angle to amplitudes.
The native Lean checker independently checks the execution view and original
control sectors. Before an adjoint with a wide phase key is evaluated,
the checker that accepted the program also recomputes its exact signed turn
and checks the canonical Rust proposal. After that check, both word and wide
phases use the same numerical conversion of the original coordinate.

```sh
QLEISLI_GMP_PREFIX="$verified_gmp_prefix" QLEISLI_GMP_RECEIPT="$verified_gmp_receipt" \
QLEISLI_PACKAGED_KERNEL_SHA256="$kernel_sha256" \
QLEISLI_PACKAGED_KERNEL_BYTES="$kernel_bytes" \
  cargo build --offline --locked --release --bin qleisli --features packaged-kernel
```

[`build_paired_native.py`](../../scripts/build_paired_native.py) runs the same
build from the exact commit's files, after building the checker against the
same GMP prefix.

Use an independently built paired checker that supports wide coefficients.
The staging receipt identifies the source tree and the exact generated Cargo
files. The feature needs the same reviewed FFI and final-package qualification
as the native wide phase path.

## Replay

Build the pinned GMP 6.3.0 with [`build_pinned_gmp.py`](../../scripts/build_pinned_gmp.py)
in a temporary directory. It checks the [GNU source archive](https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz)
against its pinned SHA-256 and writes the receipt that the crates' build script
requires. The release's linkage and redistribution policy require their own
review. [GMP license](https://gmplib.org/manual/Copying.html)

```bash
pilot_dir=$(mktemp -d)
curl --fail --location --output "$pilot_dir/gmp-6.3.0.tar.xz" \
  https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz
python3 scripts/build_pinned_gmp.py verify-source --tarball "$pilot_dir/gmp-6.3.0.tar.xz"
python3 scripts/build_pinned_gmp.py build --target "$(rustc -vV | sed -n 's/^host: //p')" \
  --tarball "$pilot_dir/gmp-6.3.0.tar.xz" --work "$pilot_dir"
```

From the repository root, use the installed GMP archive for Rust and the
repository's Lean toolchain to compile and execute the independent reference.

```bash
export QLEISLI_GMP_PREFIX="$pilot_dir/gmp-install" QLEISLI_GMP_RECEIPT="$pilot_dir/evidence/gmp-build.json"
export MACOSX_DEPLOYMENT_TARGET=15.0  # macOS only
export PATH="$(dirname "$(rustup which --toolchain 1.99.1 rustc)"):$PATH"
export CARGO_PROFILE_RELEASE_STRIP=none
cargo test --offline --locked --workspace --all-targets --manifest-path research/rinf-scalar-gmp/Cargo.toml
cargo test --offline --locked --workspace --manifest-path rinf-gmp/Cargo.toml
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

## Benchmarks

The paired-package rehearsal records these benchmarks on every host's
pinned GMP build, three runs of 3,000 repetitions each, in the
`ac5-benchmark-*.txt` files of its evidence. The
[unsigned rehearsal action](../../.github/actions/unsigned-package-rehearsal/action.yml)
links both AC5 implementations against the same pinned GMP as the rehearsed pair.

The timing table below predates the pinned GMP configuration of
[`build_pinned_gmp.py`](../../scripts/build_pinned_gmp.py), and the hosted
records replace it for #823. It records the median nanoseconds per
operation across three runs of 3,000 repetitions on Apple Silicon with
macOS 27.2.1. The word baseline uses Qleisli's original Rust word path. Both Rust variants use
Rust 1.99.1. The hybrid uses the verified GMP 6.3.0 archive. The independent
reference uses Lean 4.35.0 and `leanc -O2`. The small multiplication uses
24 terms in each operand. The mixed inputs include keys on both sides of
the word cutoff and a 2,047-bit key.

Arithmetic workloads include encoding the result. Codec workloads decode
and reproduce the original bytes. Each Rust workload reports the SHA-256
of its canonical output, and `check.py` checks it against an independent
rational calculation. It checks the Lean results for the mixed and wide
workloads against the same canonical bytes.

| Workload | Rust word, ns | Rust hybrid, ns | Lean reference, ns | Hybrid GMP owners per operation | Hybrid comparison temporaries per operation |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small add | 999 | 2,028 |  | 0 | 0 |
| Small multiply | 9,820 | 21,883 |  | 0 | 0 |
| Small codec | 860 | 1,622 |  | 0 | 0 |
| Mixed add |  | 1,797 | 225,057 | 2 | 1 |
| Mixed multiply |  | 13,007 | 1,802,245 | 38 | 17 |
| Mixed codec |  | 2,875 | 609,549 | 2 | 1 |
| 65-bit conjugate |  | 269 | 3,015 | 1 | 0 |
| 2,047-bit conjugate |  | 1,472 | 223,741 | 1 | 0 |

The table below counts GMP heap requests in a separate instrumented Rust
benchmark run. Requested bytes sum new allocation sizes and full replacement
sizes for reallocations. The small workloads made zero GMP heap requests.
The runner checks the same canonical outputs and GMP object counts in both
Rust builds. It also checks that each workload frees its temporary heap
blocks and restores the initial live byte count. These counters cover the
[GMP allocation callbacks](https://gmplib.org/manual/Custom-Allocation).

| Workload | Allocations per operation | Reallocations per operation | Requested bytes per operation |
| --- | ---: | ---: | ---: |
| Small add | 0 | 0 | 0 |
| Small multiply | 0 | 0 | 0 |
| Small codec | 0 | 0 | 0 |
| Mixed add | 5 | 0 | 2,600 |
| Mixed multiply | 71 | 6 | 23,800 |
| Mixed codec | 5 | 0 | 2,640 |
| 65-bit conjugate | 1 | 0 | 24 |
| 2,047-bit conjugate | 3 | 1 | 2,352 |

### Reproduce the heap measurements

Build the ordinary benchmark and Lean reference with the commands above.
From the same commit, make a separate source copy for the optional
[heap measurement patch](heap-benchmark.patch). Use a separate Cargo target
directory so the instrumented and ordinary builds have independent objects.

```bash
heap_source="$pilot_dir/heap-source"
mkdir "$heap_source"
git archive HEAD Cargo.toml Cargo.lock build.rs README.crates.md LICENSE NOTICE \
  src stdlib qcp/src/logical.rs qlt/src/permutation.rs research/rinf-scalar-gmp rinf-gmp \
  | tar -xf - -C "$heap_source"
(cd "$heap_source" &&
  printf '%s  %s\n' \
    c5a96f79c2af16f129e511fa09c8a32de8780f8fc90a1e6552efe740999db664 \
    rinf-gmp/backend/mpz.c | shasum -a 256 -c - &&
  git apply --unidiff-zero research/rinf-scalar-gmp/heap-benchmark.patch)
CARGO_TARGET_DIR="$pilot_dir/heap-target" cargo build --release --offline --locked \
  --example benchmark --manifest-path "$heap_source/research/rinf-scalar-gmp/Cargo.toml"
python3 research/rinf-scalar-gmp/check.py \
  --rust research/rinf-scalar-gmp/target/release/phase_pilot \
  --lean "$pilot_dir/phase-reference" \
  --benchmark research/rinf-scalar-gmp/target/release/examples/benchmark \
  --heap-benchmark "$pilot_dir/heap-target/release/examples/benchmark" --repetitions 3000
```

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
