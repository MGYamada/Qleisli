# Hybrid GMP phase numerator pilot

[Qleisli #823](https://github.com/MGYamada/Qleisli/issues/823) requires an
executed pilot and independent review of the narrow FFI boundary before
production adoption. This independent Cargo package exercises signed
phase construction and conjugation, with the existing `rinfty-sparse-v1`
bytes for one phase term of coefficient `1` or `-1`. The Rust key uses a
`u64` for small values and an owned GMP integer for larger ones. Signed
reduction returns a `u64` key whenever its result fits, including after a
second conjugation. The pilot uses no third-party Rust dependencies.

## FFI contract

The C shim owns `mpz_t` and uses the installed GMP header for its ABI.
`gmp.rs` is the only Rust module with an unsafe-code allowance. Each Rust
`Integer` owns one pointer, read-only calls borrow it, and mutable calls
require an exclusive borrow. Drop clears and frees the original GMP object.
Word export checks sign and width before writing its `u64` output. The
decimal buffer is sized from GMP's same-object bound, including the sign
and NUL byte. Allocation failure follows the native allocator's abort behavior;
the pilot applies wire and exponent limits before the corresponding large
operations and reports a typed capacity error for those limits.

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

The pilot provides code and observations for FFI review. Production adoption
still requires approval of the isolated unsafe-code boundary, checked
refinement of the executed foreign path, the complete sparse operations and
codec, mixed-version qualification, benchmarks and package verification on
the declared hosts. The Lean theorem covers the arithmetic split. The stock
Lean toolchain used to execute this reference has its own build provenance.
The main compiler and checked-source paths continue to use the existing
scalar implementation during review.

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
rustup run 1.99.1 cargo test --offline --locked --manifest-path research/rinf-scalar-gmp/Cargo.toml
rustup run 1.99.1 cargo build --release --offline --locked --manifest-path research/rinf-scalar-gmp/Cargo.toml
(cd lean-kernel &&
  lake env lean -DwarningAsError=true --root=../research/rinf-scalar-gmp \
    -c "$pilot_dir/Reference.c" ../research/rinf-scalar-gmp/Reference.lean &&
  lake env leanc -O2 -o "$pilot_dir/phase-reference" "$pilot_dir/Reference.c")
python3 research/rinf-scalar-gmp/check.py \
  --rust research/rinf-scalar-gmp/target/release/phase_pilot --lean "$pilot_dir/phase-reference"
```

The cross-check includes the 65-bit conjugate `36893488147419103231 / 2^66`
with coefficient `-1`, canonical keys on both sides of `2^64`, a signed
input and remainder both wider than 128 bits, a 2047-bit inverse phase,
a historical wire fixture, malformed encodings, and independent capacity
refusals. Rust unit tests check that both directions of the word-size
transition use the intended representation.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
