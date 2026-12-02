# Rust scalar extraction experiment

`Refusal.lean` proves that an exponent gap of at least 64 bits makes the
extracted Cargo implementation of `add_coefficients` return `ScalarError::Capacity`.
The theorem ranges over both operand orders and every pair of coefficient
numerators. Its conclusion distinguishes the Rust error variant from a panic
or a divergent computation in the Aeneas model. See the scalar profile and
the scope of the remaining work in the [kernel notes](../../lean-kernel/rinf-scalar.md).

Run the experiment from the Qleisli repository root using a writable temporary
directory. Set `CHARON` and `AENEAS` to the pinned executables and set `LAKE` and
`AENEAS_LEAN` to the Lean 4.35.0 Lake executable and the prepared Aeneas backend
package. Use the published Aeneas build `nightly-2026.11.08-c5eb4a2`, Charon
`8cae8fd1905946de61147a65ecdd7122cc6b491b` and its Rust compiler
`nightly-2026-09-17`. The Aeneas backend uses the Mathlib revision from its
locked Lake manifest. Charon needs the matching `cargo`, `rustc` and sysroot.
Populate Cargo's locked dependency cache before the offline invocation.

```sh
output=$(mktemp -d)
git rev-parse HEAD
"$CHARON" cargo --preset=aeneas --sysroot "$(rustc --print sysroot)" \
  --start-from crate::exact_scalar::add_coefficients \
  --dest-file "$output/ExtractedAdd.llbc" -- --lib --locked --offline
"$AENEAS" -backend lean -namespace RustScalar -abort-on-error -no-progress-bar \
  -dest "$output" "$output/ExtractedAdd.llbc"
"$LAKE" -d "$AENEAS_LEAN" env lean -DwarningAsError=true \
  -R "$output" -o "$output/ExtractedAdd.olean" "$output/ExtractedAdd.lean"
LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}" "$LAKE" -d "$AENEAS_LEAN" env \
  lean -DwarningAsError=true research/rinf-scalar-proof/Refusal.lean
```

The experiment selects one function directly from the default-feature Cargo
library. Lean checks the theorem against the generated function. The Aeneas
translation and its Rust standard-library models remain assumptions of the
experiment. Correspondence with the independent Lean coefficient and wire
implementations, and validation of the compiler-to-model step, remain open.

Extracting all of `crate::exact_scalar` from the same Cargo source reached the
decoder's loop. The pinned Aeneas prepass stopped with `Early returns inside
of loops are not supported yet`. The decoder now carries its result to the
loop exit. Extracting the reachable code from `exact_scalar::decode_wire`
passes that prepass and stops at `str::strip_suffix`. Aeneas reports
`Unimplemented` while translating Rust's `Pattern` and `ReverseSearcher`
bounds. The next codec step is to check the canonical ASCII fields on byte
slices using explicit bounds on lengths, offsets and decimal conversion.

[Aeneas source-to-Lean walkthrough](https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md)
