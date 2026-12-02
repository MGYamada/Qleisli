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

The extracted wire roots are `encode_wire` and `decode_wire`, which supply
the bytes for the public `SparseScalar::encode` and `SparseScalar::decode`
wrappers. Byte traversal exposes the actual decimal and framing operations.
Keeping header processing outside the term loops avoids the pinned Aeneas
borrow-joining limitation. The scalar stores a phase-ordered sequence, so
decoding preserves the wire order and addition merges the two supports in
phase order.

Use the same pinned tools and temporary directory for the wire model and its
proofs. This compiles the independent production codec's source with the
research compiler so that the theorems can import both implementations.

```sh
"$CHARON" cargo --preset=aeneas --sysroot "$(rustc --print sysroot)" \
  --start-from crate::exact_scalar::encode_wire \
  --start-from crate::exact_scalar::decode_wire \
  --dest-file "$output/ExtractedWire.llbc" -- --lib --locked --offline
"$AENEAS" -backend lean -namespace RustScalar -abort-on-error -no-progress-bar \
  -dest "$output" "$output/ExtractedWire.llbc"
"$LAKE" -d "$AENEAS_LEAN" env lean -DwarningAsError=true \
  -R "$output" -o "$output/ExtractedWire.olean" "$output/ExtractedWire.lean"
mkdir -p "$output/QleisliKernel"
"$LAKE" -d "$AENEAS_LEAN" env lean -DwarningAsError=true -R lean-kernel \
  -o "$output/QleisliKernel/RInfScalar.olean" lean-kernel/QleisliKernel/RInfScalar.lean
LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}" "$LAKE" -d "$AENEAS_LEAN" env \
  lean -DwarningAsError=true research/rinf-scalar-proof/WireRefusal.lean
LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}" "$LAKE" -d "$AENEAS_LEAN" env \
  lean -DwarningAsError=true -R research/rinf-scalar-proof \
  -o "$output/WireDecode.olean" research/rinf-scalar-proof/WireDecode.lean
LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}" "$LAKE" -d "$AENEAS_LEAN" env \
  lean -DwarningAsError=true research/rinf-scalar-proof/WireSuccess.lean
```

`WireRefusal.lean` checks an agreement on the typed capacity refusal for every
oversized input of equal byte length and proves that missing framing on an
empty input returns the Rust malformed-wire error. `WireDecode.lean` proves
that the extracted Rust decoder accepts the canonical UTF-8 bytes
`rinfty-sparse-v1\n0\n` and returns an empty support. The proof covers the
framing, version, decimal count and empty term loop. `WireSuccess.lean` shows
that the extracted encoder emits those bytes and that feeding its output to
the extracted decoder returns the original empty support. The independent Lean
codec accepts and reproduces the same wire. The extracted wire roots and the
checked theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
General byte equivalence and public string wrapper correspondence remain open.

[Aeneas source-to-Lean walkthrough](https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md)
