#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail

: "${CHARON:?Set CHARON to the pinned Charon executable}"
: "${AENEAS:?Set AENEAS to the pinned Aeneas executable}"
: "${LAKE:?Set LAKE to the Lean 4.35.0 Lake executable}"
: "${AENEAS_LEAN:?Set AENEAS_LEAN to the prepared Aeneas Lean backend}"

proof=research/rinf-scalar-proof
scalar=lean-kernel/QleisliKernel/RInfScalar.lean
rust_source=src/exact_scalar.rs
cd "$(git rev-parse --show-toplevel)"

charon_toolchain=$("$CHARON" toolchain-version)
aeneas_release=$("$AENEAS" -version)
rust_version=$(rustc -Vv)
lean_version=$("$LAKE" -d "$AENEAS_LEAN" env lean --version)
if [[ "$charon_toolchain" != nightly-2026-09-17 ||
      "$aeneas_release" != 'aeneas nightly-2026.11.08-c5eb4a2' ||
      "$rust_version" != *'commit-hash: 923c95cdf5ba65cea505aa2ea829f578e1506ed8'* ||
      "$lean_version" != 'Lean (version 4.35.0, '* ]]; then
  printf '%s\n' 'The scalar experiment requires the toolchains pinned in its README.' >&2
  exit 1
fi

# Bind the reported commit to the inputs of the locked Cargo build.
git diff --exit-code HEAD -- Cargo.toml Cargo.lock build.rs src "$scalar"
printf 'Source commit %s\n' "$(git rev-parse HEAD)"
for file in Cargo.toml Cargo.lock build.rs "$rust_source" src/contract/exact.rs "$scalar"; do
  printf 'Source blob %s %s\n' "$(git hash-object "$file")" "$file"
done
printf 'Cargo profile: library, default features, locked offline dependencies\n'
printf '%s\n' "$("$CHARON" version)" "$charon_toolchain" "$aeneas_release" "$rust_version" "$lean_version"

output=$(mktemp -d)
trap 'rm -rf -- "$output"' EXIT
export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
sysroot=$(rustc --print sysroot)

lean_check() {
  "$LAKE" -d "$AENEAS_LEAN" env lean -DwarningAsError=true "$@" | tee -a "$output/lean.log"
}

model="$output/ExtractedScalar"
"$CHARON" cargo --preset=aeneas --sysroot "$sysroot" --start-from crate::exact_scalar \
  --dest-file "$model.llbc" -- --lib --locked --offline
"$AENEAS" -backend lean -namespace RustScalar -abort-on-error -no-progress-bar \
  -dest "$output" "$model.llbc"
lean_check -R "$output" -o "$model.olean" "$model.lean"
mkdir "$output/QleisliKernel"
lean_check -R lean-kernel -o "$output/QleisliKernel/RInfScalar.olean" "$scalar"
lean_check -R "$proof" -o "$output/LegacyArithmetic.olean" "$proof/LegacyArithmetic.lean"
lean_check "$proof/Refusal.lean"
lean_check "$proof/Arithmetic.lean"
lean_check -R "$proof" -o "$output/Denominator.olean" "$proof/Denominator.lean"
lean_check -R "$proof" -o "$output/CoefficientAddition.olean" "$proof/CoefficientAddition.lean"
lean_check -R "$proof" -o "$output/PhaseOrder.olean" "$proof/PhaseOrder.lean"
lean_check -R "$proof" -o "$output/Merge.olean" "$proof/Merge.lean"
lean_check -R "$proof" -o "$output/SingletonAddition.olean" "$proof/SingletonAddition.lean"
lean_check -R "$proof" -o "$output/ScalarModel.olean" "$proof/ScalarModel.lean"
lean_check "$proof/ExecutableRepresentation.lean"
lean_check -R "$proof" -o "$output/LegacyForward.olean" "$proof/LegacyForward.lean"
lean_check -R "$proof" -o "$output/LegacyReverseSupport.olean" "$proof/LegacyReverseSupport.lean"
lean_check -R "$proof" -o "$output/LegacyReverseDyadic.olean" "$proof/LegacyReverseDyadic.lean"
lean_check -R "$proof" -o "$output/LegacyReversePack.olean" "$proof/LegacyReversePack.lean"
lean_check "$proof/LegacyReverse.lean"
lean_check -R "$proof" -o "$output/AdditionCorrespondence.olean" "$proof/AdditionCorrespondence.lean"
lean_check -R "$proof" -o "$output/NegationCorrespondence.olean" "$proof/NegationCorrespondence.lean"
lean_check -R "$proof" -o "$output/PhaseReduction.olean" "$proof/PhaseReduction.lean"
lean_check -R "$proof" -o "$output/PhaseProduct.olean" "$proof/PhaseProduct.lean"
lean_check -R "$proof" -o "$output/TermProduct.olean" "$proof/TermProduct.lean"
lean_check -R "$proof" -o "$output/ProductPosition.olean" "$proof/ProductPosition.lean"
lean_check -R "$proof" -o "$output/ProductAccumulation.olean" "$proof/ProductAccumulation.lean"
lean_check "$proof/MultiplicationCorrespondence.lean"
lean_check "$proof/ConjugationCorrespondence.lean"
lean_check "$proof/SubtractionCorrespondence.lean"
lean_check "$proof/WireRefusal.lean"
lean_check -R "$proof" -o "$output/DecimalReader.olean" "$proof/DecimalReader.lean"
lean_check -R "$proof" -o "$output/WireDecode.olean" "$proof/WireDecode.lean"
lean_check -R "$proof" -o "$output/WirePayload.olean" "$proof/WirePayload.lean"
lean_check -R "$proof" -o "$output/WireRowValidation.olean" "$proof/WireRowValidation.lean"
lean_check -R "$proof" -o "$output/WireFieldRoundTrip.olean" "$proof/WireFieldRoundTrip.lean"
lean_check -R "$proof" -o "$output/WireRowFields.olean" "$proof/WireRowFields.lean"
lean_check -R "$proof" -o "$output/DecimalWriter.olean" "$proof/DecimalWriter.lean"
lean_check -R "$proof" -o "$output/WireWriter.olean" "$proof/WireWriter.lean"
lean_check "$proof/WireSuccess.lean"
lean_check "$proof/WireReadRoundTrip.lean"

awk '
  / depends on axioms: / {
    sub(/^.* depends on axioms: \[/, "")
    names = $0
    while (names !~ /\]$/ && (getline > 0)) {
      sub(/^[[:space:]]+/, "")
      names = names " " $0
    }
    if (!sub(/\]$/, "", names)) {
      print "Incomplete axiom audit: " names
      failed = 1
      next
    }
    count = split(names, assumptions, ", ")
    for (i = 1; i <= count; i++) {
      name = assumptions[i]
      if (name != "propext" && name != "Classical.choice" && name != "Quot.sound") {
        print "Unexpected proof axiom: " name
        failed = 1
      }
    }
  }
  END { exit failed }
' "$output/lean.log"
