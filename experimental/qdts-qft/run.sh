#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
trial=$root/experimental/qdts-qft
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

(cd lean-kernel && lake build && lake env lean -DwarningAsError=true Audit.lean)
(cd qptl && lake build QPTL.DyadicCyclotomic)
math_path=$(cd qptl && lake env printenv LEAN_PATH)
export QLEISLI_KERNEL=$root/lean-kernel/.lake/build/bin/qleisli-kernel
cargo build --locked --lib
target=$(cargo metadata --locked --no-deps --format-version 1 |
  python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')
rustc --edition 2024 "$trial/emit.rs" --extern qleisli="$target/debug/libqleisli.rlib" \
  -L "dependency=$target/debug/deps" -o "$work/emit"
"$work/emit" "$work"
python3 "$trial/project.py" "$work" > "$work/Generated.lean"

# Compile the family, mutations and actual specializations without Mathlib.
cd "$root/lean-kernel"
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
compile() {
  lean -DautoImplicit=false -DwarningAsError=true -R "$1" -o "$work/$2.olean" "$1/$2.lean"
}
for mod in Family Circuit Fourier Tests; do compile "$trial" "$mod"; done
compile "$work" Generated
lean -DautoImplicit=false -DwarningAsError=true -s 65536 --run "$trial/Large.lean"

# Mathlib is visible only to the proof-side interpretation.
export LEAN_PATH="$LEAN_PATH:$math_path"
compile "$trial" Meaning
wc -c "$work"/*.olean
leanchecker -v Family Circuit Fourier Tests Generated Meaning
