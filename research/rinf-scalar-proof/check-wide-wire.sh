#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail

proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd -- "$proof_dir/../.." && pwd)
if [[ $# -gt 1 ]]; then
  echo "usage: $0 [path-to-gmp-phase-pilot]" >&2
  exit 2
fi
pilot=${1:-}
gmp_archive=
if [[ -n "$pilot" ]]; then
  [[ "$pilot" = /* ]] || pilot="$PWD/$pilot"
  [[ -x "$pilot" ]] || { echo "GMP phase pilot must be executable" >&2; exit 2; }
  : "${QLEISLI_GMP_PILOT_PREFIX:?Set the pinned GMP prefix used to build the Rust pilot}"
  gmp_archive=$(cd -- "$QLEISLI_GMP_PILOT_PREFIX/lib" && pwd)/libgmp.a
  [[ -f "$gmp_archive" ]] || { echo "Pinned static GMP archive is missing" >&2; exit 2; }
fi
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT

cd "$repo/lean-kernel"
lake build QleisliKernel.RInfScalar +Protocol.Product +Protocol.VerificationRequest
lake env lean -DwarningAsError=true --root="$proof_dir" -o "$out/WideWire.olean" "$proof_dir/WideWire.lean"
lake env bash -e -c '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean -DwarningAsError=true --root="$2" -o "$1/WidePhase.olean" "$2/WidePhase.lean"
  lean -DwarningAsError=true --root="$2" -o "$1/WideResult.olean" "$2/WideResult.lean"
  lean -DwarningAsError=true --root="$2" -o "$1/WideMerge.olean" "$2/WideMerge.lean"
  lean -DwarningAsError=true --run "$2/WideWireConformance.lean"
  lean -DwarningAsError=true --root="$2" -o "$1/PeerWire.olean" "$2/PeerWire.lean"
  lean -DwarningAsError=true --root="$2" -o "$1/WideCoefficient.olean" "$2/WideCoefficient.lean"
  python3 "$2/check-wide-coefficient.py"
  lean -DwarningAsError=true --root="$2" -o "$1/WideRequest.olean" "$2/WideRequest.lean"
  lean -DwarningAsError=true --run "$2/WidePhaseConformance.lean"
  if [[ -n "$3" ]]; then
    kernel_archive=$(lake -q query QleisliKernel:static)
    for module in PeerWire WordWirePeer WideWire WidePhase WideResult WideMerge WideRequest WideCoefficient WidePhaseConformance; do
      lean -DwarningAsError=true --root="$2" --c="$1/$module.c" "$2/$module.lean"
    done
    leanc -O2 -o "$1/lean-word-phase" "$1/WordWirePeer.c" "$1/PeerWire.c" "$kernel_archive" "$4"
    leanc -O2 -o "$1/lean-wide-phase" "$1/WidePhaseConformance.c" "$1/PeerWire.c" \
      "$1/WidePhase.c" "$1/WideWire.c" "$1/WideResult.c" "$1/WideMerge.c" "$1/WideRequest.c" \
      "$1/WideCoefficient.c" "$kernel_archive" "$4"
    python3 "$2/check-wide-phase-cross.py" "$1/lean-wide-phase" "$1/lean-word-phase" "$3" "$1"
  fi
' bash "$out" "$proof_dir" "$pilot" "$gmp_archive"
