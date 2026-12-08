#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && "$2" != --probe ) ]]; then
  echo "usage: $0 output [--probe]" >&2
  exit 2
fi
: "${QLEISLI_GMP_PILOT_PREFIX:?Set the verified GMP 6.3.0 installation prefix}"
gmp=$(cd -- "$QLEISLI_GMP_PILOT_PREFIX/lib" && pwd)/libgmp.a
[[ -f "$gmp" ]] || { echo "Missing the GMP 6.3.0 archive" >&2; exit 2; }
destination=$1
[[ "$destination" = /* ]] || destination="$PWD/$destination"
entry=WideKernelMain
if [[ ${2:-} == --probe ]]; then
  entry=WideControlProbeMain
fi

proof=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
output=$(mktemp -d)
trap 'rm -r -- "$output"' EXIT
modules=(WideWire WidePhase WideResult WideMerge PeerWire WideCoefficient
  WidePhaseComputation WideControl WideControlProbe "$entry")
python3 "$proof/prepare-wide-audit.py" "$output/WideAudit.lean" "${modules[@]}"
cd "$proof/../../lean-kernel"
archive=$(lake -q query QleisliKernel:static)
lake env bash -euo pipefail -c '
  proof=$1
  output=$2
  archive=$3
  gmp=$4
  shift 4
  export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
  sources=()
  for module in "$@"; do
    lean -DwarningAsError=true --root="$proof" -o "$output/$module.olean" \
      --c="$output/$module.c" "$proof/$module.lean"
    sources+=("$output/$module.c")
  done
  lean -DwarningAsError=true --root="$output" "$output/WideAudit.lean"
  leanc -O2 -o "$output/qleisli-kernel" "${sources[@]}" "$archive" "$gmp"
' bash "$proof" "$output" "$archive" "$gmp" "${modules[@]}"
install -m 0755 "$output/qleisli-kernel" "$destination"
