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
cd "$proof/../../lean-kernel"
archive=$(lake -q query QleisliKernel:static)
lake env bash -euo pipefail -c '
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  sources=()
  for module in WideWire WidePhase WideResult WideMerge PeerWire WideCoefficient \
    WidePhaseComputation WideControl WideControlProbe "$5"; do
    lean -DwarningAsError=true --root="$1" -o "$2/$module.olean" --c="$2/$module.c" "$1/$module.lean"
    sources+=("$2/$module.c")
  done
  leanc -O2 -o "$2/qleisli-kernel" "${sources[@]}" "$3" "$4"
' bash "$proof" "$output" "$archive" "$gmp" "$entry"
install -m 0755 "$output/qleisli-kernel" "$destination"
