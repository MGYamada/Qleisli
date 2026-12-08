#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
set -euo pipefail

[[ $# -eq 2 ]] || { echo "usage: $0 qleisli qleisli-kernel" >&2; exit 2; }
: "${QLEISLI_GMP_PILOT_PREFIX:?Set the verified GMP 6.3.0 installation prefix}"
gmp=$(cd -- "$QLEISLI_GMP_PILOT_PREFIX/lib" && pwd)/libgmp.a
[[ -f "$gmp" ]] || { echo "Missing the GMP 6.3.0 archive" >&2; exit 2; }
compiler=$1
kernel=$2
[[ "$compiler" = /* ]] || compiler="$PWD/$compiler"
[[ "$kernel" = /* ]] || kernel="$PWD/$kernel"
[[ -x "$compiler" && -x "$kernel" ]] || { echo "Both Qleisli binaries must be executable" >&2; exit 2; }

proof=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
output=$(mktemp -d)
trap 'rm -r -- "$output"' EXIT
cd "$proof/../../lean-kernel"
archive=$(lake -q query QleisliKernel:static)
lake env bash -e -c '
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  sources=()
  for module in WideWire WidePhase WideResult WideMerge PeerWire WideCoefficient \
    WidePhaseComputation WideControl WideControlProbe; do
    lean -DwarningAsError=true --root="$1" -o "$2/$module.olean" --c="$2/$module.c" "$1/$module.lean"
    sources+=("$2/$module.c")
  done
  leanc -O2 -o "$2/wide-control-probe" "${sources[@]}" "$3" "$4"
' bash "$proof" "$output" "$archive" "$gmp"
python3 "$proof/check-wide-control.py" "$compiler" "$kernel" "$output/wide-control-probe"
