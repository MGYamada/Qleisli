#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
set -euo pipefail

[[ $# -eq 2 ]] || { echo "usage: $0 qleisli qleisli-kernel" >&2; exit 2; }
compiler=$1
kernel=$2
[[ "$compiler" = /* ]] || compiler="$PWD/$compiler"
[[ "$kernel" = /* ]] || kernel="$PWD/$kernel"
[[ -x "$compiler" && -x "$kernel" ]] || { echo "Both Qleisli binaries must be executable" >&2; exit 2; }

proof=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
output=$(mktemp -d)
trap 'rm -r -- "$output"' EXIT
bash "$proof/build-wide-kernel.sh" "$output/wide-control-probe" --probe
python3 "$proof/check-wide-control.py" "$compiler" "$kernel" "$output/wide-control-probe"
