#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail

proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd -- "$proof_dir/../.." && pwd)
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT

cd "$repo/lean-kernel"
lake build QleisliKernel.RInfScalar
lake env lean -DwarningAsError=true --root="$proof_dir" -o "$out/WideWire.olean" "$proof_dir/WideWire.lean"
lake env bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -DwarningAsError=true --run "$2"' \
  bash "$out" "$proof_dir/WideWireConformance.lean"
