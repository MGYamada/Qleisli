#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
# Verify the shared dependency pins before reusing the library's package directory.
python3 -c 'import sys; sys.path.insert(0,"scripts"); from assemble_release_site import ROOT, qptl_toolchain; qptl_toolchain(ROOT)'
cd qptl/docbuild
mkdir -p .lake ../.lake/packages
if [[ ! -e .lake/packages && ! -L .lake/packages ]]; then
  ln -s ../../.lake/packages .lake/packages
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
python3 ../../scripts/fetch_mathlib.py ../QPTL ../QPTL.lean
lake build QPTL '@doc-gen4/doc-gen4'
# Keep doc-gen4's database and per-module docInfo traces between invocations.
targets=$(python3 - <<'PY'
import json
from pathlib import Path
packages = json.loads(Path("../lake-manifest.json").read_bytes())["packages"]
names = ["qptl", *(row["name"].strip("«»") for row in packages)]
print(" ".join(f"@{name}:srcUri.github" for name in names))
PY
)
read -r -a source_targets <<< "$targets"
DOCGEN_SRC=github lake build "${source_targets[@]}" QPTL:docs
