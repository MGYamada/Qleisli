#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.35.0'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p "$tmp/Shor"
for x in Postprocess Factorization FactorizationTests Peak15 Order Reduction Success Legendre Recovery OrderBounds GoodBins Center GateArith GatePowers GateShor Discrete Tests PhaseOrder PhaseSum BlockBound Mass Normalize Dyadic Radicals Compare Probability FactorProbability RealOrder Certificate OrderTests; do
  echo "Checking Shor.$x"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R . -o "$tmp/Shor/$x.olean" "Shor/$x.lean"
done
lean -DautoImplicit=false -DwarningAsError=true -R . -o "$tmp/Shor.olean" Shor.lean
lean --run CheckExample.lean
echo "Passed all modules."
