#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
usage() {
  echo 'usage: bash experimental/family-induction/run.sh [--cli] PATH_TO_QLEISLI | --proofs [ABSOLUTE_IMPORT_DIR]' >&2
  exit 2
}
mode=both
imports=
case ${1-} in
  --proofs)
    mode=proofs
    if [[ $# != 1 ]]; then
      [[ $# == 2 && $2 == /* && $2 != *:* && -d $2 ]] || usage
      imports=$2
    fi ;;
  --cli) mode=cli; shift ;;
esac
if [[ $mode != proofs ]]; then
  [[ $# == 1 && -f $1 && -x $1 ]] || usage
  case $1 in
    /*) cli=$1 ;;
    *) cli="$PWD/$1" ;;
  esac
fi
cd "$(dirname "$0")/../.."
trial="$PWD/experimental/family-induction"
proposals="$trial/programs/qirf-v2"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# The two CI jobs share versioned input bytes, never executable code or an
# acceptance receipt. A local combined run feeds the fresh copies to Lean.
if [[ $mode != proofs ]]; then
  export QLEISLI_KERNEL=${QLEISLI_KERNEL:-"$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"}
  for entry in init_zero flip_all; do
    for n in 0 1 2 3; do
      args=("--entry=main::$entry" "--module=main=$trial/programs/main.qli" "--nat=n=$n" --ir-profile=raw)
      artifact="$entry.$n.qirf"
      "$cli" check "${args[@]}"
      "$cli" emit-proposal "${args[@]}" "--output=$work/$artifact"
      "$cli" verify-ir "$work/$artifact" --edition=2026
      cmp "$work/$artifact" "$proposals/$artifact"
    done
  done
  if [[ $mode == cli ]]; then exit 0; fi
  proposals=$work
fi

# Build outside Lake's source and output trees. Only the pinned toolchain,
# this invocation's proof objects and the existing kernel library are visible.
cd lean-kernel
export LEAN_PATH="$work:${imports:-$PWD/.lake/build/lib/lean}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
options=(-DautoImplicit=false -DwarningAsError=true)
proofs=(
  FamilyInduction RegisterAction InitZero FlipAll FamilyTests
  SurfaceFixture SurfaceCircuit SurfaceProjector SurfaceWord SurfaceHistory SurfaceSpace
  SurfaceTime SurfacePublic SurfaceCode SurfaceWitness SurfaceLogical SurfaceMutations SurfaceProof
)
for module in "${proofs[@]}" CheckProposals; do
  lean "${options[@]}" -R "$trial" -o "$work/$module.olean" "$trial/$module.lean"
done
printf 'import %s\n' "${proofs[@]}" > "$work/FamilyReplay.lean"
lean "${options[@]}" -R "$work" -o "$work/FamilyReplay.olean" "$work/FamilyReplay.lean"
lean "${options[@]}" "$trial/FamilyAudit.lean"
leanchecker --fresh FamilyReplay
leanchecker CheckProposals
lean "${options[@]}" --run "$trial/CheckProposals.lean" "$proposals"
