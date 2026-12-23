#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
# Run expensive checks outside GitHub Actions. No hosted receipts or publication.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
mode=${1:-help}
case "$mode" in
  full|release|records|proofs|rust|native|interop|bundle|distribution|shadow|site) ;;
  help|--help|-h)
    echo 'Usage: bash scripts/validate_local.sh MODE [EXACT_BASE]'
    echo 'Modes: full release records proofs rust native interop bundle distribution shadow site'
    echo 'full, release and records require an exact comparison commit.'
    echo 'v0.3.2 through v0.3.4 releases also require RELEASE_VERIFIER_ROOT, RELEASE_REQUIREMENTS_BASE and RELEASE_APPROVAL_COMMIT.'
    exit 0 ;;
  *) echo "Unknown validation mode: $mode" >&2; exit 2 ;;
esac
[[ ${GITHUB_ACTIONS:-} != true ]] || { echo 'Use a local checkout' >&2; exit 2; }
head=$(git rev-parse HEAD)
base=${2:-}
case "$mode" in
  full|release|records)
    [[ $base =~ ^[0-9a-f]{40}$ && $base != "$head" ]] || { echo 'Supply a distinct reviewed base commit' >&2; exit 2; }
    git cat-file -e "$base^{commit}"
    status=$(git status --porcelain) || exit 2
    [[ -z $status ]] || { echo 'Use a clean checkout' >&2; exit 2; } ;;
esac
version=$(python3 -c 'import tomllib; print(tomllib.load(open("Cargo.toml","rb"))["package"]["version"])')
stdlib_layout=$(PYTHONPATH="scripts${PYTHONPATH:+:$PYTHONPATH}" python3 -c '
import sys
from stdlib_site import reference_format
print(reference_format(sys.argv[1]))
' "$version")
if [[ $mode == release && $version != 0.3.1 && $version != 0.3.2 && $version != 0.3.3 && $version != 0.3.4 ]]; then
  echo "No reviewed local release lane for Qleisli $version" >&2
  exit 2
fi
approval=
if [[ $mode == release && ( $version == 0.3.2 || $version == 0.3.3 || $version == 0.3.4 ) ]]; then
  profile="v${version//./}"
  : "${RELEASE_VERIFIER_ROOT:?Supply a trusted verifier checkout for this release}"
  : "${RELEASE_REQUIREMENTS_BASE:?Supply the independently reviewed requirements commit}"
  : "${RELEASE_APPROVAL_COMMIT:?Supply the independently reviewed approval commit}"
  verifier=$(cd "$RELEASE_VERIFIER_ROOT" && pwd -P)
  [[ $verifier != "$(pwd -P)" ]] || { echo 'Use a verifier checkout outside the candidate' >&2; exit 2; }
  approval=$(python3 "$verifier/scripts/check_${profile}_requirements.py" --root "$PWD" \
    --base-ref "$RELEASE_REQUIREMENTS_BASE" --approval-commit "$RELEASE_APPROVAL_COMMIT")
  [[ -n $approval ]] || { echo 'Missing release approval receipt' >&2; exit 2; }
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/qleisli-validation.XXXXXXXX")
out=$(cd "$out" && pwd -P)
if [[ -n $approval ]]; then
  printf '%s\n' "$approval" > "$out/${profile}-requirements-approval.json"
fi
echo "Local validation of $head in $out"
unset QLEISLI_KERNEL
kernel_path="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
# Homebrew Cargo lacks rustup's +toolchain selection used by the shared plans.
if [[ -x /opt/homebrew/opt/rustup/bin/cargo ]]; then
  export PATH="/opt/homebrew/opt/rustup/bin:$PATH"
fi
export RUSTUP_TOOLCHAIN=1.99.1
prepare_compiler_gmp() {
  if [[ -z ${QLEISLI_GMP_PREFIX:-} && -z ${QLEISLI_GMP_RECEIPT:-} ]]; then
    python3 scripts/build_pinned_gmp.py prepare --work "$out/gmp"
    export QLEISLI_GMP_PREFIX="$out/gmp/gmp-install" QLEISLI_GMP_RECEIPT="$out/gmp/evidence/gmp-build.json"
  fi
  if [[ $(uname -s) == Darwin ]]; then
    MACOSX_DEPLOYMENT_TARGET="$(python3 scripts/build_pinned_gmp.py baseline \
      --target "$(rustc -vV | sed -n 's/^host: //p')" minimum_macos)"
    export MACOSX_DEPLOYMENT_TARGET
  fi
}
group() {
  local name=$1
  shift
  python3 scripts/ci_profiles.py --checks "$name" --output "$out/$name" "$@"
  if [[ $name == native-runtime || $name == rust-latest ]]; then
    export QLEISLI_KERNEL="$kernel_path"
  fi
}
mathlib() {
  (cd lean && python3 ../scripts/fetch_mathlib.py Qleisli Qleisli.lean ../qptl/QPTL qptl-application)
}
proofs() {
  mathlib
  python3 scripts/check_schema_registry.py --report "$out/schema.json"
  (cd lean-kernel
   lake env lean -DwarningAsError=true Tests.lean
   lake env lean -DwarningAsError=true ../tests/fixtures/hierarchical_prepared_v030/Current.lean
   lake env leanchecker --fresh Main)
  python3 scripts/test_check_lean_kernel.py --compiled
  python3 scripts/test_lean_source_audit.py
  python3 scripts/test_ci_lean_build.py
  local args=()
  if [[ -n $base ]]; then args=(--base-ref "$base"); fi
  python3 scripts/check_constitution.py --verify-lean ${args[@]+"${args[@]}"}
  (cd qptl
   python3 ../scripts/fetch_mathlib.py QPTL QPTL.lean QPTLTests QPTLTests.lean
   lake build
   lake test
   lake env python3 test_audit.py)
  (cd lean/qptl-application
   python3 ../../scripts/fetch_mathlib.py ../Qleisli ../../qptl/QPTL ./*.lean
   lake build
   lake env python3 test_audit.py)
}
rust() {
  prepare_compiler_gmp
  for profile in latest msrv; do
    group "rust-$profile"
    group "rust-$profile-lint-research"
  done
  python3 scripts/check_tooling_phase.py --commit "$head"
  # Match ci_runtime.execution_environment(). The VM22 integration test
  # rebuilds the binary at this same path if its Cargo profile differs.
  CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0 \
    cargo +1.99.1 build --locked --bin qleisli
  group source-contracts --compiler target/debug/qleisli
  group source-semantics --compiler target/debug/qleisli
  python3 scripts/check_input_corpus.py target/debug/qleisli --quick --report "$out/corpus.json"
}
native() {
  prepare_compiler_gmp
  cargo fetch --locked
  python3 scripts/run_native_ci.py --workers 4 --output "$out/native"
}
interop() {
  prepare_compiler_gmp
  cargo build --locked --example interop --bin qleisli
  python3 scripts/test_interop_external.py target/debug/examples/interop --llvm-as llvm-as-18 --opt opt-18
  python3 scripts/test_connections.py
  python3 scripts/test_python_host.py
  llvm-as-18 tests/fixtures/interop/independent.ll -o "$out/independent.bc"
  opt-18 -passes=verify -disable-output "$out/independent.bc"
}
bundle() {
  prepare_compiler_gmp
  python3 scripts/package_lean_kernel.py --validation full --output "$out/bundle"
  local kernel="$out/bundle/bin/qleisli-kernel"
  cargo build --locked --bin qleisli
  python3 scripts/test_native_verification.py --kernel "$kernel" --record "$out/relocation" --workers 2
  QLEISLI_KERNEL="$kernel" python3 scripts/test_source_kernel.py
  python3 scripts/test_interop_native.py --kernel "$kernel" --record "$out/interop-native.json"
  python3 scripts/archive_lean_kernel.py --bundle "$out/bundle" --output "$out/native-distribution"
}
distribution() {
  if [[ $stdlib_layout == html ]]; then
    group native-runtime
    local reference=()
    if [[ $mode == release || $mode == site ]]; then
      reference=(--stage-stdlib)
    fi
    python3 scripts/check_maintained_support.py --commit "$head" --kernel "$QLEISLI_KERNEL" \
      --kernel-report "$out/native-runtime/results.json" --work "$out/maintained-support" \
      ${reference[@]+"${reference[@]}"}
    if [[ $mode == full || $mode == release ]]; then
      python3 scripts/check_route_matrix.py --base-ref "$base" --compiler target/debug/qleisli \
        --qlirgo "$out/maintained-support/target/release/qlirgo" --report "$out/route-matrix.json"
    fi
    return
  fi
  if [[ -z ${QLEISLI_KERNEL:-} ]]; then group native-runtime; fi
  cargo fetch --locked
  cargo fetch --locked --manifest-path research/semantic-kernel/Cargo.toml
  python3 scripts/check_distribution.py --report "$out/distribution.json"
  crate=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["crate"]["path"])' "$out/distribution.json")
  local pair=()
  if [[ $mode == release ]]; then
    export RELEASE_TRUSTED_BASE="$base"
    pair=(--approved-release-pair)
  fi
  local commit
  commit=$(python3 scripts/check_qleisli_sources.py --pin ${pair[@]+"${pair[@]}"})
  git init -q "$out/qlirgo"
  git -C "$out/qlirgo" fetch --depth=1 https://github.com/MGYamada/qlirgo.git "$commit"
  git -C "$out/qlirgo" checkout --detach FETCH_HEAD
  pair+=(--companion "$out/qlirgo" --crate "$crate" --kernel "$QLEISLI_KERNEL")
  python3 scripts/check_qleisli_sources.py "${pair[@]}" --output "$out/maintained.json"
  if [[ $mode == release || $mode == site ]]; then
    python3 scripts/stage_stdlib_api.py "${pair[@]}" --output "$out/stdlib"
  fi
}
site() {
  local stdlib="$out/stdlib"
  if [[ $stdlib_layout == html ]]; then
    stdlib="$out/maintained-support/stdlib"
  fi
  group book
  bash scripts/build_qptl_docs.sh
  local html="$PWD/qptl/docbuild/.lake/build/doc"
  local digest layout=markdown previous qptl_asset=Mathlib/Algebra/Algebra/Defs.html
  local retained=() support=() baseline=()
  digest=$(shasum -a 256 "$stdlib/reference.json" | cut -d' ' -f1)
  if [[ -d "$stdlib/html" ]]; then
    layout=html
    qptl_asset=declarations/declaration-data.bmp
    local maintained
    maintained=$(dirname "$stdlib")
    support=(--support-audit "$maintained/report.json"
      --support-package "$maintained/package-target/package/qleisli-tooling-$version.crate")
    previous=$(PYTHONPATH=scripts python3 -c 'from assemble_release_site import V031_PAGES_COMMIT; print(V031_PAGES_COMMIT)')
    if ! git cat-file -e "$previous^{commit}"; then
      git fetch --no-tags --depth=1 origin "$previous"
    fi
    mkdir "$out/published-pages"
    git --no-replace-objects archive "$previous" v0.3.1 | tar -x -C "$out/published-pages"
    retained=(--retained "$out/published-pages")
    baseline=(--baseline "$out/published-pages/v0.3.1")
  fi
  python3 scripts/assemble_release_site.py record-qptl --input "$html" --output "$out/qptl.json"
  python3 scripts/assemble_release_site.py assemble --stdlib "$stdlib/$layout" \
    --stdlib-receipt "$stdlib/reference.json" --stdlib-sha256 "$digest" \
    ${support[@]+"${support[@]}"} ${baseline[@]+"${baseline[@]}"} \
    --qptl "$html" --qptl-record "$out/qptl.json" --theorem-page QPTL/RInfCanonical.html \
    --theorem QPTL.DyadicCyclotomic.scalarEvaluation_eq_iff_terms \
    --qptl-asset "$qptl_asset" --output "$out/v$version"
  digest=$(shasum -a 256 "$out/v$version/release-site.json" | cut -d' ' -f1)
  python3 scripts/assemble_release_site.py rehearse --book target/mdbook --release "$out/v$version" \
    --release-manifest-sha256 "$digest" ${retained[@]+"${retained[@]}"}
}
case "$mode" in
  full|release)
    python3 scripts/check_pr_size.py --base "$base" --head "$head"
    python3 scripts/check_fixture_budget.py --base "$base" --head "$head"
    python3 scripts/check_fixture_references.py --head "$head" --changed-since "$base"
    group ci-preflight
    python3 scripts/test_check_release_ready.py
    group source-integrity
    group repository-integrity
    proofs
    rust
    bash experimental/family-induction/run.sh target/debug/qleisli
    native
    interop
    JULIA_LOAD_PATH='@:@stdlib' julia --startup-file=no --project=julia -e 'using Pkg; Pkg.instantiate(); include("julia/test/runtests.jl")'
    bundle
    distribution
    if [[ $mode == release ]]; then site; else group book; fi
    # Bash 3.2 can continue past a failed [[ ... ]] even with errexit.
    final_head=$(git rev-parse HEAD) || exit 1
    status=$(git status --porcelain) || exit 1
    if [[ $final_head != "$head" || -n $status ]]; then
      echo "HEAD or working tree changed during local $mode validation" >&2
      exit 1
    fi ;;
  records)
    mathlib
    python3 scripts/check_lean_kernel.py
    (cd lean-kernel && lake build)
    (cd lean && lake build)
    python3 -B scripts/refresh_current_proof_records.py --source-commit "$head" --local-base "$base" --output "$out/records" ;;
  shadow)
    prepare_compiler_gmp
    group native-runtime
    cargo fetch --locked
    python3 scripts/shadow_native_drivers.py --first shared --workers 4 --output "$out/shadow" ;;
  site) distribution; site ;;
  distribution) distribution ;;
  native|interop) group native-runtime; "$mode" ;;
  proofs|rust|bundle) "$mode" ;;
esac
echo "Local $mode checks passed for $head. Results in $out."
