#!/usr/bin/env bash
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
# Prepare the pinned extraction tools on Linux x86_64, then replay the original checks.
set -euo pipefail
[[ $(uname -s)-$(uname -m) == Linux-x86_64 ]] || { echo 'Requires Linux x86_64' >&2; exit 2; }
cd "$(git rev-parse --show-toplevel)"
tools=$(mktemp -d)
echo "Extraction work directory: $tools"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_NET_GIT_FETCH_WITH_CLI=true
commit=8cae8fd1905946de61147a65ecdd7122cc6b491b
git init -q "$tools/charon"
git -C "$tools/charon" fetch --depth=1 https://github.com/AeneasVerif/charon.git "$commit"
git -C "$tools/charon" checkout --detach FETCH_HEAD
git -C "$tools/charon" submodule update --init --recursive
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --component rustc-dev,llvm-tools,rust-src
(cd "$tools/charon/charon" && cargo build --locked --release --bin charon --bin charon-driver)
export CHARON="$tools/charon/charon/target/release/charon"
test "$("$CHARON" version)" = "0.1.313 ($commit)"
tag=nightly-2026.11.08-c5eb4a2
sha=2fe983cc442f7943b18afd10eb577c87c15724b9ca542ee037937f2dc5abe97b
curl --fail --location --retry 3 --output "$tools/aeneas.tar.gz" \
  "https://github.com/AeneasVerif/aeneas/releases/download/$tag/aeneas-linux-x86_64.tar.gz"
printf '%s  %s\n' "$sha" "$tools/aeneas.tar.gz" | sha256sum --check --strict
mkdir "$tools/aeneas"
tar -xzf "$tools/aeneas.tar.gz" -C "$tools/aeneas"
export AENEAS="$tools/aeneas/aeneas" AENEAS_LEAN="$tools/aeneas/backends/lean"
test "$("$AENEAS" -version)" = "aeneas $tag"
(cd "$AENEAS_LEAN" && lake exe cache get && lake build Aeneas)
LAKE=$(cd "$AENEAS_LEAN" && elan which lake)
export LAKE
cargo fetch --locked
bash research/rinf-scalar-proof/check.sh
