# Qleisli tooling library

`qleisli-tooling` is the linked Rust support library for qlirgo, qlilint,
qlifmt and qlidoc. It provides the Qleisli AST, lexer and parser, documented
syntax, checked frontend and project loading, bundled standard library, and
the native checker adapter used by qlirgo and qlilint. Qlirgo doctests also
use the accepted-program types and reference simulator, including exact-zero
classification. Formatting and documentation generation operate on syntax.
The matching native Lean subprocess supplies production acceptance.

## Source and package identity

`scripts/stage_qlirgo_support.py` materializes the standalone Cargo source
from a caller-selected exact Qleisli commit. It copies the shared Rust source
bytes and bundled std without a second compiler source tree. It derives the
version and exact registry dependency constraints from the compiler manifest
and preserves all dependency pins when renaming the local package in the
lock. The package has one library target. It ships no CLI, kernel, compiler
build script or native library. Qleisli's root Rust tests exercise the shared
implementation with the repository's test fixtures.

The source record in the `.crate` contains the selected commit, tree and hash
inventory of the inputs. The verifier reconstructs those inputs directly
from Git and compares the whole Cargo archive, including the normalized
manifest and lock. The record becomes evidence only when bound to a reviewed
candidate and trusted qualification. Libraries and CLI packages follow their
separate publication approvals under [Qleisli #858](https://github.com/MGYamada/Qleisli/issues/858).

```bash
support_commit=$(git rev-parse HEAD)
support_work=$(mktemp -d)
python3 scripts/stage_qlirgo_support.py stage --commit "$support_commit" "$support_work/source"
cargo package --manifest-path "$support_work/source/Cargo.toml" --offline --locked
support_version=$(python3 -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["package"]["version"])' \
  "$support_work/source/Cargo.toml")
python3 scripts/stage_qlirgo_support.py verify --commit "$support_commit" \
  "$support_work/source/target/package/qleisli-tooling-$support_version.crate"
```

The pre-publication companion check uses this exact package as an isolated
local dependency in all four Cargo workspaces. The later registry gate
qualifies the published support bytes, the normalized qlirgo package and the
matching public Qleisli binary package. Those observations have distinct
identity and evidence requirements.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
