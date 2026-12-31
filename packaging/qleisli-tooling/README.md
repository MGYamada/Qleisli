# Qleisli tooling library

`qleisli-tooling` is the linked Rust support library for qlirgo, qlilint,
qlifmt and qlidoc. It provides the Qleisli AST, lexer and parser, documented
syntax, checked frontend and project loading, bundled standard library, and
the native checker adapter used by qlirgo and qlilint. The `qrate_graph`
module checks immutable local dependencies with that same frontend and
native checker. It never reads dependency paths. Qlirgo doctests also
use the accepted-program types and reference simulator, including exact-zero
classification. Formatting and documentation generation operate on syntax.
The matching native Lean subprocess supplies production acceptance.
The shared sparse finite matrix codec uses bounded decimal arithmetic in
Rust. Its version 2 requests require a checker built for that wire profile.
The support crate builds without GMP or MPFR.

## Source and package identity

`scripts/stage_qlirgo_support.py` materializes the standalone Cargo source
from a caller-selected exact Qleisli commit. It copies the shared Rust source
bytes and bundled std without a second compiler source tree. It derives the
version and exact registry dependency constraints from the compiler manifest
and preserves all dependency pins when renaming the local package in the
lock. The package has one library target. It ships no CLI, kernel, compiler
build script or native library. The compiler's Rust tests select GMP.
In local `rust` and `full` validation, `scripts/check_tooling_phase.py`
stages the support sources from the exact commit and explicitly selects
the library test harness. It requires the GMP-free structural phase conversion
test to run and pass, including its zero wide-work charge. The test uses
the shared amplitude conversion as a reference. It checks argument handling
and accounting. Repository fixture files are available for compilation in
this temporary tree only.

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
local dependency in all four Cargo workspaces. It checks Cargo's actual
resolved package and alias, and runs the locked suites offline against an
explicit matching native checker. A copy of the qlirgo source receives the
temporary local link. Each workspace preserves its other lock entries and
records the input and linked lock digests. The historical v0.3.1 route rehearses
the dependency transition with existing source. From v0.3.2 through v0.3.6
the companion checkout must pin `qleisli-tooling` at the matching version.

For v0.3.5 and v0.3.6, use the unpublished source companion selected in the candidate's
[pairing file](../../.github/ci/qleisli-companion.toml). Set `companion_commit`
below to that exact commit if the local checkout has moved. The root and all
three engine packages must declare `publish = false` and use the exact support
dependency. The local link must preserve the four original lockfiles byte
for byte, including rustix 1.1.6 and libc 0.2.191. The local check refuses
a different companion or lock before running Cargo. Staging the library
itself requires no companion checkout.

```bash
companion_commit=$(git -C ../qlirgo rev-parse HEAD)
python3 scripts/check_qlirgo_support.py --commit "$support_commit" \
  --companion-root ../qlirgo --companion-commit "$companion_commit" \
  --crate "$support_work/source/target/package/qleisli-tooling-$support_version.crate" \
  --kernel lean-kernel/.lake/build/bin/qleisli-kernel --work "$support_work/companion-check"
```

The resulting receipt describes this local source-linked check. The hosted
ordinary CI gate additionally binds the same-run audited checker and stdlib.
The later registry gate qualifies the published support bytes, the normalized
qlirgo package and the matching public Qleisli binary package.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
