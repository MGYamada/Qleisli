# Qleisli v0.3.1 crates.io payload

The final published CLI crate has **9,998,837 bytes** and SHA-256
`29781f66a655960a6191a212b560dfef2faa0cdae41c7903aaa8e87c7aad5004`.
The checksum in the crates.io index matched the archive downloaded directly
from crates.io on 2026-12-07. The archive's Cargo VCS record identifies commit
`e36e64bee474b5bef58b7bb258778b3c89c5a2c9`, the `v0.3.1` tag.
[Index](https://index.crates.io/ql/ei/qleisli)
[Archive](https://static.crates.io/crates/qleisli/qleisli-0.3.1.crate)
[Release](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.1)

From a clean checkout of that tag, Rust and Cargo 1.99.1 generated the exact
[Cargo package list](cargo-package-list.txt). It matches all 14,235 archive
entries in order. The list's SHA-256 is
`b5366431398535d55ee351b201ee3180e64eb07d90fc6077f5fd150ac8423dd1`.
`cargo package --locked --offline` on Apple Silicon produced a byte-identical
archive and passed Cargo's verification build from the extracted package.
Use an `audit_output` directory outside the tag checkout when replaying.

```sh
rustup run 1.99.1 cargo package --list --locked --offline > "$audit_output/cargo-package-list.txt"
CARGO_TARGET_DIR="$audit_output/target" rustup run 1.99.1 cargo package --locked --offline
```

The archive has 47,391,774 bytes of file content before compression. Selected
groups illustrate the tag's package scope.

| Group | Files | Uncompressed bytes |
| --- | ---: | ---: |
| Rust implementation (`src/`) | 296 | 5,486,563 |
| Bundled standard library (`stdlib/`) | 10 | 16,586 |
| Native verifier source (`lean-kernel/`) | 734 | 7,339,999 |
| Proof workspaces (`lean/`, `qptl/`) | 444 | 7,205,074 |
| Tests and their inputs (`tests/`) | 11,257 | 17,025,144 |
| Corpus and attribution (`corpus/`) | 1,029 | 2,992,983 |
| Documentation (`docs/`) | 54 | 1,280,479 |
| Retained release records (`release/`) | 6 | 31,248 |

Documentation includes four SVG diagrams. The package includes 11,114 files
under `tests/fixtures/`, including 20 JSON inputs and maps. The tag's explicit
Cargo exclusions leave the GitHub workflows, draft logo assets, corpus
migration studies and excluded historical records in the repository source
archive. The crate retains Cargo's generated manifests and VCS metadata,
licenses and notices, and the documented native checker sources. The Lean
verifier remains a separate executable selected by the CLI.

### Reading the historical review

The final registry archive includes `release/stable-acceptance-review.md`.
Four relative links in that document require files outside the crate.
Read the [review in the complete tagged source](https://github.com/MGYamada/Qleisli/blob/e36e64bee474b5bef58b7bb258778b3c89c5a2c9/release/stable-acceptance-review.md)
to follow its links to the [CI workflow](https://github.com/MGYamada/Qleisli/blob/e36e64bee474b5bef58b7bb258778b3c89c5a2c9/.github/workflows/ci.yml),
[beta companion evidence](https://github.com/MGYamada/Qleisli/blob/e36e64bee474b5bef58b7bb258778b3c89c5a2c9/release/beta-companion-evidence.md),
[stable baseline](https://github.com/MGYamada/Qleisli/blob/e36e64bee474b5bef58b7bb258778b3c89c5a2c9/release/stable-baseline-acceptance.json)
and [v0.3.0 audit](https://github.com/MGYamada/Qleisli/blob/e36e64bee474b5bef58b7bb258778b3c89c5a2c9/release/v0.3.0-evidence/README.md).

The published archive and its file list remain unchanged. The current
manifest excludes the historical review alongside its indices and disables
publication of the CLI crate. CI still checks the developer inventory with
`cargo package --locked --list`. Full packaging of the root CLI requires
unpublished GMP path dependencies as of v0.3.2. The separate qlirgo support
library and the signed binary cutover have their own qualification and approvals.
[#300](https://github.com/MGYamada/Qleisli/issues/300)
[#858](https://github.com/MGYamada/Qleisli/issues/858)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
