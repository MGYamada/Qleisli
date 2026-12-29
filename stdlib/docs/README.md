# The standard-library qrate

[Qlirgo.toml](../Qlirgo.toml) declares the `std` qrate with manifest schema 2,
Qleisli edition `"2026"` and separate `src`, `tests` and `docs` roots.
The language import namespace is `std::`.

The [qrate and artifact Reference](../../docs/src/reference/packages-and-artifacts.md)
defines how the toolchain and `std` versions must match. The compiler checks
the embedded manifest. Binding the resolved pair in qlirgo remains unfinished.

The canonical bundled `std` has the same complete product version as its
official Qleisli distribution, including prerelease and build suffixes. Normal
programs receive it automatically; user qrates retain their own independent
versions. Select the corresponding Qleisli toolchain to select an older or newer
canonical `std`. Distribution coupling grants no semantic privilege.

The compiler checks the embedded manifest's `std` name and exact product version
alongside schema and edition in one parse, caching only that immutable packaging
result. Ordinary external-manifest and source/evidence checks remain fresh.
The [canonical-version Reference](../../docs/src/reference/stdlib.md#canonical-distribution-version)
explains the remaining work on pairing records, stale content and
[edition binding](https://github.com/MGYamada/Qleisli/issues/255).

The compiler embeds eight ordinary [source modules](../src). They comprise
`std::transform`, `std::reflection`, `std::measurement`, `std::gate`,
`std::structure`, `std::state`, `std::classical` and `std::prelude`, with
twenty-nine public definitions. The compiler embeds their edition manifest
and can load them without an installed `qlirgo` executable.
Their mathematical admission rules, exact contracts and path migration
are specified by the [stdlib Reference](../../docs/src/reference/stdlib.md);
contribution and evidence requirements remain in [STDLIB.md](../../STDLIB.md).
Bare language primitives require no import; lexical bindings and ordinary
declarations/imports take priority, even after a moved/wrong-category or failed
check. Only genuinely unbound names select a primitive. Retired foundation
imports have no aliases or prelude. `std::state::{init0,reset}` and
`std::structure::{empty,consume_empty}` are ordinary source definitions with
explicit effects, full type/owner trees and arbitrary-reference contracts.
Concrete emitter support and native acceptance remain separate.

The retired `std::routines`, `std::transforms` and fixed `std::arithmetic`
exports have no compatibility aliases. Useful A001–A003 arithmetic circuits
remain local to [the order-finding example](../../examples/order_finding/arithmetic.qli).
Future parameterized arithmetic and factorization names are reserved meanings,
not available APIs. In v0.3.1, [`std::transform::qft[n]`](../../docs/src/reference/stdlib.md#stdtransform)
is the canonical sized Fourier transform. `std::transform::{qft2,qft3}`
delegate to it and retain their existing tuple signatures and exact contracts.

To check the source using this checkout:

```sh
cargo run --bin qleisli -- check examples/bell
```

This checks every bundled library declaration, including private/unused bodies,
as well as the Bell client. Ordinary source judgment, concrete eligibility and
fresh native acceptance remain separate; namespace placement grants no trust.

qlirgo 0.3.5 reserves the qrate name `std` for the bundled standard
library. To check the canonical library sources directly, run this
command from the Qleisli repository root with the matching native checker.

```sh
qleisli check stdlib --qrate
```

Record the checker identity separately from the qrate's version and
edition. A successful `qleisli check` validates the source
and IR. The mathematical contracts require separate evidence.
The v0.3.1 [operator migration](../../docs/src/reference/stdlib.md#std-basis-migration)
removes the former `std::basis` module. The removal also clears the reserved
`basis.qli` path that blocked the standalone maintained-source lint. The
candidate companion qualification checks the resulting stdlib inventory.
[#324](https://github.com/MGYamada/Qleisli/issues/324)

Run `qleisli test stdlib --qrate` from the repository root to check the
[QLT suite](../tests/README.md) against independent permutation and
Fourier references.

Other Qleisli source trees currently use edition-only manifests and are not
qrates. The adopted direction is to migrate **all of them to qrate management**;
see the edition and migration contract.
