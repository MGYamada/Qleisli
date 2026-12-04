# The standard-library qrate

`stdlib` is a qrate now. Its [Qargo.toml](../Qlirgo.toml) follows qargo manifest
schema 2: name `std`, product version `0.3.0-beta`, Qleisli edition `"2026"`,
and separate `src`, `tests` and `docs` roots. All three directories are included
in the qrate. The language import namespace remains `std::`.

The [qrate and artifact Reference](../../docs/src/reference/packages-and-artifacts.md)
fixes the canonical toolchain/std version pair and artifact-authority boundary;
matching versions grant no semantic privilege or proof. The embedded-manifest
gate is implemented; complete qargo/resolved-pair binding remains unfinished.

The canonical bundled `std` has the same complete product version as its
official Qleisli distribution, including prerelease and build suffixes. Normal
programs receive it automatically; user qrates retain their own independent
versions. Select the corresponding Qleisli toolchain to select an older or newer
canonical `std`. Distribution coupling grants no semantic privilege.

The compiler checks the embedded manifest's `std` name and exact product version
alongside schema and edition in one parse, caching only that immutable packaging
result. Ordinary external-manifest and source/evidence checks remain fresh.
The [canonical-version Reference](../../docs/src/reference/stdlib.md#canonical-distribution-version)
explains the remaining qargo pairing/record, stale-content identity and
[#255](https://github.com/MGYamada/Qleisli/issues/255) edition-binding gaps.

The compiler embeds seven ordinary [source modules](../src). They comprise
`std::transform`, `std::reflection`, `std::measurement`, `std::gate`,
`std::structure`, `std::state` and `std::prelude`, with twenty-five public
definitions and four private helpers. Their edition manifest is
embedded in the distribution too. It reads no installed qargo executable to use
them. Their mathematical admission rules, exact contracts and path migration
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
The in-progress schema-2 qargo implementation accepts the manifest and captures
the ordinary sources with:

```sh
qlirgo check --manifest-path=stdlib/Qlirgo.toml
```

Qargo chooses its linked checker; record that tool identity separately from
this qrate's version and edition. A successful qlirgo check is ordinary source/IR
validation, not an algorithm proof or certification of all intended contracts.
The v0.3.1 [operator migration](../../docs/src/reference/stdlib.md#std-basis-migration)
removes the former `std::basis` module. The removal also clears the reserved
`basis.qli` path that blocked the standalone maintained-source lint. The
candidate companion qualification checks the resulting stdlib inventory.
[#324](https://github.com/MGYamada/Qleisli/issues/324)
QLT execution is still deferred. The [test-root note](../tests/README.md)
identifies the current regression checks.

Other Qleisli source trees currently use edition-only manifests and are not
qrates. The adopted direction is to migrate **all of them to qrate management**;
see the edition and migration contract.
