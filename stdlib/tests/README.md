# Standard-library QLT tests

From the repository root, run either command with a matching Qleisli toolchain.

```sh
qleisli test stdlib --qrate
qlt stdlib --qrate
```

For a source build, set `QLEISLI_KERNEL` to the matching native checker and
run `cargo run --bin qleisli -- test stdlib --qrate`. The `--qrate` flag reads
[Qlirgo.toml](../Qlirgo.toml), resolves `qli::` imports from [src](../src)
and discovers `.qlt` files here. The `qlirgo test` command in qlirgo 0.3.4
reports an unavailable QLT backend.

- [gate](gate.qlt) and [prelude](prelude.qlt) check X through its definition
  and its public re-export. Both basis states must flip with coefficient +1.
- [structure](structure.qlt) checks pair reversal and each exchange of two
  axes in a three-bit register. Axis zero has weight one.
- [transform](transform.qlt) checks the full positive-phase Fourier matrix
  for one to three bits and both fixed tuple adapters, including output order.

These [exact comparisons](../../docs/src/reference/packages-and-artifacts.md#qlt-discovery-and-first-assertion)
cover the listed finite instances. The [CLI integration test](../../tests/analysis_cli.rs)
runs this suite when the native checker is enabled. The Rust tests for
[static operations](../../tests/static_operations.rs) and [algorithms](../../tests/algorithms.rs)
also exercise multi-input gates and measurements. See the
[stdlib Reference](../../docs/src/reference/stdlib.md) for the contracts
and separate proof obligations.
