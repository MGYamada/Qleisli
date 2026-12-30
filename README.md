<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/lockup/qleisli-horizontal-reverse.svg">
    <img alt="Qleisli" src="assets/lockup/qleisli-horizontal.svg" width="360">
  </picture>
</h1>

**Qleisli — Writable as Rust, Curious as Julia, Rigorous as Haskell, Verifiable in Lean.**

Qleisli and its tools (qlirgo, qlilint, qlifmt, qlidoc, qleisliup, and qleisliup-init) are independent projects and are not affiliated with, endorsed by, or sponsored by the Rust Project or the Rust Foundation.

Rust and Cargo are trademarks of the Rust Foundation.

Qleisli is an experimental language for structured quantum algorithms, with
linear quantum ownership, explicit measurement effects and exact semantic
contracts. Its Rust frontend produces IR checked independently by a native
Lean verifier. Human-written and AI-generated programs use the same checks.
Qleisli is [pronounced exactly like Kleisli](docs/src/reference/project-identity.md).

**[Latest stable release](https://github.com/MGYamada/Qleisli/releases/latest).**

Follow the [installation guide](docs/src/learn/install.md) to install the
versioned `qleisli` CLI and select its matching native checker. Then try
the Bell-pair example below or [measure your first qubit](docs/src/learn/first-qubit.md).

[`qleisli` 0.3.1](https://crates.io/crates/qleisli/0.3.1) is the final CLI
release on crates.io. Previously published versions remain available. Starting
with v0.3.2, download the CLI and its matching native checker together from
[GitHub Releases](https://github.com/MGYamada/Qleisli/releases/latest).
Follow the [installation and verification guide](docs/src/learn/install.md#releases-after-v031)
for the selected release. The [`qleisli-tooling` Rust library](https://crates.io/crates/qleisli-tooling)
continues to be published on crates.io.

**Development version: 0.3.5**.

## Reporting issues

We closed GitHub Issues to new reports solely to prevent AI tools from automatically filing issues in bulk.
Please report problems in [GitHub Discussions](https://github.com/MGYamada/Qleisli/discussions).

## Edition

**Qleisli language edition: `"2026"`.** An edition identifies the constitutional
regime, independently of syntax and compiler version. Each source tree declares
its edition explicitly in a schema-2 `Qlirgo.toml`; the repository root has none.
The [Constitution](CONSTITUTION.md) and [governance](GOVERNANCE.md) define that
regime. General Soundness, Physical Realizability and quantitative Resource
Safety remain proof goals; passing checks does not complete them.

## Example

Save this Bell-pair program as `bell/main.qli`:

<!-- quickstart:bell -->
```qli
observe fn main() -> (Bit, Bit) {
    let (a, b) = cnot(h(init0()), init0());
    (measure_z(a), measure_z(b))
}
```
<!-- /quickstart:bell -->

Declare the source tree's edition in `bell/Qlirgo.toml`:

<!-- quickstart:manifest -->
```toml
schema-version = 2

[qrate]
edition = "2026"
```
<!-- /quickstart:manifest -->

With the CLI and native checker configured:

```sh
qleisli check bell
qleisli run bell
qleisli sample bell --shots=8 --seed=0
```

The reference simulation returns `00` and `11` with probabilities approximately
0.5 each. These are simulated results. Measurement consumes its quantum owner;
reusing that owner is rejected. The standard library is embedded.

## Testing and profiling in development builds

With the matching native checker selected, run the
[exact suite](tests/fixtures/authoring_sessions/analysis-v033/first-source/tests/echo.qlt),
[simulated protocols](tests/fixtures/authoring_sessions/analysis-v033/simulation/tests/protocols.qlt)
and a compact circuit profile from this checkout.

```sh
cases=tests/fixtures/authoring_sessions/analysis-v033
cargo run --locked --bin qleisli -- test "$cases/first-source"
cargo run --locked --bin qleisli -- test "$cases/simulation"
cargo run --locked --bin qleisli -- profile "$cases/first-source" --entry=main::shared
```

Try the [shared cost and proof examples](tests/fixtures/authoring_sessions/analysis-v036/README.md)
to run a documentation test, compare the cost of routing on a line and
locate an exact phase mismatch.

The [standalone commands](qdb/PLAN.md#development-cargo-environments)
`qlt`, `qcp` and `qdb` run the same [bounded profiles](docs/src/reference/packages-and-artifacts.md#development-commands).
The [command support matrix](docs/src/reference/command-support.md) compares
the same programs across project, named, test, profiling and documentation commands.
QPTL provides [exact Lean circuit equations](qptl/README.md#ordered-finite-circuit-equations).

## Experimental adapters

**The OpenQASM 3, QIR and LLQ 1 adapters are experimental test features. They are not
suitable for real quantum hardware. Their use on real hardware is not recommended.**

OpenQASM 3 and QIR support bounded import/export and reference-simulation
tests. The [LLQ 1 exporter](docs/src/learn/tools.md#export-a-qirf-file-to-llvqm)
writes checked finite QIRF as Lean source for LLVQM. Successful
format checking or native verification does not establish device compatibility
or physical correctness.

## Documentation and development

- [Book introduction](docs/src/introduction.md), [first qubit tutorial](docs/src/learn/first-qubit.md) and [Book contents](docs/src/SUMMARY.md)
- [Language Reference](docs/src/reference/source-text.md) and [Rust API documentation](https://docs.rs/qleisli)
- [Examples](examples/) and [roadmap](ROADMAP.md)
- [Trust boundary](TRUSTBOUNDARY.md) and [constitutional CI](CONSTITUTIONALCI.md)
- [Contributing](CONTRIBUTING.md), [working guidelines](AGENTS.md) and [changelog](CHANGELOG.md)

## License

Copyright 2026 Qleisli Project Contributors. First-party code and documentation
use [Apache-2.0](LICENSE), unless individually stated otherwise. See [NOTICE](NOTICE).
Third-party material retains its own licenses and notices; independently authored
Qleisli programs do not inherit this license automatically.
