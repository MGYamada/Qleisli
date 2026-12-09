# Qleisli

**Qleisli — Writable as Rust, Curious as Julia, Rigorous as Haskell, Verifiable in Lean.**

Qleisli and its tools (qlirgo, qlilint, qlifmt, qlidoc, qleisliup, and qleisliup-init) are independent projects and are not affiliated with, endorsed by, or sponsored by the Rust Project or the Rust Foundation.

Rust and Cargo are trademarks of the Rust Foundation.

Qleisli is an experimental quantum programming language with linear quantum
ownership, explicit measurement effects and exact semantic contracts. A Rust
frontend and independent native Lean verifier support small reference simulations.

Package version: **0.3.2**.
Package, executable and Rust library name: **`qleisli`**.

This Cargo package is built from a Qleisli source checkout. It is not
published to crates.io, so `cargo install qleisli` cannot select this
version. Version 0.3.1 is the last `qleisli` release on crates.io. Official
releases after 0.3.1 are distributed as prebuilt packages on GitHub
Releases, which Cargo does not install.

To install the released v0.3.1 tools, follow the
[v0.3.1 installation guide](https://mgyamada.github.io/Qleisli/v0.3.1/learn/install.html#install-v031).
On Linux x86_64 with glibc, install `qleisli` 0.3.1 with Cargo and select the
matching v0.3.1 checker from the release archive. On Apple Silicon and
Intel Mac, build both tools from the v0.3.1 source tag.

## Edition

**Qleisli language edition: `"2026"`.** Edition identifies the constitutional
regime, independently of syntax, compiler version and Rust's implementation
edition. Every source tree requires an explicit schema-2 `Qlirgo.toml`.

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

With an already configured compatible compiler and native verifier:

```sh
qleisli check bell
qleisli run bell
qleisli sample bell --shots=8 --seed=0
```

The reference simulation returns `00` and `11` with probabilities approximately
0.5 each. These are simulated results. Measurement consumes its quantum owner;
reusing that owner is rejected. The standard library is embedded.

## Experimental adapters

**The OpenQASM 3 / QIR adapters are experimental test features. They are not
suitable for real quantum hardware. Their use on real hardware is not recommended.**

They support bounded import/export and reference-simulation tests. Successful
format checking or native verification does not establish device compatibility
or physical correctness.

## Documentation and proof scope

General Soundness, Physical Realizability and quantitative Resource Safety
remain proof goals. Successful checking is not proof of algorithm correctness
or hardware behavior.

- [Writing functions and modules](https://github.com/MGYamada/Qleisli/blob/v0.3.2/docs/src/learn/functions-and-modules.md)
- [Trust boundary](https://github.com/MGYamada/Qleisli/blob/v0.3.2/TRUSTBOUNDARY.md)
- [API documentation](https://docs.rs/qleisli) and [source repository](https://github.com/MGYamada/Qleisli)

## License

Copyright 2026 Qleisli Project Contributors. First-party code and documentation
are Apache-2.0 unless individually stated otherwise; see the packaged `LICENSE`
and `NOTICE`. Third-party material retains its own licenses and notices.
