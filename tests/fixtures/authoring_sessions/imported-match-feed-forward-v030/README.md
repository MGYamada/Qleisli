# Imported enum match during parity feed-forward

The [first project](attempt-01/original/main.qli) is the exact source from
[#651](https://github.com/MGYamada/Qleisli/issues/651), including the
[separate enum module](attempt-01/original/named.qli) and [manifest](attempt-01/original/Qargo.toml).
Its [first local check](before-original.json) reproduced the native
`contract` rejection using the v0.3.0 CLI and verifier on macOS arm64.
The CLI and verifier SHA-256 hashes were
`bfbc5ac04e1744b6bb16638105b1f7a3085552a131fabd242cec52cec44b798a`
and `0fcb56ae4470941333bc6bb1b43579a1b48172771e3f60e1a4e51c6ef50b3cf1`.
The reviewed source checkout was `0f2fb6839b7176de641d3b078e9d2686d91b316a`.

The [same-module enum](attempt-01/same-module/main.qli) and
[Bit conditional](attempt-01/bit-conditional/main.qli) retained in the same session
both produced `100` with probability 1
([same-module result](before-same-module.json), [Bit result](before-bit-conditional.json)).
Their manifests and the retained enum module are in the corresponding
project directories. The native integration test in [algorithms.rs](../../../algorithms.rs) uses a
reduced source with measurement and one data owner. Its complete run checks the
first parser repair independently of the full parity example's work capacity.
The [session manifest](session.json) binds the original source bytes and historical observations.

The syntax reader formerly split the match at the conditional's first brace.
After the split moves to the final arm block, original source reconstruction
succeeds. The full parity command then stops at the existing exact-work limit.
A whole-module catalogue experiment reduced that work and ran the parity
case, but rejected already accepted programs whose unused declarations
referred to source rows absent from the checked artifact. That experiment was
discarded. The original parity case remains open.
