# First checked analysis subjects

The [first source](first-source/main.qli) contains an exported Hadamard pair.
The [desired test](first-source/tests/identity.qlt) uses the identity
permutation as its independent reference. [First observations](first-observations.json)
preserve their hashes and the original CLI results. The ordinary selected
source check passed. The draft `test` command returned the usage diagnostic.

The [prototype tests](../../../analysis_prototypes.rs) run through the ordinary
compiler and matching native checker, then apply the draft analysis APIs:

| Case | Expected result |
| --- | --- |
| Two Hadamards compared with the identity permutation | QLT passes. |
| Same body compared with the bit-flip permutation | QLT reports actual 1 and expected 0 at output row 0, input column 0. |
| Body changed to X; Z; X; Z under the same entry name | Both APIs reject the stale identity. On the fresh subject, QLT reports actual −1 and expected 1. |
| A comment added to the original body | The artifact digest stays equal. The source digest changes and QCP rejects the stale identity. |
| Closed Nat argument changed without changing the Raw payload | The instance digest changes and QCP rejects the stale identity. |
| Two Hadamards on one wire | QCP reports two operations, width one, depth two and an unavailable target T count. |
| One Hadamard on each of two split wires | QCP reports two operations, width two and depth one. |

Run the checked prototype tests from the repository root with the matching
native checker already selected in `QLEISLI_KERNEL`:

```sh
cargo test --locked --test analysis_prototypes
```

The [draft protocol](../../../../docs/src/reference/packages-and-artifacts.md#v032-analysis-prototypes)
defines both work meters. The [Lean model](../../../../qptl/QPTL/OrderedCircuit.lean)
and its [regressions](../../../../qptl/QPTLTests/OrderedCircuit.lean) establish
their finite equations independently of this Rust prototype.

The four native-gated prototype tests passed with Rust 1.99.1 and 1.85.0.
The QPTL build, proof tests and declaration audit passed with the locked
Lean and Mathlib 4.35.0 package revisions.
