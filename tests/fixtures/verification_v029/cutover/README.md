# Native-only production cutover validation

Recorded 2026-10-03 in the unpublished v0.2.9 working tree, under
[decision #276](https://github.com/MGYamada/Qleisli/issues/276). This is a fixture
validation record, not a replacement migration plan or a release declaration.

`src/verify.rs`, the root `verify`/`VerifiedProgram` API and `interchange::dual`
are removed. The former migration-plan document is deleted without an archive
copy. Native `Kernel` acceptance now covers raw/source/QIRF, CLI, Python/foreign,
function-evidence DAGs, encoded contracts, finite leaves and hierarchy adapters.
Only a fresh native decision constructs an accepted handle. Rust generates
bounded proposals and decodes the exact immutable accepted bytes for execution;
post-rejection matrix calculations only explain a failed decision.

Select the matching checker explicitly with `QLEISLI_KERNEL`, a CLI
`--lean-kernel=PATH`, or a Rust `Kernel`. The launcher supplies product version
0.2.9; malformed replies, version mismatch, failure, absence and capacity errors
cannot authorize execution. Cargo compilation/documentation requires no Lean.
The native runtime is Mathlib-free and pinned to Lean 4.30.0. A selected path is
deployment identification, not cryptographic executable attestation.

## Recorded checks

| Check | Observed result |
| --- | --- |
| [Original-input replay](replay/results.json) | 799 original pairs: 263 accepted, 536 rejected, no mismatches; one empty proposal rejected at the size boundary. Source/binary hashes are bound before and after replay. |
| [Source-generated handles](examples-handles.json) | All 14 example projects emitted intact QIRF and obtained native accepted handles, including the four multi-program evidence/source-table cases in #277. |
| [Example execution](examples-execution.json) | All 14 examples ran and sampled successfully; this record is a smoke check, not an independent probability proof. |
| Source regressions | Four `test_source_kernel.py` tests passed. The retained-evidence test checks all four #277 examples against their authored deterministic outcomes, including phase-bit order. Existing `qli_corpus`, `iterative_qpe` and operation/evidence tests retain independent semantic oracles. |
| [Public routes](public-paths.json) | 241 native/CLI checks, including 84 existing corpus clients of at most four qubits, malformed binding, missing checker and wrong version. Both selection mechanisms use the same native implementation. |
| [Python/foreign routes](interop.json) | All 10 tests passed with PyQIR installed, including QIR text/bitcode, all CLI actions, immutable output binding and failure envelopes. |
| Contracts/handles | Focused function, finite-leaf, encoded-contract, native-handle, source-binding and negative-equation tests passed. Compile-fail doctests reject unchecked execution and external implementation of the sealed simulation trait. |
| Rust suite | The broad run completed 72 targets: 574 passed, two old capacity expectations failed, 49 ignored. The failing `review_v020` target was then updated as described below and rerun: two passed, four explicitly ignored. This is not reported as a wholly passing broad command. |
| Build/lints/docs | Cargo check/build, Clippy with warnings denied, rustdoc with warnings denied and doctests passed. |
| Native proofs/policy | Fresh build, declaration audit, reductions and `leanchecker` replay of `QleisliKernel`/`Main` passed. The native audit covered 11,441 declarations; only `propext`, `Classical.choice`, `Quot.sound` occurred as axioms. |
| Schema/model maintenance | Both Lean packages rebuilt/audited; registry refreshed with three internal entries and zero externally enabled schemas. |
| [Native bundle](native-bundle.json) | Fresh macOS arm64 bundle, full native proof lane, source/binary hashes, licenses and relocation smoke passed. |
| [Installation](installation.json) | Offline Cargo package verification and fresh Cargo installation passed. Installed CLI plus relocated native checker passed Bell/QFT/negative ownership outside the checkout with an empty helper-tool PATH. |
| Inventory/policy | 232 constructor variants, 233 source snapshots, 36 groups and 20 public boundaries reviewed. Inventory, coverage, CI runner/profile, packaging/distribution and documentation unit checks passed. |

[Validation metadata](validation.json) and [logs](logs/) distinguish initial
failures from later focused successes. The initial broad run also encountered
transient checker replacement during rebuilding; it is retained as a failed
run and is not acceptance evidence. The final replay binds the final production
sources; other records retain their actual earlier executable identities.

## Capacity differences retained explicitly

The former Rust admission and work counters are not a promise that every large
program fits the native profile. Native JSON/combined program-evidence depth,
10,000,000 work units per decision, shared caller budgets and a 60-second
process deadline apply. Repeated fresh checks charge source transport again.
Large shared-source receipt tests exhausted work, and long gate/expansion tests
hit the process deadline before their former Rust-specific diagnostic.

Ten historical stress tests remain in source with explicit `ignore` reasons:
two raw scaling cases, one maximum evidence-chain case, one export-capacity
case, four v0.2.0 large-source/trajectory/expansion cases and two 256-receipt
cases. Their capacity and coverage recovery is tracked in
[#278](https://github.com/MGYamada/Qleisli/issues/278), targeted for v0.3.1.
Initial failures are retained in the logs; maximum-size reruns were
deferred under the small-system validation instruction. Small shared-receipt,
round-trip, source-binding and simulation tests remain active. This is a known
capacity/performance limitation, not a solved stress regression or a proof that
batching alone will fix every timeout. Process batching remains
[#274](https://github.com/MGYamada/Qleisli/issues/274); diagnostic differences
remain [#275](https://github.com/MGYamada/Qleisli/issues/275).

The complete clean-checkout native comparison lane, MSRV, other platform
bundles and full release distribution validation were not rerun here. Existing
CI jobs retain those gates. There is no tag, publication or release claim.
Full-profile Soundness, source/native compiler/decoder/runtime correspondence,
hierarchy semantic composition and independent specification review remain
open. External schemas remain disabled; old inputs, counterexamples and proof
components have not been discarded with the Rust verifier.

## v0.3.1 bounded trajectory follow-up

The [one-qubit CLI observations](../../verification_v031/native-capacity-trajectories.json)
compare six prefixes of the original doubling chain, from 3 to 96 applications
of `t(h(q))`. Both routes emitted identical QIRF, reported the same three seeded
shots with the same execution charges, and matched the probabilities from an
independent two-amplitude recurrence. The existing Rust test target exercises
the 96-pair case through `qleisli sample`. The original large trajectory remains
on [#278](https://github.com/MGYamada/Qleisli/issues/278).

The [shared-receipt observations](../../verification_v031/native-capacity-shared-receipts.json)
check 2, 8 and 16 distinct identity-contract pairs with and without a 20,000-byte
comment. Both routes emitted the same QIRF, verified it independently and
returned `false` with probability one. Each artifact retained one source
snapshot, and adding the comment increased each artifact by exactly 20,000
bytes. The original larger receipt cases remain on #278.

From a complete source checkout, run
[`scripts/replay_native_capacity.py`](../../../../scripts/replay_native_capacity.py)
with the paths to a matching `qleisli` and `qleisli-kernel` to replay both sets.

### Capacity coverage on the v0.3.1 base

On macOS arm64, the capacity changes at
`037abac824efb9ce5e1158177454c49777843ed1`, based on `175419b6`, passed
35 focused Rust tests with Rust 1.98.1. The Lean 4.30.0 checker built
from the same tree and passed its declaration audit. Its SHA-256 was
`798d4a8e54b500f6bc3e7cf5783e1149b40dd280ee629b7be6ab8d2286d7629c`.
The CLI replay matched all six trajectory rows and six receipt rows.
The frozen native replay matched all 799 pairs in each of `R_3` and
`R_infty` (263 acceptances and 536 refusals), plus all 263 inclusion checks.
The Rust test targets retained their six historical ignored cases.

### Earlier rehearsal on the combined v0.3.1 candidate

On macOS arm64, the local source at
`9b87b04a34e3128ac43999a2fc79aa27ccf440d0` passed 34 focused Rust tests with
Rust 1.99.1 and the audited Lean 4.35.0 checker. The checker SHA-256 was
`df90c77dd1988a323eabddcecc170361df777231e862f50c49282d8b719d1f01`.
The CLI replay matched all six trajectory rows and six receipt rows.
The frozen native replay matched all 799 pairs in each of `R_3` and `R_infty`,
with 263 acceptances and 536 refusals in each domain. All 263 canonical
inclusion checks passed.

### v0.3.2 integrated capacity replay

The integrated tree merged by [PR #1010](https://github.com/MGYamada/Qleisli/pull/1010)
at `ce64c0f10c104d67d873fa525567f29e841f0925` was replayed on macOS
arm64 with Rust 1.99.1 and an audited Lean 4.35.0 checker. The local replay
ran at the identical tree on `6cb1444c0c4ab35a13f15cecfef477b8be453d3f`.
The checker SHA-256 was
`dca1e1ee645683680292381bb3f08b0fb42aee187c1f1d333ad90f4a1815157d`.
Both `R_3` and `R_infty` matched the frozen decisions on all 799 pairs,
with 263 acceptances and 536 refusals per profile. Each profile had one
proposal-bound refusal and zero infrastructure failures. All 263 canonical
inclusion checks passed.

The same checker passed the Rust tests for shared checked dependencies and
for a native arithmetic limit attributed to the contract call. The Lean
tests for one-qubit QIRF graphs accept a 15-row evidence chain and report
`limit` at 16 and 17 rows. They also check cycle rejection, work exhaustion
and an over-limit component reached by complete graph traversal.

| Historical case | Checked coverage | Remaining scope for #278 |
| --- | --- | --- |
| 80,000 live wire owners | The bounded Raw regression preserves the complete program with 16, 64 and 256 live wires and rejects a repeated wire ID with `invalid_ir` at each count. | Isolate the 60-second timeout before attributing it to duplicate checks. |
| 8,000 branches | A 129-branch chain reverses both inputs and rejects leaked or reused arm-local IDs. | Review repeatability and the cost of automated coverage for 8,000 branches. |
| Evidence depth and expanded work | Bounded native checks distinguish dependency depth from malformed cycles and work exhaustion. The shared dependency test counts both calls and retains one receipt for the shared child. | Review the combined graph limit against both historical success bounds. |
| Export capacity | The all-targets run checks terminal export width independently of Raw acceptance. The terminal gate-accounting regression reaches 4,096 gates through the shared OpenQASM and QIR profile, then checks the typed refusal and unchanged gate list on the first excess gate. | Review restoring the two passing exporter checks to automation. |
| Long source sampling | Six one-qubit trajectories through 96 pairs match the recurrence and the seeded CLI results. | Isolate expansion work before qualifying the 6,144-pair sampling run. |
| Flat and compound identity | Both 256-gate forms preserve the closed outcome and expected execution charges. | Isolate the flat-form native refusal and retain both execution checks. |
| Many shared-source receipts | The focused round trip and six CLI cases check exact bindings for up to 16 receipt pairs and a 20,000-byte comment. | Isolate the extra matrix work from the 300 KB comment. |
| Localized capacity diagnostics | Static capacity failures retain the original obligation span. A one-qubit contract with 256 Hadamard and phase pairs reports native exact-arithmetic exhaustion as a limit at its `apply_contract` call. | Resolve expansion attribution and the exact arithmetic diagnostic. |
| 256 specializations with 100 KB of source | Eight native specializations retain their exact 32 KB source in one QIRF row. Adding an unrelated comment preserves the artifact bytes in QIRF1 and QIRF2. | Separate expansion work from the 256-specialization boundary. |
| Distinct contract pairs and static providers | Eight static specializations, eight explicit contracts, and four of each retain distinct receipts and one original source row. QIRF1 and QIRF2 round trips preserve the deterministic outcome. | Isolate expansion work in both explicit and mixed provider programs. |
| 1,024 directly expanded TH pairs | The recurrence agrees through 1,024 static repetitions and with 16 and 192 directly expanded pairs. | Review repeated Linux coverage after the two passing toolchains. |

### v0.3.2 status of the historical cases

The 2026-10-03 record above counts ten cases and targets v0.3.1.
[#278](https://github.com/MGYamada/Qleisli/issues/278) now tracks eleven cases
for v0.3.2. The eleventh is
`tests/review_v021.rs::large_inline_th_repetition_matches_the_same_independent_recurrence`,
which `b0fedc6bf3eb3723eec26e4e9e99e12ec6e059a8` moved out of the active test
after it timed out on Linux CI. The test that the issue lists as
`distinct_contract_pairs_and_static_providers_share_one_project_snapshot` was
renamed `distinct_contract_pairs_and_static_providers_share_original_source_rows`
in `145fc6edbc18bd5f7134e4c20d075ee3d4ff5ec8`. All eleven tests remain
unconditionally ignored, and each ignore reason cites #278.

The 10,000,000 work units per decision above are the v0.2.9 native limit.
`f6696cd05fd41f0a660bc4d687cb61ac160e1e44` (#461) set both the native
`QleisliKernel.exactWorkLimit` and the Rust `DEFAULT_EXACT_WORK` to 20,000,000.
When process batching ([#274](https://github.com/MGYamada/Qleisli/issues/274))
closed on 2026-12-05, no historical rerun under that limit had been recorded.

The [2026-12-12 controlled replay](capacity-replay-20261212.md) measured all
eleven cases with individual maintainer permission. Three passed and eight
failed. Two of the failures used obsolete imports. The corrected runs reached
different capacity limits. The permission covered this investigation only.

The [disposition ledger](capacity-dispositions.json) records each historical
test with its exact ignore reason, its historical dimensions, the active
small-size tests that exist today and its remaining scope from the table above.
Every disposition is pending a maintainer decision. The ledger does not claim
that the small tests are equivalent to the historical cases.
[`scripts/check_native_capacity_dispositions.py`](../../../../scripts/check_native_capacity_dispositions.py)
checks the ledger against the test sources and this table.

Copyright 2026 Masahiko G. Yamada. SPDX-License-Identifier: Apache-2.0.
