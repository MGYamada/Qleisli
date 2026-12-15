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
| 80,000 live wire owners | The bounded Raw regression preserves the complete program with 16, 64 and 256 live wires and rejects a repeated wire ID with `invalid_ir` at each count. | Keep the native work ceiling. Check history uniqueness and work growth at small sizes, retaining 80,000 owners for a controlled run. |
| 8,000 branches | A 129-branch chain reverses both inputs and rejects leaked or reused arm-local IDs. | Retain 8,000 branches as a controlled regression for the bounded scope and freshness check. |
| Evidence depth and expanded work | Bounded native checks distinguish dependency depth from malformed cycles and work exhaustion. The shared dependency test counts both calls and retains one receipt for the shared child. | Keep combined graph depth and one million expanded steps. Exercise the last passing and first failing counts independently. |
| Export capacity | The all-targets run checks terminal export width independently of Raw acceptance. The terminal gate-accounting regression reaches 4,096 gates through the shared OpenQASM and QIR profile, then checks the typed refusal and unchanged gate list on the first excess gate. | Retain the 4,097-gate and 13-qubit checks as a controlled export regression. |
| Long source sampling | Six one-qubit trajectories through 96 pairs match the recurrence and the seeded CLI results. | Keep project expansion bounded. Check source attribution separately from short trajectories and retain the 6,144-pair run. |
| Flat and compound identity | Both 256-gate forms preserve the closed outcome and expected execution charges. | Keep the native work ceiling. Check the different flat and compound charges independently of the 12,000-gate run. |
| Many shared-source receipts | The focused round trip and six CLI cases check exact bindings for up to 16 receipt pairs and a 20,000-byte comment. | Keep the shared budget. Check the exact aggregate boundary and one unit short, retaining the 300 KB variant separately. |
| Localized capacity diagnostics | Static capacity failures retain the original obligation span. A one-qubit contract with 256 Hadamard and phase pairs reports native exact-arithmetic exhaustion as a limit at its `apply_contract` call. | Check the actual declaration, the nested expansion and the exact arithmetic cause. Keep the original sizes in the controlled run. |
| 256 specializations with 100 KB of source | Eight native specializations retain their exact 32 KB source in one QIRF row. Adding an unrelated comment preserves the artifact bytes in QIRF1 and QIRF2. | Check project expansion below 256 specializations, independent of the one-snapshot and instance-count controls. |
| Distinct contract pairs and static providers | Eight static specializations, eight explicit contracts, and four of each retain distinct receipts and one original source row. QIRF1 and QIRF2 round trips preserve the deterministic outcome. | Check explicit, static and mixed calls separately for expansion, storage and binding. Keep the original loads in the controlled run. |
| 1,024 directly expanded TH pairs | The recurrence agrees through 1,024 static repetitions and with 16 and 192 directly expanded pairs. | Retain inline 1,024 as a controlled regression. Ordinary tests compare structural repetition with the independent recurrence. |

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

The [2026-12-12 controlled replay](#controlled-native-capacity-replay-2026-12-12-jst) measured all
eleven cases with individual maintainer permission. Three passed and eight
failed. Two of the failures used obsolete imports. The corrected runs reached
different capacity limits. The permission covered this investigation only.

The [disposition ledger](capacity-dispositions.json) records each historical
test with its exact ignore reason, its historical dimensions, the active
small-size tests that exist today and its remaining scope from the table above.
The v0.3.3 decision below keeps the original success criteria separate from
the bounded tests. A limit result never counts as recovered capacity.
[`scripts/check_native_capacity_dispositions.py`](../../../../scripts/check_native_capacity_dispositions.py)
checks the ledger against the test sources and this table.

## v0.3.3 capacity decision, 2026-12-15

The maintainer reviewed the following dispositions in #278 order. Keep the
60-second native deadline, 20,000,000 native work units, 1,000,000 project
expansion units and existing graph and function limits. Rows 1, 3, 5, 6, 7,
9 and 10 retain their original success assertions as controlled tests.
Their bounded replacements check the specific boundaries in the table above.
The large inputs have **not** regained their previous acceptance. Rows 2, 4
and 11 remain controlled comparisons. Row 8 requires a specific diagnostic.

The authorized baseline used clean `aba8c36426daae03d6c28e3832c0e60e7d1ee3ca`
on macOS 27.3 arm64, Rust 1.99.1 and Lean 4.35.0. The audited kernel SHA-256
was `c2c3c5fe99a1abcdbe6eb950000ae870795a5f3cc58ab541180d2a286aec6437`.
Each exact test ran separately in order, with stable source, test binary,
CLI and kernel hashes. Wall seconds exclude compilation. Darwin `wait4`
reports peak RSS in bytes. The first failure can preempt later assertions.

| Row | Seconds | Peak RSS | Original result before repairs |
| --- | ---: | ---: | --- |
| 1 | 60.324 | 205160448 | Failed at the native deadline. |
| 2 | 0.917 | 143343616 | Passed scope and freshness checks. |
| 3 | 0.604 | 43630592 | Failed during dependency construction, before expansion checks. |
| 4 | 1.221 | 59244544 | Passed both exporter checks. |
| 5 | 0.305 | 50053120 | Project expansion limit before sampling. |
| 6 | 1.519 | 61587456 | Native limit on the flat form before the compound comparison. |
| 7 | 3.047 | 409714688 | Matrix work exhausted at `main::main` on the padded source. |
| 8 | 0.307 | 49709056 | Expected `main::main`, observed `main::d0` before later checks. |
| 9 | 0.917 | 65650688 | Project expansion limit before the instance-count assertion. |
| 10 | 0.913 | 64487424 | Project expansion limit before all compositions could be checked. |
| 11 | 0.917 | 58261504 | Passed the inline recurrence. |

The Raw repair replaces repeated uniqueness and membership searches while
preserving the original predicate for every state (`Raw.Ownership.stateValid_eq`).
Small checks retain the charged growth for live wires and flat and compound
identities. Eight live wires and sixteen flat gates each pass at the measured
charge and fail one unit below it. The graph tests check depth separately
from two calls to a shared child at and above one million expanded steps.
Repeated receipt checks likewise require their full combined work even when
they share storage. Separate one-source tests exercise explicit, static and
mixed calls before the specialization limit.

The original row 8 expected the entry declaration. Complete checking exhausts
expansion **before** that declaration while checking `main::d9` and inlining
`main::d0`. Require the actual body span, both names and the nested request
site. The same test retains both structural repetitions and the exact
arithmetic refusal. A fresh decision is required even for shared source.

### Controlled replay

First run the active coverage, the bounded CLI replay and the frozen 799-pair
comparison. Only after separate permission for the named rows, select the
matching local checker with `QLEISLI_KERNEL`. From a clean checkout run
[the stress driver](../../../../scripts/run_native_capacity_stress.py) with
`--authorized-case N` once per permitted row, `--audited-kernel-sha256 HASH`
and `--record DIR` for a fresh directory outside the checkout. Monitor host
load during the run. The driver checks build freshness, repeats the kernel
audit, verifies the exact ignored test selection, and retains input hashes,
per-case logs, process status, CPU, elapsed time and peak RSS on Darwin or
Linux. A failed historical assertion makes the run fail. Review each log
before attributing a limit. An input change invalidates a run. No measurement
or disposition grants standing permission to repeat the stress tests.

## Controlled native capacity replay, 2026-12-12 JST

The maintainer authorized each of the eleven [#278](https://github.com/MGYamada/Qleisli/issues/278)
cases for this investigation. Three passed and eight failed. Each
[disposition](capacity-dispositions.json) was still pending on that date. Ordinary CI still
runs the bounded tests. These measurements grant no standing permission to
run the historical sizes or change a limit.

### Original tests on macOS

Source `63f970e79a1a6228ed50289dde9d6a6ecf4c1120` ran on macOS 27.2.1 arm64
with Rust 1.99.1 and Lean 4.35.0. The six Rust test targets were built once
with `cargo test --locked --offline --no-run`. Each test ran in a separate
process with `--ignored --exact NAME --nocapture --test-threads=1` after
checking that the filter selected just that test. The test sources,
executables, CLI and explicitly selected audited checker retained their
SHA-256 values across the run. Times include the child process and exclude
the build. Peak RSS is Darwin `wait4` maximum resident size in bytes.

| Ledger row and input | Seconds | Peak RSS | Outcome at the first failing assertion |
| --- | ---: | ---: | --- |
| 1. 80,000 live wires | 61.010 | 171360256 | Failed. Native checker timed out at the 60-second deadline. |
| 2. 8,000 branches | 18.885 | 144621568 | Passed the chain and scope checks. |
| 3. Evidence depth and doubling | 0.516 | 44204032 | Failed. Native function checking exceeded its bounded profile. |
| 4. 4,097 gates and 13 qubits | 1.922 | 59392000 | Passed. Both exporters returned the expected typed limits after acceptance. |
| 5. 6,144 TH pairs | 0.559 | 11894784 | Failed on the retired import `std::quantum::init0`. |
| 6. 12,000 Hadamards | 1.673 | 62128128 | Failed. Native `limit` on the flat form before sampling. |
| 7. 40 shared receipts | 0.010 | 10895360 | Failed on the same retired import before the first round trip. |
| 8. Diagnostic attribution | 0.547 | 50331648 | Failed. Expansion charged 999,999 units and requested 10 at `std::gate::t`. The assertion expects `main::main`. |
| 9. 256 specializations, 100 KB | 2.202 | 66158592 | Failed. Expansion at `main::main` used 999,851 units and requested 309 before adding unrelated comments. |
| 10. 256 explicit or mixed pairs | 2.043 | 65011712 | Failed. The all-explicit case used 999,908 expansion units and requested 282 at `main::main`. |
| 11. 1,024 inline TH pairs | 1.040 | 58753024 | Passed the independent recurrence and equivalence checks. |

The source expansion budget is 1,000,000 units. A timeout, an unexpected
refusal or a diagnostic mismatch counts as a failure. An early stop leaves
later assertions untested.

### Two source migrations

Rows 5 and 7 now resolve the recorded import migrations through
`common::current_source_text`. The bodies after the imports match the
historical sources byte for byte. The same CLI and checker produced the
following results with the corrected test executable.

- **5** failed after 1.108 s at 50,135,040 bytes peak RSS. Expansion used
  999,992 units and requested 10 at `std::gate::t` before the seeded shots.
- **7** failed after 5.629 s at 412,811,264 bytes peak RSS. Thirty spaces
  restore the 24,595-byte base after migration. With zero comment padding
  both QIRF round trips, CLI emission and verification passed. With 300,000
  padding characters, compilation reported an exhausted exact matrix work
  budget while checking `main::main`.

### Isolated checks on the same macOS checker

Temporary copies of the original test bodies isolated assertions masked by
earlier failures. These observations do not change the eleven test results.

- **3** completed through depth 15 and hit the native profile limit at 16.
  A separate doubling chain completed through 2^14 and hit the same limit
  while building 2^15. This leaves the independent expanded-step cap untested.
- **6** passed both execution budgets, draw counts and the closed result when
  the compound form ran alone.
- **8** passed the 300 and 1,000 repeat checks. The explicit 512-power
  contract reported a generic native function limit at the call. It lacked
  the expected exact arithmetic explanation.
- **9** hit expansion at `main::p63` with the unrelated comment. The
  257-specialization control also hit expansion before its expected diagnostic.
- **10** hit expansion at `std::gate::x` with mixed contracts and providers.

### Linux and bounded checks

[Run 48874376857](https://github.com/MGYamada/Qleisli/actions/runs/48874376857)
checked out the same source in a manual workflow at
`5e9ffde0a3610bb2124b42a0178c9b0d3c9e49a0`. It used the
[Linux development package](https://github.com/MGYamada/Qleisli/actions/runs/48866658172/artifacts/16565922925)
on Ubuntu 24.04 x86_64. Row 11 passed once per toolchain. GNU time recorded
1.11 s and 102,968 KiB on [Rust 1.85.0](https://github.com/MGYamada/Qleisli/actions/runs/48874376857/job/150299082654)
and 1.35 s and 102,224 KiB on [Rust 1.99.1](https://github.com/MGYamada/Qleisli/actions/runs/48874376857/job/150299082082).
The historical Linux timeout remains relevant to repeatability.

On macOS all 16 active checks in the ledger passed. All six bounded
trajectories and six receipt cases matched the reference. The frozen 799
decisions matched in the default, R₃ and R∞ replays. Each had 263 acceptances
and 536 refusals including one proposal-bound refusal. All 263 canonical
inclusion checks passed.

### SHA-256 identities

| Input | SHA-256 |
| --- | --- |
| macOS stress CLI | `f0f6b707a94e818bf9dd38d10b24f2de0b00ba1734d03246dfc2c19865781cc9` |
| macOS checker | `a67632ea67cb39849a99d13efad06f12ceb2de991192754738a1e5008c135999` |
| Original `native_raw` source | `a7fde843bea4c88b26837db5d66789864709204a303b2d0168af4d66a033ed1e` |
| Original `native_raw` executable | `7cd4de6519bdb839bb7526298b1dc204df5f9682df730cb533bef87db076daed` |
| Original `function_evidence` source | `487ef3fd64da765fbb182d4e64882bef58f7c3c035ec6c968a52ad1096a4a43e` |
| Original `function_evidence` executable | `4d17e0ada2bca57abdeb844ccf4baabb7033b40aab843b90bdc4626ce4d35f02` |
| Original `interop` source | `d5d643ee7cb07396eab861cb085328e9445a4ccd63799a4188081ada346c696c` |
| Original `interop` executable | `35b1cbbc5eaff4151b8fbdf57ced32426a85a92b2192c16d07d3062db18e5f1a` |
| Original `review_v020` source | `ab74837aebdc3a73bef011d7099af9f474927a99c830d82197531c8de463a138` |
| Original `review_v020` executable | `91805be024f0db3da4dc766446df4b686887226751468a9b94e2e57456c47f55` |
| Original `source_snapshots` source | `cc19ad1389bd3c2e14c084522164460eb1c17ec7007b2b278e8067b762629954` |
| Original `source_snapshots` executable | `623855272970a7e79306bdfca6f5f84cb74f357afc160bce66fe68f120278daf` |
| Original `review_v021` source | `f3bc3c023b7442346349c629206c8be4c4be1a65ddc941ee31ee834bd527ea92` |
| Original `review_v021` executable | `8cbc0190274ae8a6b13d14c2ab00d78de54cce484616e183141bcc5ad7768b69` |
| Corrected `review_v020` source | `38eefe6ec8d249174c78e875d2fc9e1c0de38e7b355fc3934c2468ff11c0a542` |
| Corrected `review_v020` executable | `1d359e7ccd97f720af93268f6db4e70f2cc7253f7fcfe029d7e7be964d8ee483` |
| Linux checker | `dd3bd69dc1cd3f747adb4ec008a10a5860851af745029f75290c1788e5ac78bd` |
| Linux `review_v021` executable, Rust 1.85.0 | `dc6f105b7fe32e176f2c0a8aebbc4216e85cb507c23db48d96029daadd91eabf` |
| Linux `review_v021` executable, Rust 1.99.1 | `e89cdabb5606ee79436dd8981c4db45b250dbc844ec4e3db0b74d20abe5ff6f4` |

Copyright 2026 Masahiko G. Yamada and Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
