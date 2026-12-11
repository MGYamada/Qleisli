# Controlled native capacity replay, 2026-12-12 JST

The maintainer authorized each of the eleven [#278](https://github.com/MGYamada/Qleisli/issues/278)
cases for this investigation. Three passed and eight failed. Each
[disposition](capacity-dispositions.json) remains pending. Ordinary CI still
runs the bounded tests. These measurements grant no standing permission to
run the historical sizes or change a limit.

## Original tests on macOS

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

## Two source migrations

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

## Isolated checks on the same macOS checker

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

## Linux and bounded checks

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

## SHA-256 identities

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

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
