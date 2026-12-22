# Local CUDA-Q observations

**Experimental, outside the trust boundary.** Remove with the simulator
when [#1313](https://github.com/MGYamada/Qleisli/issues/1313) qualifies.
These checks establish neither compatibility nor a release qualification.

Measured on 2026-12-23 JST during v0.3.5 development. The Qleisli source
base was [1556a75e7](https://github.com/MGYamada/Qleisli/commit/1556a75e71476c0d3a5c33c74fd76c959cc9b160)
with version metadata still at 0.3.4. The CLI and native kernel were
rebuilt from this checkout. The pre-existing local checker returned a
malformed response before that rebuild. No language or checker changes
were made. The CLI checked each emitted file again through `interop check`.

- Apple Silicon, macOS 27.3.1, Python 3.12.16, CUDA-Q 0.17.0.
- CPU simulators `stim` and `qpp-cpu` (QPP). NVIDIA GPU execution remains
  untested. A request for `nvidia` exited 1 with no stdout on this host.
- CLI SHA-256 `7a3034002b7497b07e2551034b809fa9f8bc702169946ac8ffcac24a87669be2`.
- Kernel SHA-256 `186246f27401e4a8af7b0bb8ddba5f9ccb747ddbcabea27d99441b9a1b68ecd3`.

## Simultaneous width

The [width log](widths.jsonl) records the first search with
`qualify.py --target stim --search-to 10000`. All three runs used the
same GHZ(100) file and 2,048 shots each. For copy index i starting at zero,
the register interval was [100i, 100i + 100). Preparation used 1 H and 99
CNOTs per copy. The kernel measured the combined register after all copies
had been prepared. Each key had the full width and every 100-bit block
was constant.

| Allocated qubits | Copies | Gates before readout | All-one shots per block | Differing shots per pair |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 1 | 100 | 1,049 | No pairs |
| 1,000 | 10 | 1,000 | 964–1,050 | 982–1,060 across 45 pairs |
| 10,000 | 100 | 10,000 | 973–1,085 | 943–1,101 across 4,950 pairs |

Every rate differed from 0.5 by less than 0.10. The 10,000-qubit run
recorded a cumulative Python process peak RSS of 508,329,984 bytes.
Elapsed times include host work and may include compilation. Child
checker memory is excluded. A separate three-shot CLI run with
`--include-shots` returned three 10,000-bit strings that reproduced its
counts exactly. This is a test of independent blocks.

## Single emitted circuit

The widest successful single GHZ project tested was **1,117 qubits**.
The emitter wrote 224,841 bytes. Stim returned 1,045 all-one and 1,003
all-zero shots. At 1,118 the native exact-work budget in `emit-ir` was
exhausted before any CUDA-Q call. At 1,600 the common source work budget
was exceeded. These boundaries depend on the structure of the test project
in [cases.py](cases.py). The search narrowed a success/refusal interval
and did not exhaust all possible programs.

## Small circuits

The [observation log](observations.jsonl) records 61 successful
case/target pairs across 34 source cases. Set `QLEISLI_CUDAQ_RECORD=1`
for JSON lines on stdout from the [test command](README.md#tests-and-removal).
Each row identifies the input by SHA-256. The small-circuit tests compare
with analytical results and `qleisli run` separately. The table gives
QPP counts for a selection of those cases.

| Case | Observed keys and counts | Criterion |
| --- | --- | --- |
| Bell | 00 × 2,056 and 11 × 2,040 | Each within 0.06 of 0.5 |
| Feedback | 00 × 2,058 and 10 × 2,038 | Each within 0.06 of 0.5 |
| Reset then feedback | 00 × 2,019 and 11 × 2,077 | Each within 0.06 of 0.5 |
| Conditional reset | 000 × 999, 011 × 1,090, 100 × 1,000, 110 × 1,007 | Each within 0.06 of 0.25 |
| H–T–H | 0 × 6,972 and 1 × 1,220 | Zero rate within 0.04 of (2 + √2) / 4 |

The test suite also checks both CNOT directions, teleportation, classical
operations, phase estimation, inverse gates, output order and duplicate
outputs. Counts are statistical. Impossible keys fail even when their
frequency is small. See [the tests](test_simulate.py) for negative cases.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
