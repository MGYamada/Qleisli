# How far does the qRAII pilot generalize?

This [#746](https://github.com/MGYamada/Qleisli/issues/746) study used the
[PR #1495](https://github.com/MGYamada/Qleisli/pull/1495) head
`3885fa067` on 2026-12-28. It changes no compiler behavior.

**The CLI completed two of eleven solvable inputs.** Both accepted callers
entangle each data bit with a separate reference before invoking the mark.
The callers specify Z as two S gates and CZ as H, CNOT, H. They then undo
the desired phase and decode the Bell pairs. Baseline and Codex produced
byte-identical plans for each case. Offline replay returned 00 and 0000
respectively with probability one to simulator precision. The two goal
prompts match the original phase and Grover prompts, so this tests richer
callers and specifications around the same search problems.

The other nine solvable inputs and one wrong-sign control stopped before
search. Both method selections gave the same refusals. The original
`check` reported a live local owner for all twelve.

## What stopped the CLI?

The [source history](../../../tests/fixtures/authoring_sessions/qraii-generalization/README.md)
preserves the three attempts. Each file below was the sole local
`main.qli` of an independent project. Length counts appended inverse gates.

| Final input | Required action | Shortest length | CLI result |
|---|---|---:|---|
| [One Bell pair](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/bell.qli) | Z | 1 | Replayed |
| [Two Bell pairs](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/two_bells.qli) | CZ | 1 | Replayed |
| [Phase on data first](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/phase_first.qli) | Z | 1 | Expected CNOT first |
| [Quarter turn](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/quarter.qli) | S | 1 | Expected Z |
| [Use one of two inputs](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/subset.qli) | Z ⊗ I | 1 | Expected Toffoli |
| [Reverse the controls](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/reverse.qli) | CZ | 1 | Control order |
| [Parity](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/parity.qli) | Z ⊗ Z | 2 | Multiple updates |
| [Masked Toffoli](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/masked.qli) | CZ | 1 | Multiple updates |
| [Two dependent locals](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/chain.qli) | Z | 2 | Multiple locals and updates |
| [Three-input parity](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/parity3.qli) | Z ⊗ Z ⊗ Z | 3 | Input width |
| [Undo the whole mark](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/erased.qli) | Identity | 2 | Expected CZ before search |
| [Wrong sign](../../../tests/fixtures/authoring_sessions/qraii-generalization/attempt-03/negated.qli) | −Z | None | Expected Z before search |

[The independent enumerator](circuits.py) tries words of length zero
through three over inverses of the original occurrences, with repetition.
On these diagonal targets it compares ordered data, zeroed scratch and
the exponent of i modulo four on every input basis column. The chain
requires restoring the second scratch before the first. For −Z even
unbounded repetition would fail because every available gate fixes
the all-zero vector with positive sign.

## Separating search from source recognition

The [standalone probe](probe.rs) calls the original
[producers](../../../src/analysis/uncompute/search.rs) on three fixed
goals outside the CLI profile. These calls skip source capture and qRAII
admission. Their replies cannot authorize execution. Each producer was
tried once per goal. Indices start at zero.

| Goal | Baseline | Codex | Independent contract result |
|---|---|---|---|
| [Phase first](phase_first.json) | CNOT at 1 | CNOT at 1 | Both pass |
| [Reversed controls](reverse.json) | Toffoli at 0 | Toffoli at 0 | Both pass |
| [Masked Toffoli](masked.json) | CNOT at 2 | Toffoli at 1 | Only Toffoli passes |

The last input applies CNOT(p,a), Toffoli(p,r,a), CNOT(p,a), Z(a).
The two CNOT updates cancel, leaving a = p AND r from zero. Z supplies
the CZ phase. The Toffoli at index 1 restores a. Baseline selects the
last basis update. On (p,r,a) = (1,0,0), its CNOT leaves a = 1.
The native equation reports amplitude 0 where it expected 1.

The provider schema permits one operation with index 0 or 1, even on
the four-gate probe. The correct answer was expressible in all three
probes. The sample and this constraint preclude a general performance
claim. [Observations](observations.json) retain the two pairs of CLI
reports, common refusal messages, shortest sequences and three pairs of
probe replies. The five online launches used the pinned Codex provider.
Their reported usage gives a combined estimate of USD 0.0045363.

## Replay offline

Use the [paired development build](../README.md#try-the-development-build),
Python 3.11+ and a Rust compiler supporting edition 2024. From the root run

```sh
export QLEISLI_KERNEL="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
python3 experimental/raii/generalization/check.py target/debug/qleisli
```

The [replay](check.py) runs fresh Baseline searches and checks the saved
CLI plan digests before executing the two matching proposals. It compiles
the probe in a temporary directory, runs only its Baseline method and
checks the recorded Codex candidates against the same goals. It never
runs commands from a record. A change in compiler version or source
identity can invalidate a historical plan digest.

For each solvable case, a separate explicit joint-wire program checks
`apply_contract` on the entire space, including nonzero scratch columns.
A second program runs the physical gates directly and measures the
decoded pairs and scratch. The eleven explicit completions gave all-zero
probability within 1e-12 of one. Four truncated completions, the wrong
sign and the wrong Baseline inverse all failed the exact contract.
These controls do not establish source preservation, automatic release
for the unsupported shapes, or a new proof or acceptance rule.

A fresh online comparison is optional and may incur charges. After
reviewing the [provider prerequisites](../README.md#explicit-online-comparison),
the following explicitly requests one isolated launch for the masked goal.

```sh
rustc --edition=2024 experimental/raii/generalization/probe.rs -o target/qraii-probe
target/qraii-probe --method=codex masked
```

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
