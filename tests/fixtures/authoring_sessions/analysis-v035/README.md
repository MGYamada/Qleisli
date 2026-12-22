# Analysis development study for v0.3.5

This is an informed implementation study on 2026-12-22 against the
unreleased working tree based on `5ee4d74a6`, with compiler version 0.3.4.
The source author knew the [Issue 457](https://github.com/MGYamada/Qleisli/issues/457)
examples. Only the four explicitly marked live sessions used a model.
See [the offline procedure and proof limits](../../../../qdb/EXPERIMENT.md).

## Authoring history and scope

[First source](first-source/main.qli) retains H², HXH, the sign control
and H-CNOT-T. The [initial stress generator](first-generator.py) hit the
[10,000-token limit](first-positive.json). The [split source](second-generator.py)
hit the [call limit](second-positive.json). Smaller [chunks](third-source/main.qli)
and [adjoint reuse](mirror-generator.py) hit native composition limits
([chunks](third-positive.json), [mirror](mirror-positive.json)).
Reusing a superset of the gate definitions also produced an invalid hierarchy
for cases with unused definitions. No checking allowance was changed.

[The experiment generator](../../../../qdb/experiments/circuits.py) now
lowers just the required gates, then builds untrusted implementation and
request graphs with owner-only adapters. Both go through the ordinary
native hierarchy checker. This is an artifact-level study. There is no
claim of source preservation for these generated hierarchies. The
independent QDB reference is identity on the original ordered Bit ports.
The tests check the recovered word against the preserved layer lists
([four](four.layers), [positive](positive.layers), [negative](negative.layers)).
The two long lists differ only at zero-based index 384 before mirroring.
Both contain 1,540 product terms after expansion, costing 6,160 nodes
including the target against the 8,192 replay limit.

## Proof results

Each [JSON report](reports) retains the original subject and goal, profile,
evidence digest, typed proposal, branch outcome, proof environment and
worker timings. The live inputs exclude case names, known invariants,
solutions and other trial histories. The grammar itself restricts local
plans to nested reductions. All four sessions chose direct `unitary_equiv`.
The model discovered no reusable local lemmas in these trials.
The comparison does not establish a speedup or general success rate.

| Input | Direct | Enumeration | Live proposal | Offline replay of live proposal |
| --- | --- | --- | --- | --- |
| H² | Proved | Proved | Proved | Proved |
| Four layers | Proved | Proved with 3 lemmas and 1 reuse | Proved | Proved |
| 768 positive | Tactic limit | Proved with 9 lemmas and 759 reuses | Tactic limit | Tactic limit |
| 768 negative | Tactic limit | No accepted reduction, direct limit | Tactic limit | Tactic limit |

Every negative run independently found the exact entry −1 versus 1
at row 0, column 0. A failed tactic supplies no such evidence.
The four-layer plan uses the first lemma at both ends of the layer list.
The 768-layer positive proof checks nine distinct equalities, their
768 applications and the residual equation. Direct simplification has a
separate limit of 4,096 steps. The positive proof using supplied cuts and
the negative control with a false IH equality were also tried offline.
Lean rejected the latter. The five successful Lean scripts for H², HXH,
direct and reduced four layers, and reduced 768 layers were compiled in
separate namespaces together and passed `leanchecker --fresh`.
The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Input | Candidates, direct / enumeration / live | Work, direct / enumeration / live | CLI ms, direct / enumeration / live / replay |
| --- | --- | --- | --- |
| H² | 1 / 1 / 1 | 19 / 19 / 19 | 13342 / 10675 / 31141 / 11390 |
| Four layers | 1 / 7 / 1 | 29 / 215 / 29 | 13557 / 13291 / 26228 / 15062 |
| 768 positive | 1 / 7 / 1 | 1557 / 8787 / 1557 | 10571 / 12893 / 20469 / 14361 |
| 768 negative | 1 / 31 / 1 | 1557 / 9867 / 1557 | 9844 / 9836 / 28889 / 10959 |

These are individual wall times under varying host load. The CLI includes
native checking and environment validation. The worker's `elapsed_ms`
excludes CLI setup. `proof_ms` measures the Lean stage.

## Live usage

Codex CLI 0.179.0 used `gpt-6-luna` at high effort. Four fresh sessions,
one per input, with no relaunches. The initial credential preflight
did not start Codex. The API request count inside Codex is unknown.
Cached input was zero. The estimate sums to USD 0.0066284 at the
[recorded prices](../../../../qdb/EXPERIMENT.md#explicit-paid-search).

| Input | Provider ms | Input tokens | Output tokens | Estimated USD |
| --- | ---: | ---: | ---: | ---: |
| H² | 7532 | 7658 | 165 | 0.0008483 |
| Four layers | 11238 | 7733 | 1452 | 0.0014993 |
| 768 positive | 8305 | 10966 | 1331 | 0.0017621 |
| 768 negative | 16416 | 10967 | 2844 | 0.0025187 |

## QLT and QCP

The [CLI tests](../../../analysis_cli.rs) retain the existing GHZ and
Bell transfer references. The Z insertion moves GHZ weight to odd parity.
Omitting the conditional Z changes the receiver from zero to the phase
bit, in phase, parity, receiver order. Both mutants are accepted as
ordinary programs. The numerical differences reproduce through QDB.
Altering the recorded output order or restoring the source invalidates
the recorded mismatch.

H on axis 0, positive CNOT on axes 0 and 1, and T on axis 1 produce
three unit layers on two wires and T count 1. Repeating the run produces
identical bytes. QFT4 retains logical width four under R_infty.
The requested exact target reports unsupported, with a null T count.
