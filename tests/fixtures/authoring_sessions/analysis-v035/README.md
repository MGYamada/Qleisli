# Analysis development study for v0.3.5

This is an informed implementation study on 2026-12-22 against the
unreleased working tree based on `5ee4d74a6`, with compiler version 0.3.4.
The source author knew the [Issue 457](https://github.com/MGYamada/Qleisli/issues/457)
examples. The initial comparison used four live sessions. The
[follow-up](#follow-up-on-the-768-layer-product) used two more launches.
The [high-effort study](#repeated-high-effort-trials) then repeated the
two long inputs with a longer provider timeout.
The [source circuit survey](#source-circuit-survey) adds 22 separate
Thinking trials on source entries and three unsupported controls.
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

## Follow-up on the 768-layer product

The [follow-up reports](discovery) record a separate informed study
based on `7ea82e98d`. The [original instruction text](initial-prompt.txt)
and the original reports above describe the earlier experiment. The new
worker reconstructs the same 1,540-term obligations and uses the same
QPTL environment, 6,160 replay nodes and work limits.

The [first attempt](discovery/positive-timeout.json) used indexed blocks,
layer frequencies and a factored proposal at high effort. It timed out
after 60 seconds without a proposal or confirmed usage. No automatic retry
ran. A revised worker adds the structural counts for all nine offsets and
uses medium effort. Neither prompt supplies a solution, a selected cut,
the deterministic plan or a previous response.

In the [live run](discovery/positive-live-1.json), `gpt-6-luna` chose
zero prefix layers and two suffix layers. Its common right side was
`C = HH XX ZZ HH` in matrix order. For each of the nine symbols `G`
in the word it proposed `G C G = C`. Lean checked those nine lemmas,
their 767 applications, the equality `C XX ZZ = I` and the composed
original equality. The two layers around `XX ZZ` inside `C` account for
the one fewer application than enumeration. The [offline replay](discovery/positive-replay-1.json)
reconstructed the same selection, plan and Lean source without a model.
Both the integrated CLI and standalone QDB replayed the proof. The
reconstructed module passed `leanchecker --fresh Check`. The final theorem
reported only `propext`, `Classical.choice` and `Quot.sound`.

| Positive input | Outcome | Candidates | Lemmas | Reuses | Work | CLI ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Direct | Tactic limit | 1 | 0 | 0 | 1,557 | 27,488 |
| Enumeration | Proved | 7 | 9 | 759 | 8,787 | 14,745 |
| Live discovery | Proved | 1 | 9 | 758 | 22,536 | 63,430 |
| Offline replay | Proved | 1 | 9 | 758 | 7,160 | 8,822 |

Live work includes 15,376 units for the structural counts. The successful
provider call took 41,503 ms and recorded 11,022 input, zero cached and
4,912 output tokens for an estimated USD 0.0035582. The total cost of
both launches is unknown. This single success under two changed conditions
does not isolate their effects or establish a speedup.

The negative input used offline controls only in this follow-up. Direct
and enumeration again found the exact entry −1 versus 1 at (0, 0).
Direct used one candidate and 1,557 units in 20,576 ms. Enumeration used
31 candidates and 9,867 units in 13,276 ms. Applying the positive selection
to that word failed at the changed pair. Adding a proposed `IH C IH = C`
made all sites match, but Lean rejected that false equality.

## Repeated high-effort trials

The [new reports](high-effort) retain the indexed product, all nine
alignment counts, the common plan language and the original work limits.
Only the provider settings changed from the successful medium-effort run.
We used `gpt-6-luna` at high effort with a 240 second provider timeout.
Each trial started a fresh session with no earlier answers. Direct and
enumeration controls reproduced the same obligations and outcomes. The
worker identity changed, so the medium-effort receipt stays in the archive.

All three positive trials proposed the same selection and produced
identical Lean source. The model chose `XX ZZ` as the common right side,
zero prefix and two suffix layers. Its nine equalities covered 768
applications with 759 reuses. The kernel checked the original equality
in every run. Offline replay repeated each proof without a model. The
standalone QDB binary also replayed the first plan. The reconstructed
module passed `leanchecker --fresh Check`. Each live positive run used
20,971 work units, including 15,376 for the structural summary. Each
positive replay used 5,595. Enumeration used 8,787 units in 7,397 ms.
The small sample measures repeatability on this particular input.

In all three negative trials the model abstained. In each trial QDB
independently checked the exact phase witness at (0, 0), with −1 in
place of 1. No Lean tactic was needed to establish that entry. Each
live negative run charged 15,376 units for the structural summary.

| Input | Trial | Provider ms | CLI ms | Input tokens | Output tokens | Estimated USD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Positive | 1 | 27,582 | 43,722 | 11,031 | 3,216 | 0.0027111 |
| Positive | 2 | 32,118 | 48,339 | 11,025 | 3,840 | 0.0030225 |
| Positive | 3 | 42,611 | 62,437 | 11,037 | 5,079 | 0.0036432 |
| Negative | 1 | 58,660 | 73,986 | 11,024 | 7,312 | 0.0047584 |
| Negative | 2 | 64,688 | 80,364 | 11,027 | 8,723 | 0.0054642 |
| Negative | 3 | 32,333 | 42,620 | 11,030 | 5,287 | 0.0037465 |

The six launches used zero cached input tokens and cost an estimated
USD 0.0233459 in total under the recorded prices. The second negative
response exceeded the previous 60 second provider timeout.

## Source circuit survey

The [first draft](survey/first-main.qli) used an adjoint on two separate
owners. The [parser diagnostic](survey/first-rejection.json) identified
the one-owner restriction. The [executable project](survey/source/main.qli)
spells out the inverse wire mapping and keeps the single-owner adjoints.
This is an informed debugging study with the same pinned proof environment.

The [reports](survey/reports) cover one fresh `gpt-6-luna` high-effort
launch per supported entry. The provider saw the indexed bound product,
the structural counts and the requested equality. Neither the entry name
nor the independent reference entered the prompt. The comparison checks
all matrix columns using signed integer amplitudes and a shared power of
√2. The tests also compare both evaluators on every nonempty word up to
six layers for one wire and three layers for two wires, 9,828 words total.

| Entries | Observed outcome |
| --- | --- |
| idle, phase, conjugate, skew, idle_pair, signs, back | Seven direct proofs, including cancellation of two negative signs |
| cycle, uncompute, cross | Three local proofs with one application each |
| many | 192 layers, three lemmas, 95 applications, 92 reuses |
| round_trip | 144 layers, three lemmas, 70 applications, 67 reuses |
| radical, minus_z, minus_i, residual, long_phase | Five abstentions with exact one-wire witnesses |
| low, high, uneven, one_sign, turned_phase | Five abstentions with exact two-wire witnesses |

For `many` the shared right side was H. The model proposed H H H = H,
X H Z = H and Z H X = H, so the two outer gates need not be identical.
The 22 launches used 175,533 input tokens, zero cached tokens and 28,208
output tokens for an estimated USD 0.0316573. The runs used two batches
of 12 and 10 with a USD 0.25 soft threshold per batch and no retries.
Offline replay reproduced all 22 outcomes. The 12 reconstructed proof
scripts matched the recorded source digests before being combined in
separate namespaces. The combined module passed `leanchecker --fresh Accepted`.
Each original theorem reported only `propext`, `Classical.choice` and
`Quot.sound`.
The [CNOT](survey/control-bound.json), [T](survey/eighth-bound.json)
and [output permutation](survey/turn-bound.json) controls stopped at
the unsupported boundary before provider invocation.

### Replay regression

In a copy of the [first high-effort negative trial](high-effort/negative-live-1.json),
setting `result.evidence.selection.rhs` to `["II"]` invalidates the
abstention. [Before the fix](survey/negative-stale-before.json) the CLI
exited successfully on the independent witness despite the proposal error.
[After the fix](survey/negative-stale-after.json) it exits with code 1.
The original, unmodified record still reproduces its witness.
