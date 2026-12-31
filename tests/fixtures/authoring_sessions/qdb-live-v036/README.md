# QDB Thinking on the v0.3.6 development build

**The model found a proof for the long positive instance on all three
attempts. Enumeration already solves it and proved one more distinct
input overall.** This [#457](https://github.com/MGYamada/Qleisli/issues/457)
study ran on 2026-12-30 on Apple Silicon. It uses the
[earlier examples and their authoring history](../analysis-v035/README.md).
They were known to the experiment designer. The model received the fixed
word, target and proposal rules without the deterministic results.

## Same 26 inputs

Each row uses one observation per input. Use the first trial of each long
product here. The next section includes all repetitions. Times sum the
end-to-end CLI observations, including setup. They exclude the independent
fresh checker run. No result from the optional proof worker changes native
acceptance.

| Method | Kernel proofs | Exact counterexamples | Inconclusive | Total CLI seconds | Estimated USD |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 14 | 11 | 1 | 211.267 | 0 |
| Deterministic enumeration | 15 | 11 | 0 | 205.398 | 0 |
| Live Thinking | 14 | 11 | 1 | 391.867 | 0.0371384 |
| Offline replay of those proposals | 14 | 11 | 1 | 201.406 | 0 |

| Method | Candidates | Distinct lemmas summed across trials | Applications | Reuses | Tactic calls reserved | Work units |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 26 | 0 | 0 | 0 | 26 | 4,068 |
| Enumeration | 166 | 24 | 944 | 920 | 50 | 22,611 |
| Live Thinking | 26 | 21 | 941 | 920 | 35 | 42,980 |
| Offline replay | 26 | 21 | 941 | 920 | 35 | 7,224 |

The direct tactic hit its limit on the positive 768-layer word. The
model abstained on [`signs`](reports/signs-live-1.json), which both
[direct proof](reports/signs-direct.json) and
[enumeration](reports/signs-enumerate.json) proved. The two 14/26 results
therefore cover different inputs. The 11 counterexamples come from exact
basis calculations. Neither an abstention nor a failed proof can determine
that an equality is false.

The work counter charges input analysis, proposed cuts, lemma checks,
applications and final composition according to the
[comparison protocol](../../../../qdb/EXPERIMENT.md#comparing-searches).
Every method uses the same 65,536-unit ceiling. Tactic reservations bound
work and do not measure CPU instructions. Replay already knows a proposal.
These small, sequential observations establish no general speedup or
search completeness.

## Short controls and both 768-layer products

For [H²](reports/hh-live-1.json) the model selected the direct tactic.
For the [four-layer case](reports/four-live-1.json) it selected the cut,
three local equalities and four nested applications, with one reuse.
Lean checked the local equalities and their composition on the original
goal. [The controls](reports/controls.json) include rejection of an
invalid cut, a false lemma and a correct lemma applied at the wrong site.

Each long input charges 6,160 nodes. Its target is the exact identity on
two qubits. An entry in the reduction column gives applications, distinct
lemmas and reuses. The two time columns separate search from an independent
offline run of the supplied proposal.

| Input | Method or trial | Outcome | Candidates | Reduction | Work | CLI seconds | Replay seconds | Estimated USD |
| --- | --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| Positive | [Direct](reports/positive-direct.json) | Tactic limit | 1 | 0 / 0 / 0 | 1,557 | 7.153 | — | 0 |
| Positive | [Enumerate](reports/positive-enumerate.json) | Proved | 7 | 768 / 9 / 759 | 8,787 | 7.422 | — | 0 |
| Positive | [Live 1](reports/positive-live-1.json) | Proved | 1 | 768 / 9 / 759 | 20,971 | 30.307 | 8.453 | 0.0030785 |
| Positive | [Live 2](reports/positive-live-2.json) | Proved | 1 | 768 / 9 / 759 | 20,971 | 31.987 | 8.308 | 0.0029935 |
| Positive | [Live 3](reports/positive-live-3.json) | Proved | 1 | 767 / 9 / 758 | 20,966 | 39.211 | 8.423 | 0.0038583 |
| Negative | [Direct](reports/negative-direct.json) | Counterexample | 1 | 0 / 0 / 0 | 1,557 | 7.188 | — | 0 |
| Negative | [Enumerate](reports/negative-enumerate.json) | Counterexample | 31 | 0 / 0 / 0 | 9,867 | 7.230 | — | 0 |
| Negative | [Live 1](reports/negative-live-1.json) | Counterexample | 1 | 0 / 0 / 0 | 15,376 | 41.865 | 5.851 | 0.0042511 |
| Negative | [Live 2](reports/negative-live-2.json) | Counterexample | 1 | 0 / 0 / 0 | 15,376 | 38.214 | 5.980 | 0.0040355 |
| Negative | [Live 3](reports/negative-live-3.json) | Counterexample | 1 | 0 / 0 / 0 | 15,376 | 65.395 | 6.039 | 0.0061117 |

Positive trial 3 leaves one leading and three trailing layers for the
final tactic. The first two leave zero and two. All use ten tactic
reservations including the final equality. On the negative word, changing
layer 384 from XH to IH before mirroring produces −I. The entry at
(0, 0) is −1 where the target requires 1. Both deterministic attempts
hit their tactic limit on this word and all three live trials abstained.
The independent witness is present on every path.

## Complete run and cost

The [launch plan](reports/launch-plan.json) specified two short trials,
six long trials and 22 survey entries. Codex CLI 0.179.0 used
`gpt-6-luna` at high effort. [Usage](reports/live.json) covers all 30
launches with zero harness retries and no missing usage. The model
selected eight direct tactics, eight reductions and fourteen abstentions.
There were 16 kernel proofs, 13 exact counterexamples and one inconclusive
outcome. Live CLI time totaled 566.674 seconds. The 30 paid proposals
replayed offline in 230.156 seconds with identical outcomes.

For 257,629 input tokens (zero cached) and 56,749 output tokens, the
protocol estimates **USD 0.0541374**. The short, long and survey groups
contributed USD 0.0027476, 0.0243286 and 0.0270612 respectively. The
estimate uses the fixed study rates in
[records.py](../../../../qdb/experiments/records.py). Actual charges and
the number of underlying API requests are unknown. There is no claim
that the service will reproduce the same proposals.

## Inspect without a provider

From the repository root run the data checks with Python 3.11 or newer.

```sh
python3 -B scripts/test_qdb_experiment.py Retained036
```

The [test](../../../../scripts/test_qdb_experiment.py) pins
[the complete file index](checksums.json) and the independently reviewed
control digest. It uses the maintained reader to reconstruct the original
obligations, exact witnesses, proposals, work, usage and proof sources.
It makes no subprocess calls. No recorded source is executed.

- [The control audit](offline.json) covers 88 captures and rechecks 31
  successful proofs across 24 distinct scripts before the first launch.
- [The final audit](reports/summary.json) includes the controls, all live
  trials and all offline replays. It accounts for 63 successful proof
  records in 30 distinct scripts, including two specialization controls.
  Lean 4.35.0 compiled the combined module. Its axiom reports matched,
  and `leanchecker --fresh` passed in a separate process. The data checks
  reconstruct its source digest. They do not repeat that compilation.
- [The source record](sources.json) contains three Git commit objects as
  text and their full-index diffs from the public parent
  [849f8465c](https://github.com/MGYamada/Qleisli/commit/849f8465c5366b77d05d57f786c589ebe3eb45fa).
  In a disposable Git index initialized at that parent, applying each
  reviewed diff in sequence produced the tree in the corresponding
  record. The stages set the development version, select the QPTL and
  native inventory, then bind the experiment to the chosen controls.
  The final local commit is `47c670effd95b0ffc819898f448c6b5ff66a1653`.
  These records identify a development checkout. They neither restamp
  this repository nor certify a distribution.
- Repeating the [full offline proof replay](../../../../qdb/EXPERIMENT.md#offline-replay-and-retained-evidence)
  requires the exact CLI, native checker and provisioned QPTL environment
  bound in the controls. Use `--replay-output` with a new directory.
  The paid run is complete. Do not repeat it to inspect the record.
