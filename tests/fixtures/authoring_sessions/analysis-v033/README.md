# Bounded analysis command experiments

These are informed examples with hand-derived references. The
[first source](first-source/main.qli) and its tests retain the initial
desired interface. The [first CLI results](before.json) on 5ca84ad75
record the successful ordinary check and both usage refusals. The checker
path uses $REPO for the absolute checkout directory. A direct power of
1,000,000 exceeded the ordinary repeat count/product limit of 256.
The scale regression uses two separately defined powers of 256.

With the matching native checker selected, run from the repository root.

    cases=tests/fixtures/authoring_sessions/analysis-v033
    bin/qlt "$cases/first-source"
    bin/qlt "$cases/simulation" --format=json
    bin/qcp "$cases/first-source" --entry=main::shared
    cargo test --locked --test analysis_cli --test analysis_prototypes

[CLI regressions](../../../analysis_cli.rs) also run malformed and oversized
suites, move a project, compare repeated reports, and check negative cases.
The standalone commands and integrated test/profile commands produce identical
JSON on the same source and native checker.

| Entry or change | Observation |
| --- | --- |
| Two Hadamards | The identity permutation passes. A swap reference differs at row 0, column 0, with actual 1 and expected 0. |
| Three X operations | The permutation exchanging 0 and 1 passes. |
| Two calls to echo | Two stored H gates, four expanded primitives, two direct source call sites. |
| Empty circuit | Zero gates and calls. |
| Zero iterations of flip | One repeat, zero iterations and zero expanded gates. |
| Controlled pair | One control over the checked H, phase and H sequence. |
| Two nested powers | 19 definitions, 2 stored primitives, 131,072 expanded primitives and 42 charged units in this build. |

## Closed probabilities

The active distribution assertions use the basis ordinal for #1275.
The [original v1 file](../qlt-outcomes-v033/attempt-01/protocols/tests/protocols.qlt)
is preserved with the historical observations. With the receiver in the
third position, the four corrected outcomes occupy indices 0 through 3.

The [first closed programs](simulation/main.qli) and
[distribution assertions](simulation/tests/protocols.qlt) adapt the GHZ
preparation and Bell protocol described in the [plan](../../../../qlt/PLAN.md#closed-program-distribution-fixtures).
Before adding simulation, the QLT command reported
"tests/protocols.qlt:3:28: unknown or duplicate import". The selected
Raw projection ran GHZ but refused teleportation at line 16, column 15
with "sized preparation profile: unsupported runtime expression".
The ordinary typed compiler handles feedback directly. It checks each
closed source and gives the simulator the accepted program.

GHZ+ has equal weights on the four even X-basis outcomes. The corrected
teleporter has equal weights on all four messages, each with receiver bit 0.
Both passed at absolute tolerance 1e-12. Each nonzero weight in this run was
0.2500000000000001. The same references fail on ordinarily checked mutants.

| Change in a temporary copy | First differing output | Expected | Actual |
| --- | --- | --- | --- |
| Insert Z on the first GHZ qubit before the final H | 000 | 0.25 | 0 |
| Omit the conditional Z at the receiver | 100 | 0.25 | 0 |

These are numerical observations on the joint outputs. No inference about
arbitrary inputs, amplitudes or external references follows.

## Local checks

The command and prototype tests passed under Rust 1.99.1 and 1.85.0 with
the native checker. Both standalone builds matched their driver reports with
an empty tool search path. The [comparison script](../../../../scripts/check_analysis_commands.py)
repeats these checks. The 1.99.1 library run passed 745 tests initially and
the two process tests passed on a separate serial run with access to ps.
Two specialized capture tests remain ignored in the library run. QPTL built
and passed its tests and the 840-declaration audit on Lean 4.35.0.
The checks do not include a publication build or full release replay.
