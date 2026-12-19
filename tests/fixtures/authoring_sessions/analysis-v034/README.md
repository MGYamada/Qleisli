# Exact Fourier and workspace study

This informed study started from the [desired QLT designs](../../qlt_design/README.md)
and the protected-scope Rust tests. The [first inputs](attempt-01/main.qli)
and [suite](attempt-01/tests/exact.qlt) preceded implementation.
The old parser [refused the DFT import](attempt-01/initial.json).
The first lifetime experiment [stopped at sized preparation](initial-work.json).
Ordinary runtime checking of the direct protected entry then returned
[a native contract refusal](native-work.json). This remains a refusal.
The [second source](attempt-02/main.qli) uses a private helper called once
or twice and adds a classical branch. Each observation gets its own
ordinary check. There is no automatic rewrite on refusal.

From the repository root, select the matching native checker and run
`cargo test --locked --test analysis_cli --test analysis_prototypes`.
The [positive suite](attempt-02/tests/exact.qlt) checks 4- and 8-dimensional
DFTs and modular increment. The [negative suite](faults.qlt) expects three
exact mismatches and a dimension error. The same-name edit keeps the DFT
reference and changes both artifact and case identity.

| Entry | Data | Scratch peak | Live peak | Depth | Scratch layers |
| --- | ---: | ---: | ---: | ---: | --- |
| parallel | 2 | 0 | 2 | 1 | none |
| serial | 1 | 0 | 1 | 2 | none |
| work | 1 | 1 | 2 | 3 | 1–3 |
| reuse | 1 | 1 | 2 | 6 | 1–3, 4–6 |

The hand count treats compute and uncompute as one logical action each.
Both calls reuse slot zero with distinct fresh wire identities. Check with
`qcp tests/fixtures/authoring_sessions/analysis-v034/attempt-02 --entry=main::reuse --lifetimes --format=json`.
There is no expected depth without a probability model. Branch scheduling
and wider coefficient domains are outside this profile.

## Direct structural scopes

This follow-up isolates the earlier native refusal. Changing only the
[phase spelling](direct-phase/main.qli) in the multi-declaration source
gave the [same refusal](direct-phase/result.json). QCP reports the source
error before scheduling. The isolated [Z](direct-single/main.qli) and
[phase](direct-standalone/main.qli) entries passed native checking but
the table-only schedule [refused Z](direct-single/result.json) and
[refused phase](direct-standalone/result.json). Both have one source
control and one scratch toggle per direction, with one use between them.
They take three layers, two live wires and 11 units of analysis work.

The [two-step example](direct-pair/main.qli) adapts the selected runtime
test for a negated conjunction. Its [first result](direct-pair/result.json)
records the missing rule. The forward circuit toggles scratch, then
toggles it under controls 3 and 0. The phase use occupies layer three.
The inverse takes two more layers on the same scratch. Peak live width
is five. The work charge is eight base units plus six per circuit.
Run `qleisli profile tests/fixtures/authoring_sessions/analysis-v034/direct-pair --entry=main::keep --lifetimes --format=json`
or the analysis tests above.
