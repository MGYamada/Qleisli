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
