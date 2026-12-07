# QCP plan for v0.3.2 through v0.3.9

The Qleisli Circuit Profiler will let authors run `qleisli profile` on a checked
logical circuit or on a supported target artifact. Complete structural profiling,
the shared QLT cost API and one offline target workflow by v0.3.9, before the
v0.4.0 flagship review.

## Scope

- Profile the actual checked artifact. Count primitive operations, controls,
  calls, repeats, measurements and resets where represented. Report logical
  width, peak live qubits, ancilla lifetimes and dependency-based depth.
- Compute shared-call summaries from structure, with bounded work and no dense
  state or matrix construction. Report shared representation size and expanded
  cost. Track ownership and layout steps and compiler/checker work in their own
  metrics.
- Add a versioned offline reference target. State its gate set, control,
  connectivity, workspace, routing and scheduling assumptions. Bind target
  results to the actual lowered artifact and the selected cost model.
- State the assurance of each metric. A structural value refers to the named
  artifact and model. An estimate states its assumptions. A bound states its
  premises and associated evidence. A target T count requires a decomposition
  that defines the emitted T operations, including for controlled T.
- Give [QLT](../qlt/PLAN.md) access to these same metric definitions and artifact
  identities. Give [QDB](../qdb/PLAN.md) the source, IR and expansion links that
  explain where a metric came from.

## Release sequence

The [v0.3.2 profile](../docs/src/reference/packages-and-artifacts.md#qcp-metrics-and-qdb-handoff)
defines the first logical metrics and the explicitly unavailable target count.
The [logical profiler](src/logical.rs) consumes the common checked subject.
The [development Cargo workspace](cli/Cargo.toml) follows the shared
[build instructions](../qdb/PLAN.md#development-cargo-environments).

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.2 | Specify the checked input, first metrics, work budgets and artifact identity. Prototype counts on one small circuit. | Match a hand count of operations, width and simple depth. Refuse a stale artifact and report an unavailable metric explicitly. Agree on the `cost(f)` metric shapes with QLT. |
| v0.3.3 | Add the first `qleisli profile` logical report with primitive, control, call and repetition counts. | Match hand counts for shared and repeated calls, empty and zero-repeat circuits and controlled operations. Profile a compact artifact with a large expanded count within the stated analysis budget. |
| v0.3.4 | Implement lifetime, workspace and dependency-depth metrics. Specify branch-dependent results and work limits. | Compare measured peaks and depth with hand traces for ancilla reuse, parallel and serial gates, and compute/uncompute. Exercise overflow, unsupported branches and missing probability models. |
| v0.3.5 | Define the offline target profile and add a reference decomposition and mapping path. | Rebuild the same target artifact from the same checked circuit and configuration. Check the resulting identities, emitted gate counts and explicit capability refusals. |
| v0.3.6 | Connect QLT cost assertions to the shared API. Add target connectivity, routing and scheduling metrics where the model supplies them. | Compare both tools on the same artifact and profile. Replay a connectivity-constrained layout and account for live logical, synthesis and routing qubits. Check a resource-budget regression. |
| v0.3.7 | Add versioned reports and QDB navigation through the same subject and expansion provenance. | Reproduce text and structured results. Check stale target revisions and mismatched lowering assumptions. Show value, estimate, bound and unsupported outcomes under their stated models. |
| v0.3.8 | Qualify the bounded source-to-target workflow. Exercise generated QFT, reversible arithmetic and an ancilla/uncomputation tradeoff. | Validate logical and target results against independent small circuits. Run the packaged command with the matching verifier and verify reporting and work limits. |
| v0.3.9 | Complete the agreed QCP scope and record the flagship evidence. | Re-run structural and offline target qualification, the large structural case, QLT cost assertions and QDB provenance from the same candidate. Tie each criterion to its report or test. |

## Flagship handoff

The release candidate covers logical counts and depth, a replayable offline target,
QLT resource tests and QDB provenance. The evidence binds the
actual checked logical circuit and the derived target circuit to their own
identities. Claims of physical
realizability or resource safety require independently checked evidence for the
actual artifact and explicit target assumptions.

Use [QCP #103](https://github.com/MGYamada/Qleisli/issues/103) for acceptance,
[target workspace #120](https://github.com/MGYamada/Qleisli/issues/120) for
resource attribution, and [analysis protocol #106](https://github.com/MGYamada/Qleisli/issues/106)
for reporting. Verify the provenance handoff with the v0.3.9 QDB
candidate before QDB's final acceptance review in v0.4.0.
[Shared release decisions](../qdb/PLAN.md)
