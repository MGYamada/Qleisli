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

## Development commands

`qcp ROOT --entry=MODULE::FUNCTION` and `qleisli profile ROOT --entry=MODULE::FUNCTION`
share the [logical profiles](../docs/src/reference/packages-and-artifacts.md#qcp-metrics-and-qdb-handoff).
The compact profile counts checked implementation nodes with multiplicity.
Direct source call sites and target costs have separate fields. Finite
coherent tables and computed scopes use checked Raw actions. Explicit
`--lifetimes` uses the same scheduling rules for the
[bounded workspace traces](../tests/fixtures/authoring_sessions/analysis-v034/README.md).

The [line-layout replay](../tests/fixtures/authoring_sessions/analysis-v036/README.md)
compares `--target=clifford-t-line` with the fully connected model,
checks the emitted gates on all inputs of a four-wire routing case and
exercises the same budgets in QLT.

## Release sequence

The [v0.3.2 profile](../docs/src/reference/packages-and-artifacts.md#qcp-metrics-and-qdb-handoff)
defines the first logical metrics and the explicitly unavailable target count.
The [logical profiler](src/logical.rs) consumes the common checked subject.
The [development Cargo workspace](cli/Cargo.toml) follows the shared
[build instructions](../qdb/PLAN.md#development-cargo-environments).

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.2 | Specify the checked input, first metrics, work budgets and artifact identity. Prototype logical counts and specify the offline target and its qualification cases. | Match a hand count of operations, width and simple depth. Refuse a stale artifact and report an unavailable metric explicitly. Agree on the `cost(f)` metric shapes with QLT. |
| v0.3.3 | Add the first `qleisli profile` logical report with primitive, control, call and repetition counts. | Match hand counts for shared and repeated calls, empty and zero-repeat circuits and controlled operations. Profile a compact artifact with a large expanded count within the stated analysis budget. |
| v0.3.4 | Implement lifetime, workspace and dependency-depth metrics. Specify branch-dependent results and work limits. | Compare measured peaks and depth with hand traces for ancilla reuse, parallel and serial gates, and compute/uncompute. Exercise overflow, unsupported branches and missing probability models. |
| v0.3.5 | Implement the specified offline target and a reference decomposition and mapping path. | Rebuild the same target artifact from the same checked circuit and configuration. Check the resulting identities, emitted gate counts and explicit capability refusals. |
| v0.3.6 | Connect QLT cost assertions to the shared API. Add target connectivity, routing and scheduling metrics where the model supplies them. | Compare both tools on the same artifact and profile. Replay a connectivity-constrained layout and account for live logical, synthesis and routing qubits. Check a resource-budget regression. |
| v0.3.7 | Add versioned reports and QDB navigation through the same subject and expansion provenance. | Reproduce text and structured results. Check stale target revisions and mismatched lowering assumptions. Show value, estimate, bound and unsupported outcomes under their stated models. |
| v0.3.8 | Qualify the bounded source-to-target workflow. Exercise generated QFT, reversible arithmetic and an ancilla/uncomputation tradeoff. | Validate logical and target results against independent small circuits. Run the packaged command with the matching verifier and verify reporting and work limits. |
| v0.3.9 | Complete the agreed QCP scope and record the flagship evidence. | Re-run structural and offline target qualification, the large structural case, QLT cost assertions and QDB provenance from the same candidate. Tie each criterion to its report or test. |

## Bounded offline reference target

Use a versioned exact Clifford+T reference model for the scoped v0.3.x
workflow. The initial mapping admits straight-line H, X, Z, T and CNOT
on at most four logical wires, with up to 8,192 analyzed nodes. CNOT is
the supported controlled form. Treat ownership-only regrouping as a wire
layout step. Use the identity layout on a fully connected abstract target,
with no ancillary workspace, routing or measurement. Place each emitted
gate in the earliest unit-duration layer after earlier operations on any
wire it uses. Count T operations directly from emitted bytes. Bind a target
report to the accepted logical artifact, the lowered bytes, the model version
and the exact mapping and scheduling inputs.

| Logical case | Target qualification outcome |
| --- | --- |
| H on axis 0, CNOT from axis 0 to axis 1, then T on axis 1 | Identity mapping emits those three operations, with width 2, depth 3 and exact structural T count 1. |
| `std::transform::qft[4]` on four logical wires | The supported logical profile reports the QFT4 circuit and its width. The offline target reports unsupported exact realization with no T count. With the positive Fourier convention, entry `(1,1)` is a primitive sixteenth root divided by four and lies outside the R₃ coefficient ring of exact Clifford+T circuits. |
| Other controlled gates, gates outside the admitted mapping, workspace, dynamic branches or measurements | Explicit unsupported target outcome with the relevant capability. Retain any logical results supported by the selected logical profile. Unsupported mapping alone does not establish mathematical nonrepresentability. |

Logical reporting for the second case needs a profile that can traverse the
resolved controlled-phase operations. Keep structural measurements, stated
bounds and estimates distinct. The scoped model counts emitted operations.
Exact correspondence of those bytes to an independently requested realization
and any checked PR or RS claim have separate evidence obligations. The first
profile has no approximation route. Qualify these cases under
[#103](https://github.com/MGYamada/Qleisli/issues/103),
[#120](https://github.com/MGYamada/Qleisli/issues/120) and
[#179](https://github.com/MGYamada/Qleisli/issues/179). Requalify under
v0.4.0 Core and the canonical target pipeline
[#382](https://github.com/MGYamada/Qleisli/issues/382).

## Flagship handoff

The release candidate covers logical counts and depth, a replayable offline
target, QLT resource tests and QDB provenance. The
[QFT2 fixture](../qlt/PLAN.md#exact-qft2-cross-tool-qualification) uses only
logical metrics on the mutant's accepted artifact. Report its width under
the same metric definition and with the same artifact and profile as QLT.
Where the workflow emits a target circuit, bind the actual logical and target
artifacts separately and retain the explicit target assumptions.

Use [QCP #103](https://github.com/MGYamada/Qleisli/issues/103) for acceptance,
[target workspace #120](https://github.com/MGYamada/Qleisli/issues/120) for
resource attribution, and [analysis protocol #106](https://github.com/MGYamada/Qleisli/issues/106)
for reporting. Verify the provenance handoff with the v0.3.9 QDB
candidate before QDB's final acceptance review in v0.4.0.
[Shared release decisions](../qdb/PLAN.md)
