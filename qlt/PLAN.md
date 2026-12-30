# QLT plan for v0.3.2 through v0.3.9

The Qleisli Testsuite will let authors run reproducible mathematical and behavioral
tests of checked Qleisli programs with `qleisli test`. Complete the bounded QLT
scope by v0.3.9, before the v0.4.0 flagship review.

## Scope

- Keep test syntax in a separate `.qlt` parser and AST. Use a small classical test
  language with imports, test declarations, immutable values, assertions and
  bounded parameter cases. Start from the [preserved desired sources](../tests/fixtures/qlt_design/README.md).
- Evaluate the actual checked body in `denote(f)`. Start with public, closed,
  transparent unitaries with supported static arguments and an exact matching
  input/output basis. Compare operators with exact phase and ordered axes.
- Provide independent finite matrix, identity, permutation, DFT, adjoint and
  composition references. Build the DFT reference from its mathematical
  definition so it can detect a faulty QFT generator.
- Run closed measurement and feedback cases through the shared execution bridge.
  Bind execution to the same ordinarily checked artifact. Record the evaluator
  and tolerance when a numerical profile is used, along with the seed and shot
  count when sampling is requested.
- Use the shared [QCP metric API](../qcp/PLAN.md) for `cost(f)` and resource
  assertions. Export identified failures for [QDB](../qdb/PLAN.md) while retaining
  the original assurance of the observation.

## Development commands

`qlt ROOT` and `qleisli test ROOT` run the same deterministic
[exact and simulated tests](../docs/src/reference/packages-and-artifacts.md#development-commands).
The [Fourier and reversible arithmetic cases](../tests/fixtures/authoring_sessions/analysis-v034/README.md)
compare the accepted bodies with formula and table references.
The numerical bridge uses explicitly authored closed wrappers.
The [v0.3.6 development cases](../tests/fixtures/authoring_sessions/analysis-v036/README.md)
exercise bounded Nat ranges, `--doc` examples, exact reference products
and `cost` assertions using the shared QCP measurement.

## Release sequence

The [v0.3.2 draft](../docs/src/reference/packages-and-artifacts.md#v032-analysis-prototypes)
specifies the first profile. The [exact permutation evaluator](src/permutation.rs)
consumes the common checked subject. The [prototype evidence](../tests/fixtures/authoring_sessions/analysis-v032/README.md)
records source checking and the exact pass, mismatch and stale-subject cases.
The [development Cargo workspace](cli/Cargo.toml) follows the shared
[build instructions](../qdb/PLAN.md#development-cargo-environments).

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.2 | Specify the small `.qlt` language, project discovery, checked subject, assertion outcomes and work limits. Prototype one exact test using an independent matrix or permutation reference. | Preserve the initial desired source and actual diagnostics. Establish one passing assertion, one mathematical failure and rejection of stale subject identity. |
| v0.3.3 | Add the parser, test discovery and a bounded `qleisli test` runner. Resolve imports and static arguments through the ordinary source check. Add the first exact `denote(f)` cases. | Find `tests/**/*.qlt` in stable order. Run the same suite twice and compare case IDs and results. Check malformed tests and unsupported profiles. |
| v0.3.4 | Extend `qlt::math` and exercise QFT2, QFT3 and reversible arithmetic against independent references. | Show failures for inverse QFT, missing reversal, changed phase and a body changed under the same name. Test dimension, coefficient and evidence boundaries. |
| v0.3.5 | Implement the numerical closed-program bridge slice and the specified GHZ and Bell teleportation distribution fixtures. | Ordinarily check both variants of each fixture, compare the joint distributions and preserve the bound failure handoff. |
| v0.3.6 | Add bounded parameterized tests and documentation tests. Consume the first shared QCP metrics through `cost(f)`. | Preserve parameter identity and original document locations. Match QCP results on shared calls, zero repeats and control counts. Enforce aggregate case and evaluation limits. |
| v0.3.7 | Add identified failure reports and QLT-to-QDB navigation. Cover reproducible simulated observations under declared profiles. | Replay a report with its original artifact and profile. Reject changed subject, dependency, proof or evaluator identity. Distinguish a failed assertion, unsupported work, budget exhaustion and a tool error. |
| v0.3.8 | Qualify the release candidate for the bounded QLT scope. Exercise capability discovery, human and machine output, and the documentation path. | Check representative reports with a schema-aware consumer. Verify exit behavior, replay, aggregate limits and packaged use with the matching checker. |
| v0.3.9 | Complete the agreed QLT scope and the exact QFT2 cross-tool fixture. | Re-run the QFT, arithmetic, feedback, doctest, cost, refusal and QDB handoff cases from the same candidate. Point each checklist item to its recorded evidence. |

## Closed-program distribution fixtures

Use the existing [GHZ fixture](../tests/fixtures/authoring_sessions/cli-playground-v030/attempt-01/ghz/main.qli)
and the [Bell protocol](../examples/protocols/teleportation.qli) as the source
baselines for [#50](https://github.com/MGYamada/Qleisli/issues/50). Encode
X-basis `+` as 0 and `−` as 1 by applying H before each final Z measurement.
Use the following independent joint-distribution references:

| Fixture | Expected weights and mutation |
| --- | --- |
| GHZ | Prepare GHZ+ with H and two CNOTs. In written output order, assign weight 1/4 to `000`, `011`, `101`, `110` and zero to the odd triples. Insert Z on the first output before the X readouts. The resulting GHZ− has weight 1/4 at each odd triple and zero at each even triple. |
| Bell teleportation | Teleport the state prepared by H on qubit zero and retain `(phase, parity, receiver)` in that order. The receiver gets `X^parity` then `Z^phase`. For each pair `(phase, parity)`, the reference assigns weight 1/4 to receiver bit 0 and zero to bit 1. Remove only the conditional Z. In the mutant the receiver bit equals `phase`, with joint weight 1/4 on the corresponding branch and zero on its other outcome. |

Independently derive the GHZ weights by adding the two X-basis amplitudes
with relative sign `+` or `−`. For teleportation, the Bell message has four
equiprobable values and Z exchanges the two X eigenstates. Compare the
baseline and mutant against the same reference for each protocol. Both
variants must pass the ordinary source and IR checks without an admission
contract for the oracle property. The baseline passes the distribution test.
The mutant reports a differing joint outcome and expected and actual weights.

Under [#442](https://github.com/MGYamada/Qleisli/issues/442), compare
deterministically evaluated probabilities for the same `AcceptedProgram`
using a recorded evaluator, profile and tolerance. Qualify this as a numerical
observation. Distinguish semantic mismatch, unsupported evaluation,
inconclusive comparison and evaluator errors. A QDB handoff retains the
original artifact, request, reference, outcome, evaluator, tolerance and
numerical assurance.

## Exact QFT2 cross-tool qualification

Check two separate source trees with the same public unitary wrapper on
`Q<(Bit, Bit)>` and no asserted Fourier contract. The baseline returns
`std::transform::qft2(q)`. The mutant splits that result, applies Z to its
first output, and rejoins the outputs in their original order. Both versions
must receive ordinary acceptance. Select the fixed two-bit instance with no
static arguments and keep each tree and accepted artifact separately bound.

The independent DFT reference uses rows `r` for outputs, columns `c` for
inputs and index `first_bit + 2 * second_bit` in both axes. Compute
`F[r,c] = i^(r*c mod 4)/2` directly from the positive Fourier convention.
The only entries are `1/2`, `i/2`, `-1/2` and `-i/2`, represented exactly in
R₃. Include the ordered basis, phase sign and all 16 coefficients in the
reference identity. The baseline agrees at every entry. At column 0, row 1,
the mutant gives `-1/2` and the reference gives `1/2`.

QLT evaluates the actual accepted artifact with a bounded exact R₃ adapter
that preserves the ordered interface, provider resolutions and coefficient
profile. It returns the 16 entries with artifact and evaluator identities.
The v0.3.9 run is incomplete if either artifact cannot be observed under
that profile. Report that case as unsupported. QDB reconstructs and replays
the mutant's exact mismatch. QCP reports the mutant's logical metrics with
artifact, metric-profile and gate/ownership provenance. On that same mutant,
the QLT `cost` assertion and QCP report both give `logical_width = 2` wires,
as counted independently from its two live input wires.

Use one candidate for all three tools. Cross-check candidate, static instance,
artifact and native request, dependency, independent reference and profile
identities as applicable. Refuse stale or mixed handoffs after a source,
artifact or model change. With no verified source map, replay at IR locations.
No target realization is needed. Requalify the case against the v0.4.0 Core.

## Flagship handoff

The candidate includes the separate parser, deterministic execution, exact finite
references, closed-program regressions, bounded doctests and the QCP and QDB
handoffs. Each test states its evaluator and reference. A test pass carries the
assurance of that profile. Core acceptance and independently checked claims
require their own evidence.

Track the implementation and evidence in [QLT #50](https://github.com/MGYamada/Qleisli/issues/50)
and [closed-program bridge #442](https://github.com/MGYamada/Qleisli/issues/442).
Use the shared [artifact identity #105](https://github.com/MGYamada/Qleisli/issues/105)
and [analysis protocol #106](https://github.com/MGYamada/Qleisli/issues/106).
The [suite plan](../qdb/PLAN.md) records the earlier release schedule and the
v0.4.0 integration review. Verify the handoff with the v0.3.9 QDB
candidate before QDB's final acceptance review in v0.4.0.
