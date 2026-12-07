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
| v0.3.5 | Implement the bounded part of the checked closed-program bridge needed by QLT. Add deterministic distribution tests for GHZ feedback and teleporting half of a Bell pair. | For both protocols, the corrected and missing-Z sources pass ordinary checking. The corrected distribution passes and the missing correction produces the expected differing outcome and weight. |
| v0.3.6 | Add bounded parameterized tests and documentation tests. Consume the first shared QCP metrics through `cost(f)`. | Preserve parameter identity and original document locations. Match QCP results on shared calls, zero repeats and control counts. Enforce aggregate case and evaluation limits. |
| v0.3.7 | Add identified failure reports and QLT-to-QDB navigation. Cover reproducible simulated observations under declared profiles. | Replay a report with its original artifact and profile. Reject changed subject, dependency, proof or evaluator identity. Distinguish a failed assertion, unsupported work, budget exhaustion and a tool error. |
| v0.3.8 | Qualify the release candidate for the bounded QLT scope. Exercise capability discovery, human and machine output, and the documentation path. | Check representative reports with a schema-aware consumer. Verify exit behavior, replay, aggregate limits and packaged use with the matching checker. |
| v0.3.9 | Complete the agreed QLT scope and record the evidence against the flagship checklist. | Re-run the QFT, arithmetic, feedback, doctest, cost, refusal and QDB handoff cases from the same candidate. Point each checklist item to its recorded evidence. |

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
