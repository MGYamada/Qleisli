# Qleisli analysis tools through v0.3.9

The v0.3.x work prepares three commands for the v0.4.0 flagship.
[QLT](../qlt/PLAN.md) and [QCP](../qcp/PLAN.md) complete their bounded scopes
by v0.3.9. [QPTL](QPTL-PLAN.md) delivers `unitary_equiv` in v0.3.2–v0.3.4.
This plan covers `qleisli debug` with Lean 4 and mathlib and the opt-in
Thinking mode in v0.3.5–v0.3.9. The deterministic QDB workflow reaches an
integrated candidate in v0.3.9 and receives its final acceptance review in
v0.4.0.

## Shared release decisions

- Start on the checked interfaces of v0.3.x. The internal version-1 subject
  and draft report use the accepted artifact and native request boundary in
  [#622](https://github.com/MGYamada/Qleisli/issues/622) and carry forward the
  evidence identities specified for [#629](https://github.com/MGYamada/Qleisli/issues/629)
  when available. Keep the checked subject, independently requested claim,
  analysis profile and observed evidence separately identified. The
  [prototype encoding](../docs/src/reference/packages-and-artifacts.md#v032-analysis-prototypes)
  defines what the current report actually captures. Identity alone supplies
  no evidence of semantic correspondence.
- Keep diagnostics attached to their actual artifact and evidence. Report a
  source span only when the source map is valid. The Mathlib-free Core verifier
  makes production acceptance decisions.
- The v0.3.5 numerical slice of [#442](https://github.com/MGYamada/Qleisli/issues/442)
  builds a closed ordinary wrapper with an explicit preparation and terminal
  observations, checks it, and passes the same `AcceptedProgram` to the existing
  evaluator. This serves [QLT #50](https://github.com/MGYamada/Qleisli/issues/50)
  distribution fixtures. Public REPL and additional execution capabilities
  follow their own acceptance criteria.
- The v0.3.9 [QFT2 fixture](../qlt/PLAN.md#exact-qft2-cross-tool-qualification)
  uses an exact QLT evaluator and independent reference under #50. QDB
  [#51](https://github.com/MGYamada/Qleisli/issues/51) owns obligation replay;
  QCP [#103](https://github.com/MGYamada/Qleisli/issues/103) owns logical metrics.
- Early commands, report envelopes and adapter interfaces are provisional.
  v0.4.0 owns the public identity and protocol freeze
  ([#105](https://github.com/MGYamada/Qleisli/issues/105),
  [#106](https://github.com/MGYamada/Qleisli/issues/106)), canonical CLI and
  qlirgo integration ([#232](https://github.com/MGYamada/Qleisli/issues/232),
  [#107](https://github.com/MGYamada/Qleisli/issues/107)), and requalification
  against the canonical Core ([#61](https://github.com/MGYamada/Qleisli/issues/61),
  [#382](https://github.com/MGYamada/Qleisli/issues/382),
  [#625](https://github.com/MGYamada/Qleisli/issues/625)).
- Place these tools on the matching Qleisli release train. Verify the matching
  compiler, verifier, assembled artifacts and documented interfaces together.
  The optional proof environment uses release-bound dependencies.
  [Release train #230](https://github.com/MGYamada/Qleisli/issues/230)

### Provisional report handoff

The version-1 draft for v0.3.x keeps four independently identified records:

- The checked subject identifies source, dependency closure and static
  instance, and names the actual accepted artifact and native request.
- The requested claim identifies the relation and its independent inputs.
  An operator equation binds its ordered basis and independent reference.
- The analysis profile identifies the tool or evaluator, coefficient or
  metric model, limits and any numerical tolerance.
- Evidence identifies the outcome, assurance, and available witnesses,
  proof environment or source map.

Bind the evidence to the subject, claim and profile. An optional source map
supports navigation. QDB obtains the semantic link by reconstructing the
requested goal from the actual accepted artifact. The current in-process
report serves the QLT and QCP prototypes; the portable encoding is planned
for their later integration.

## Development Cargo environments

[QLT](../qlt/cli/Cargo.toml), [QDB](cli/Cargo.toml), and
[QCP](../qcp/cli/Cargo.toml) each have a separate Cargo workspace, lockfile,
toolchain pin and default `target/` directory. All three build separately
against the in-tree Qleisli library. Keep the repository layout for compilation.
After building, each tool can run with the matching native checker without
the `qleisli` driver, qlirgo, the other analysis binary or a Lean installation.
The [experimental QDB workflow](EXPERIMENT.md) uses an explicitly selected
QPTL environment for proof checking. Its numerical handoff and obligation
inspection work without that environment.

Build from the repository root:

```sh
(cd qlt/cli && cargo build --locked)
(cd qdb/cli && cargo build --locked)
(cd qcp/cli && cargo build --locked)
```

The binaries are `qlt/cli/target/debug/qlt`, `qdb/cli/target/debug/qdb`, and
`qcp/cli/target/debug/qcp`. The exact [QLT evaluator](../qlt/src/permutation.rs)
and [QCP profiler](../qcp/src/logical.rs) build with the Qleisli library.
Keeping the development manifests in `cli/` lets Cargo include those sources
in the parent Qleisli package. Each workspace has `publish = false` while
its public interface is being developed.

Select the checker with `QLEISLI_KERNEL` or `--lean-kernel=PATH`.
The following examples use the standalone binaries directly.

```sh
cases=tests/fixtures/authoring_sessions/analysis-v033
qlt/cli/target/debug/qlt "$cases/first-source"
qlt/cli/target/debug/qlt "$cases/simulation" --format=json
qcp/cli/target/debug/qcp "$cases/first-source" --entry=main::flip --nat=n=3
```

## QDB workflow

The [v0.3.5 experiment](EXPERIMENT.md) implements a bounded part of the
workflow below. The operator on the right is an independent CLI argument.
The [recorded comparison](../tests/fixtures/authoring_sessions/analysis-v035/README.md)
separates model proposals, enumeration, exact witnesses and offline replay.

QDB translates an identified, checked `.qli` definition or IR artifact and its
requested `qontract` into an exact Lean obligation. The deterministic path
reports the obligation, source/IR provenance and any kernel-checked proof or
witness. An invalid source or IR gets the ordinary rejection with diagnostic
context. Missing evidence, blocked proof search and a checked counterexample
have distinct outcomes.

### Reconstructing the first exact obligation

Start with closed static instances of transparent finite unitary bodies on
the same ordered input and output basis, with at most two Bit leaves. Preserve
Unit nodes, tuple grouping and written order. The first replay accepts identity,
H, X, Z, sequential composition and tensor, using exact R₃ coefficients via
their embedding in the [QPTL circuit model](QPTL-PLAN.md#scope-and-mathematical-contract).
Reject graphs that cannot be decoded into that fragment and provisionally
charge at most 8,192 expanded nodes per replay. Start with H; H compared with
identity and X; Z; X; Z compared with that same identity.

Independently decode the actual accepted bytes with the bound request and
reconstruct the typed gate and wire graph. Check all used dependency and
provider identities. Form the obligation by comparing the graph's exact
denotation with the independently requested operator in that same basis.
Each reconstructed goal includes its reviewed definitions, types and ordered
assumptions. Check the returned proof against that reconstruction and the
release-bound proof environment. Check a negative witness by evaluating both
entries at its exact row and column. A source map identifies coordinates in
the original inputs and may be absent for an artifact-level replay.

| Replay case | Required outcome |
| --- | --- |
| H; H on the declared Bit basis, compared with identity | Accept the proof of the reconstructed equality. |
| X; Z; X; Z on that basis, compared with identity | Replay an exact phase witness at row 0, column 0 (`-1` versus `1`). |
| Valid proof for a substituted or weakened proposition | Refuse it for the requested claim. |
| A different valid artifact or static instance, including identical entry spelling | Refuse the subject binding before crediting a proof. |
| Stale dependency or contract evidence | Refuse the evidence binding, even if the supplied term checks on its own. |
| Missing source map | Retain the artifact-level result with IR locations. |

The report covers the accepted artifact. Source-level correspondence requires
the separately checked obligations in [#356](https://github.com/MGYamada/Qleisli/issues/356),
[#627](https://github.com/MGYamada/Qleisli/issues/627) and
[#636](https://github.com/MGYamada/Qleisli/issues/636). An arbitrary-N QPTL
theorem can be replayed in its own Lean model. Connecting it to a source
`const N` family requires a checked mapping of instances and premises.

The [v0.3.6 development examples](../tests/fixtures/authoring_sessions/analysis-v036/README.md)
exercise [ordered replay](EXPERIMENT.md#ordered-replay) with `--exact`.
The two broken cases have Lean-checked entry inequalities. The corresponding
corrected cases have proofs of the requested QPTL equations. The same host
can inspect either case without a provisioned proof environment.

### Optional Thinking replay

Only explicit `qleisli debug --thinking` can call a configured model API.
Give the model the minimal obligation data and let it propose allowlisted
QPTL tactics. Use a bounded isolated worker and check the result against the
original proposition, assumptions and artifact. Reject unapproved imports,
worker I/O requests, new axioms, `sorry` and unsafe proof bypasses. Record the
proof environment, attempt limits and checked result. Only the explicit debug
experiment may generate these attempts. Build, test, ordinary debug and
production checking follow their usual paths and never consume the model's
proposal as authority or modify the program through this experiment.

Automated integration and release qualification run the deterministic baseline
and replay redacted captured attempts with networking disabled. Exercise an
accepted attempt for the original goal, an unsupported tactic or worker
capability, and a proof of an altered proposition that must be refused. Record
live-attempt provenance and replay provenance separately. An offline run needs
only the captured inputs and the pinned proof worker. QDB Thinking is
[#457](https://github.com/MGYamada/Qleisli/issues/457). The v0.4.0 compiler
experiment `qleisli think` [#746](https://github.com/MGYamada/Qleisli/issues/746)
and deterministic certified qRAII
[#747](https://github.com/MGYamada/Qleisli/issues/747) keep their own inputs,
outputs and schedules.

## Release sequence

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.5 | Connect one finite exact QPTL obligation to the deterministic `qleisli debug` path. Add the experimental `--thinking` path and the optional pinned proof worker interface. | Replay one checked proof and one undecided obligation. Confirm ordinary debug stays offline. Test missing credentials, malformed suggestions, changes to the goal and exhausted budgets. Compare bounded attempts with the deterministic baseline. |
| v0.3.6 | Add structured obligation reports and exact phase and axis mismatch witnesses. Improve source and IR navigation. | Replay a broken and corrected pair with Lean. Reject changed source map, contract, dependency, witness or artifact identity. Show a diagnostic with only an IR location when the source map is absent. |
| v0.3.7 | Add QLT failure navigation, bounded cleanup and residual/reference diagnostics, and repair context for authors. | Navigate a QLT failure to the original assertion and bound obligation. Exercise a pair with equal measurement marginals and different residual or reference behavior. Record the assurance and premises of each supported witness. |
| v0.3.8 | Use QCP artifact links to trace the reported circuit region. Harden replay, optional installation and fault handling for the proof worker. | Exercise unavailable or incompatible proof dependencies, timeouts, isolated tactic execution and redacted traces. Confirm the matching native install can check and run with the ordinary verifier alone. |
| v0.3.9 | Produce an integrated QDB candidate for the v0.4.0 acceptance review. Replay the deterministic workflow and the opt-in Thinking experiment from that candidate. | Audit outcomes, identities, toolchain versions, work limits, packaging and the QLT/QCP handoffs. Record supported, missing-evidence and inconclusive cases in the QDB tracker. |

## v0.4.0 flagship acceptance

The v0.3.9 candidate traces the phase-mutated QFT2 assertion into QDB. Rebuild
the equality obligation from that mutant's accepted bytes and the original
exact DFT reference, then replay the specific mismatched entry. Preserve the
original QLT assurance and verify the candidate, instance, request, artifact,
reference and profile identities. Replay the opt-in Thinking experiment
separately.

In v0.4.0, repeat the deterministic workflows against the integrated Core
and the selected public contracts. Confirm that the obligation reports,
Lean-checked witnesses, source navigation and work limits meet the QDB
acceptance criteria. Track Thinking mode under its experimental criteria.
[QDB #51](https://github.com/MGYamada/Qleisli/issues/51) ·
[Thinking experiment #457](https://github.com/MGYamada/Qleisli/issues/457) ·
[Suite reference](../docs/src/reference/packages-and-artifacts.md#observation-tools)
