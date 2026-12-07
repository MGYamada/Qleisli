# Qleisli analysis tools through v0.3.9

The v0.3.x work prepares three commands for the v0.4.0 flagship.
[QLT](../qlt/PLAN.md) and [QCP](../qcp/PLAN.md) complete their bounded scopes
by v0.3.9. [QPTL](QPTL-PLAN.md) delivers `unitary_equiv` in v0.3.2–v0.3.4.
This plan covers `qleisli debug` with Lean 4 and mathlib and the opt-in
Thinking mode in v0.3.5–v0.3.9. The deterministic QDB workflow reaches an
integrated candidate in v0.3.9 and receives its final acceptance review in
v0.4.0.

## Shared release decisions

- Start on the checked interfaces of v0.3.x. Define shared subject identity and
  a draft report envelope early, using [#105](https://github.com/MGYamada/Qleisli/issues/105)
  and [#106](https://github.com/MGYamada/Qleisli/issues/106). Bind source,
  dependencies, static arguments, independently requested contract, actual
  artifact, toolchain, analysis profile and evidence.
- Keep diagnostics attached to their actual artifact and evidence. Report a
  source span only when the source map is valid. The Mathlib-free Core verifier
  makes production acceptance decisions.
- The [roadmap](../ROADMAP.md) follows this implementation sequence. The
  [v0.3.2 report draft](../docs/src/reference/packages-and-artifacts.md#v032-analysis-prototypes)
  records the shared prerequisites. The
  [closed-program bridge](https://github.com/MGYamada/Qleisli/issues/442)
  remains the shared dependency for distribution tests.
  The [v0.4.0 umbrella #61](https://github.com/MGYamada/Qleisli/issues/61) owns
  revalidation against the new Core in [#382](https://github.com/MGYamada/Qleisli/issues/382).
  [#232](https://github.com/MGYamada/Qleisli/issues/232) owns the public CLI freeze.
- Place these tools on the matching Qleisli release train. Verify the matching
  compiler, verifier, assembled artifacts and documented interfaces together.
  The optional proof environment uses release-bound dependencies.
  [Release train #230](https://github.com/MGYamada/Qleisli/issues/230)

## Development Cargo environments

[QLT](../qlt/cli/Cargo.toml), [QDB](cli/Cargo.toml), and
[QCP](../qcp/cli/Cargo.toml) each have a separate Cargo workspace, lockfile,
toolchain pin and default `target/` directory. The development executables
are all version `0.3.2` and provide help and version output. Each workspace
can be copied and built independently with the pinned Rust toolchain.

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

## QDB workflow

QDB translates an identified, checked `.qli` definition or IR artifact and its
requested `qontract` into an exact Lean obligation. The deterministic path
reports the obligation, source/IR provenance and any kernel-checked proof or
witness. An invalid source or IR gets the ordinary rejection with diagnostic
context. Missing evidence, blocked proof search and a checked counterexample
have distinct outcomes.

Only explicit `qleisli debug --thinking` can call a configured model API.
Give the model the minimal obligation data and let it propose allowlisted
QPTL tactics. Use a bounded isolated worker and check the result against the
original proposition, assumptions and artifact. Reject unapproved imports,
worker I/O requests, new axioms, `sorry` and unsafe proof bypasses. Record the
proof environment, attempt limits and checked result. Redact secrets and keep
a deterministic offline replay path for captured attempts. A live model call
has its own provenance. [Thinking experiment #457](https://github.com/MGYamada/Qleisli/issues/457)

## Release sequence

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.5 | Connect one finite exact QPTL obligation to the deterministic `qleisli debug` path. Add the experimental `--thinking` path and the optional pinned proof worker interface. | Replay one checked proof and one undecided obligation. Confirm ordinary debug stays offline. Test missing credentials, malformed suggestions, changes to the goal and exhausted budgets. Compare bounded attempts with the deterministic baseline. |
| v0.3.6 | Add structured obligation reports and exact phase and axis mismatch witnesses. Improve source and IR navigation. | Replay a broken and corrected pair with Lean. Reject changed source map, contract, dependency, witness or artifact identity. Show a diagnostic with only an IR location when the source map is absent. |
| v0.3.7 | Add QLT failure navigation, bounded cleanup and residual/reference diagnostics, and repair context for authors. | Navigate a QLT failure to the original assertion and bound obligation. Exercise a pair with equal measurement marginals and different residual or reference behavior. Record the assurance and premises of each supported witness. |
| v0.3.8 | Use QCP artifact links to trace the reported circuit region. Harden replay, optional installation and fault handling for the proof worker. | Exercise unavailable or incompatible proof dependencies, timeouts, isolated tactic execution and redacted traces. Confirm the matching native install can check and run with the ordinary verifier alone. |
| v0.3.9 | Produce an integrated QDB candidate for the v0.4.0 acceptance review. Replay the deterministic workflow and the opt-in Thinking experiment from that candidate. | Audit outcomes, identities, toolchain versions, work limits, packaging and the QLT/QCP handoffs. Record supported, missing-evidence and inconclusive cases in the QDB tracker. |

## v0.4.0 flagship acceptance

The v0.3.9 candidate records a replay that traces a failed QLT assertion
into QDB and runs a QLT resource assertion against the same QCP metric and
subject. It also records a separate replay of the opt-in Thinking experiment.

In v0.4.0, repeat the deterministic workflows against the integrated Core
and the selected public contracts. Confirm that the obligation reports,
Lean-checked witnesses, source navigation and work limits meet the QDB
acceptance criteria. Track Thinking mode under its experimental criteria.
[QDB #51](https://github.com/MGYamada/Qleisli/issues/51) ·
[Thinking experiment #457](https://github.com/MGYamada/Qleisli/issues/457) ·
[Suite reference](../docs/src/reference/packages-and-artifacts.md#observation-tools)
