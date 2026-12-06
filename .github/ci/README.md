# CI scheduling and evidence

The canonical [constitutional CI specification](../../CONSTITUTIONALCI.md)
defines record continuity, fixed proof verification, scoped release evidence
and their limits. This file supplies the shared execution and scheduling procedure.
`CONSTITUTIONALCI.md` is ordinary maintained documentation with an explicit
docs-only classification; it has no protected-text hash or separate approval gate.

Develop and validate locally using the shared check groups below. Hosted CI
runs on every branch push, on pull requests when opened, updated or reopened,
and on `v*` tag pushes. Manual Issue-completion and release checks remain
available. Record candidate Issues, their acceptance evidence, remaining
obligations and exact commit in the PR when verifying completion. Related fixes
may proceed in parallel and share one PR or checkpoint; do not close an Issue
until its own criteria and the selected checks succeed. Unrun, cancelled or
skipped required work is not success, and new source changes invalidate an old
result.

For an explicit manual PR-completion checkpoint, run on the candidate branch with
`completion_pr` and `completion_issues`. The size gates fetch read-only GitHub
PR metadata, require its actual head to equal the workflow's exact checkout,
and count the cumulative Git diff against its base. A changed head or missing
metadata fails closed. No API diff summary or last-commit comparison supplies
the counts. Automatic PR checks also retain the cumulative PR diff and exact
event identity. Fixture growth and stable required contexts remain enforced.

Manual Issue checks on `main` require `completion_issues` as comma-separated
positive numbers (for example `29,69`) and an exact reviewed `release_base`.
The selected comparison base also reaches the constitutional continuity check
for push, PR and manual runs. The Issue field records intended completion,
not an automatic close or proof of criteria. Release-tag checks and explicit
scoped release-readiness validation remain available, with their existing full
proof, package, installation and exact-commit gates. Neither this scheduling
policy nor a green run authorizes merging, tagging or publication. Each run
uses a unique concurrency group; push and PR runs both execute, and later
events do not cancel existing runs.

`profiles.json` selects docs-only versus executable validation conservatively.
Executable, proof, normative and unknown changes still run every selected suite.
`ci_profiles.py` separately selects proof maintenance without treating tests as
proof evidence. Required contexts aggregate all selected suites against the
exact checkout; missing/unknown lanes and failed/skipped selected jobs reject.
Dependency archive misses take the same validation path. Cargo `target`, Lean
project outputs and prior validation reports are never cached.

The `changes` job checks schema and admitted-guarantee source identities before
scheduling executable validation. Stale records fail this inexpensive gate
before Rust, native and distribution builds start. The independent
`current-proof-records` workflow can still regenerate and verify those records.
Rust and distribution aggregation start only after successful selection and
source preflight. The required contexts still report a failed preflight.
The primary Rust lane pins Rust 1.99.1. The separate 1.85.0 lane verifies the
Cargo compatibility floor. Each Rust producer runs strict Clippy before native
preparation and test execution. The canonical lint/research verification remains
in its complete validation plan and retains its source-bound receipt.

The v0.3.0 full-profile and scoped release-readiness gates also require
**`check-julia`** and **`check-qptl`** in the main workflow. Julia 1.13.1
instantiates `julia/Project.toml` in an isolated load path and runs
`julia/test/runtests.jl`. The QPTL job uses its pinned Lean 4.35.0/mathlib
environment, builds the library, and runs the tactic regressions in
`QPTLTests.lean`. Both workflows audit the compiled QPTL declarations and
run a negative regression for a private project axiom. The standalone
path-filtered `qptl.yml` provides focused feedback. The release gate uses the
same-run `check-qptl` release receipt. A skipped, failed or absent selected
job rejects all stable required contexts and release readiness. These checks
are regression/proof-build evidence, not constitutional guarantee admissions.

`check-lean` also builds the application proofs in `lean/qptl-application`
when the proof lane builds mathematical models. They combine the original
runtime-tape theorem with QPTL's coherent-sum law, and actual protected Raw
dispatch with its exact compute/use/uncompute square. The original pure Raw
program proof then replaces both certified and protected clean scopes with
their logical actions in the checked event order. These live in a separate Lake
workspace. It reuses the same pinned Mathlib packages after the
constitutional proof replay. The canonical proof workspace and native
checker keep their existing dependency manifests.

Cargo builds and documents without a native checker. Ordinary Rust tests that
need it use `cfg_attr(not(qleisli_native_tests), ignore = ...)`, with the explicit
`native-kernel gate: requires QLEISLI_KERNEL` reason. `build.rs` enables only this
test cfg when a nonempty `QLEISLI_KERNEL` is selected, and changing that variable
invalidates Cargo's build-script result. Selecting a missing or incompatible
checker must fail the enabled tests. Production acceptance never falls back.
The shared Rust and MSRV test commands run through `scripts/run_kernel_tests.py`,
which requires an executable selection and rejects conditional native skips or
an empty test run. Dedicated generated-fixture/Python-oracle tests and deferred
stress tests retain their separate schedules and explicit ignore reasons.

PRs with **100,000 or more added plus deleted text lines** are forbidden. The
human-authorized exception is only the existing `MGYamada/Qleisli#307`; it does
not cover later PRs, branches or repositories. `scripts/check_pr_size.py` counts
the exact event head against the unique merge base of its exact base/head,
using Git `--numstat -z --no-renames`. A move counts as deletion plus addition.
Both size gates read the compared objects through an empty bare repository.
Git detects text and binary from the blobs without candidate, checkout, local,
user, or system attributes. Binary records are reported separately. The
first `changes` check binds repository/PR number, merge ref and both merge
parents to the workflow context, rejects missing/malformed/shallow data, and
runs before suite selection. Failure of `changes` fails the existing required
contexts. Non-PR push/manual runs report the PR rule as not applicable;
manual PR completion retains the API-bound exact base/head and cumulative gate.
No claim is made that local JSON authenticates GitHub or that this installs
branch protection; enforcement-code changes still require review.

Before creating a later PR, run `python3 scripts/check_pr_size.py --base BASE_SHA
--head HEAD_SHA` with complete history and full commit hashes. Local preflight
has no exception and counts committed changes only; repeat it after committing
the final tree. Splitting reviewable work must retain every required check and
protected source, proof, evidence and history; deleting them to shrink a PR is
not authorized by this rule.

## Reviewable current proof records

The separate `current-proof-records` workflow prepares reviewable proof metadata
for an exact clean checkout of `codex/beta-finite-adts`,
`codex/beta-ordinary-adts`, `codex/beta-typed-ordinary-runtime`,
`codex/beta-qmatch`, `codex/beta-qmatch-arm-body`, `codex/beta-qmatch-three-calls`,
`codex/beta-qmatch-op-slots`,
`codex/beta-qmatch-duty-forest`,
`codex/beta-qmatch-instrument-composition`,
`codex/beta-qmatch-source-flow`,
`codex/beta-qmatch-child-runs`, `codex/beta-qmatch-primitive-code-flow`,
`codex/beta-qmatch-output-codes`, `codex/beta-qmatch-caller-action`, `codex/beta-qmatch-selection-flow`,
`codex/beta-qmatch-selection-input-action`,
`codex/beta-qmatch-composed-body`,
`codex/beta-qmatch-packed-output`,
`codex/beta-qmatch-adjacent-observing`, `codex/beta-qmatch-finite-rows`, `codex/beta-qmatch-ordinary-phis`,
`codex/beta-qmatch-history-ids`, `codex/beta-qmatch-measurement-values`,
`codex/beta-qmatch-arm-refinement`,
`codex/beta-qmatch-branch-refinement`,
`codex/beta-qmatch-structural-refinement`,
`codex/beta-qmatch-sparse-history`,
`codex/beta-qmatch-selection-recursion`,
`codex/beta-qmatch-general-calls`,
`codex/beta-qmatch-source-call-return`,
`codex/beta-qmatch-selection-proofs`,
`codex/beta-qmatch-basis-events`,
`codex/beta-qmatch-gram-routing`,
`codex/beta-qmatch-forward-tape`,
`codex/beta-quantum-runtime-types`,
`codex/beta-runtime-static-bindings`,
`codex/beta-64-rectangular-nominal-meaning` or
`codex/beta-64-declared-meaning`, `codex/beta-29-hierarchy-ctrl`,
`codex/beta-303-ordered-access`,
`codex/beta-70-scoped-workspace`, `codex/beta-70-resource-candidate`,
`codex/beta-70-target-routing`, `codex/beta-70-bits-workspace`,
`codex/beta-30-structural-rust`, `codex/beta-30-word-coordinate`,
`codex/beta-70-30-integration`, `codex/beta-30-structural-resources`,
`codex/beta-215-inline-coherent-arms`, `codex/beta-76-original-static-fold`,
`codex/beta-29-original-access`, `codex/review-679`,
`codex/qleisli-030-stable`, `codex/v031-follow-up` or
`codex/rinf-lean-normalization-339`.
The cumulative comparison uses checked `main` commit
`38553188dac398f8fe449357c097e6c6a6f0d096` for `codex/v031-follow-up` and
`9c95864cf85c602efa261ecfa81bb704cdf3747c` for
`codex/rinf-lean-normalization-339`. Each branch must include its checked
base. The standard change and fixture budgets apply to each diff.
The selected branch and workflow source must agree. On pushes, the producer
first records the schema and scoped-guarantee source identity checks. Matching
records finish this bootstrap workflow at that point. Stale records and manual
dispatches run the complete fresh verification and proposal generation below.
Required ordinary CI retains its own executable checks and proof-lane policy.
When regeneration is required, the runner first builds the native package and
then the mathematical package from the same checkout. Each cold build has a
25-minute preparation step. The runner retains the native build log with its
commit. The registry rechecks both builds, audits both packages and runs its
fresh kernel replay and schema export within its existing deadline.
The producer runs the full reductions and fixed protected-output comparisons before
proposing changes to the schema registry, three current-evidence records and the
derived current continuity snapshot. Its full command streams and five-file
patch are uploaded as a distinct artifact;
failed or incomplete verification produces no successful patch. The checkout is
restored before publication of the proposed files. Historical admissions,
protected meanings and the alpha build observation remain unchanged.
The mutable current extraction retains actual checker implementation dependencies.
Its refresh must pass the existing fixed Raw projection against the immutable
reviewed snapshot, preserving all protected meanings and original-subject bindings.
The fixed review outputs still require byte-for-byte equality. An old current
extraction cannot stand for a changed checker closure.

This producer runs independently when stale evidence prevents ordinary source
checks. It does not satisfy required CI, create a release receipt, commit changes
or close an Issue. Review and apply its patch, then run ordinary required CI on
the resulting commit. Local resource failures remain failed observations.

## Optional native test-driver consolidation

The experimental `run_native_ci.py --shared-drivers` option implements the
bounded driver slice of [#223](https://github.com/MGYamada/Qleisli/issues/223).
It prepares one fresh executable for the eleven existing driver commands,
then each original test explicitly selects its driver and runs its original
inputs, assertions and independent Python/Rust oracles. The generated original
Lean bodies retain exact byte identities. Preparation reports
`prepared-not-executed`; compilation alone supplies no successful test result.
The other comparison commands keep their ordinary execution path.

Preparation records/checks complete invocation inputs before and after the
build. Every selection binds all project Python generation code, the task and
check manifests, freshly regenerated original Main bytes, current native
source/library products/toolchain and actual executable bytes. The full runner
retains its complete source checks; testcase payloads and independent oracles
always run freshly. Missing, unknown, incomplete,
stale or altered explicit selections fail without fallback. Without a shared
selection, a standalone driver compiles freshly. Old prototype records reject.
This shares compiled test code
only within an invocation; it caches no test results or cross-run executables.

The default runner and hosted workflows continue to use fresh standalone
drivers pending equivalent execution, coverage and representative timing/shadow
evidence. The 73-group/116-command manifest, cases, seeds, timeouts, work limits,
actual-definition proofs, policy audits and full release/manual replay remain.
Use the existing clean-checkout and pinned-tool requirements, for example:

```sh
python3 scripts/run_native_ci.py --shared-drivers --output "$qleisli_validation_dir/native-shared"
```

The **Compare native regression drivers** workflow runs a paired experiment
on pull requests that change the harness and on manual dispatch. Run it locally
after building the pinned native checker and fetching Cargo dependencies:

```sh
python3 scripts/shadow_native_drivers.py --first standalone --workers 4 --output "$qleisli_validation_dir/shadow"
```

Both arms run the same eleven driver selectors, adding `--record` where
needed. The paired experiment passes `--shadow-small` to both QFT variants,
QFT graph and QPE. QFT circuits and graphs use up to three qubits. QPE uses
up to two target and three precision qubits, including in the dense oracle.
Both arms use the same cases, independent oracles, pinned toolchain, prepared
kernel library and host compiler.
The comparison checks generated driver source, reported decisions, oracle
results and the original emitted QIRF files. Each observation report must name
the binary selected in its own arm, and its companion must repeat the same
bindings. The Lean and Rust observations are compared across arms. Full per-arm
logs retain timings and binary identities. The shared arm's elapsed time includes
bundle preparation. The report records common preparation separately, and
GitHub run and job timestamps give the initial queue time.
PR runs start with the shared arm and use the routine runner's four workers.
Manual runs can start with either arm and select one, two or four workers.
Both arms use the same worker count. The required native
suite continues to run its complete manifest independently.

Named local `--task` reproduction retains explicit omitted-group reporting;
hosted comparisons still require every group. Driver selectors and records are
test interfaces only, not production acceptance paths, proof discharges or
release approval. The exact/finite comparison reports identify the actual
native Lean production authority; their Rust implementations remain independent
comparators and untrusted host computations.

## Size budgets

The maintainer requested recurrence protection for generated fixtures. The
configured operational budgets in `size-budgets.json` are **150 MiB
(157,286,400 bytes)** and **20,000 files** for all fixtures, and **100,000 added
fixture text lines per PR**. Exact limits are allowed; exceeding any limit
rejects. Only canonical `MGYamada/Qleisli#307` has the existing PR-growth
exception. It never waives total bytes or files. The separate whole-PR rule
rejects 100,000 or more added plus deleted text lines. Raising a budget
requires explicit human instruction; changing config, adding an ignore rule,
relocating or compressing required records to evade a budget is unauthorized.
Keep protected sources, proofs, counterexamples, notices and historical evidence.

`check_fixture_budget.py --hosted` runs in `changes` before suite selection.
Totals count the exact checkout Git tree, using uncompressed **stored blob
sizes per path**, including dotfiles and repeated content. Symlinks, gitlinks,
missing roots and malformed data reject. Canonical Git LFS pointer fixtures
reject without fetching external payloads. Stored archive bytes are counted;
expanded archive contents and external payloads are not measured. PR additions
use the event's exact base/head and unique merge base with no rename detection;
moves into a fixture path count as additions. Binary changes are reported
separately, and deletion counts cannot offset additions. Non-PR push/manual
runs still check committed totals. The existing required contexts reject gate
failure.

Agents must run `python3 scripts/check_fixture_budget.py` before committing
fixture generation. This local preflight counts **every** working fixture file,
including ignored/untracked files, dotfiles, caches and hardlinked paths. It
never follows symlinks and rejects special, unreadable and missing HEAD/index
fixture files; staging a deletion cannot hide it before its reviewed deletion
is committed. Do not delete records automatically to satisfy the budget.
Local inspection is not an atomic filesystem snapshot: rerun after generation
and immediately before committing. It cannot prevent writes after inspection;
the committed CI gate checks the final immutable tree.

For already committed inputs, prefer exact immutable Git commit/path/hash
references and focused changed-file or command evidence over repeated complete
inventories or source snapshots. Preserve required first-source, failure and
counterexample records.

The maintainer authorized lossless consolidation of the historical common-AST
implementation packet and, on 2026-10-10, seven historical frontend validation
log groups after reference and budget preflight. Each
`*.archive.json` manifest binds the entire original inventory to the original
Git commit; `check_fixture_archives.py --git-baseline` compares every byte and
executable mode in CI. It rejects omitted, duplicate, nonregular, changed and
out-of-prefix members. Each archive has an additional 150 MiB expanded-content
and 18,000-member ceiling. This archive check supplements the stored-size gate;
it does not waive budgets or authorize future automatic record deletion.
Current executable fixtures remain ordinary files; historical member references
remain recoverable from the archive and Git. Archive checks never run records.
Keep routine validation output outside `tests/fixtures`; retain focused first
sources, counterexamples and changed-result evidence instead of copying complete
logs or source inventories for each toolchain. Consolidating another historical
group requires checking its current consumers and exact original inventory.

The two maintained current inventory/coverage views use only their explicit
`.json.xz` paths through `scripts/current_metadata.py`: one CRC64 XZ stream,
16 MiB stored/decoded limits, 64 MiB decoder memory, and deterministic preset 6
with a 4 MiB writer dictionary. Plain/gzip siblings and other codecs reject.
Immutable-Git reference inspection reads the exact selected XZ blob. It refuses
a historical gzip current-view HEAD explicitly, rather than omitting decoded
fixture edges; its matching historical checker remains in Git. Base comparisons
still use path-only trees. No historical metadata or proof result is rewritten.

Fixture retention separates live test inputs/expected outputs and their source
maps from historical validation/provenance. Keep authoring first sources and
observations, active inputs, protected constitutional records and notices. A
reviewed historical log group may use the existing lossless archive format:
retain every original byte and mode, the complete inventory, exact source commit
and SHA-256, and run `check_fixture_archives.py --git-baseline`. An archive is
inert evidence; it never supplies a passing test or proof. Do not archive an
active consumer's inputs or execute archived commands.

`check_fixture_references.py --hosted` runs before lane selection. It reads the
exact event checkout's Git blobs and rejects new fixture paths with no rooted
test/script reference or transitive manifest reference. Manifest-only cycles
and self-declared approval are insufficient. The reviewed pre-retention tree
`22dccc5bdbf62f802f12fe7ce457132ae51e036d` is a historical baseline, not a claim
that every old file is consumed; new paths are checked on pushes and PRs.
Additions since the event's exact PR base or previous push are checked too,
so reintroducing a removed historical path cannot evade the gate.
No exception allow-list is installed. Dynamic consumers need an explicit,
reviewed reader rule with regressions; a source project's directory reference
does not retain unrelated logs. This static check establishes retention
reachability, not actual execution, assertion coverage or semantic authority.
The inspector memoizes only immutable path-component tuples within its process,
bounded to 32,768 plain strings of at most 4,096 characters. String subclasses,
longer strings and other PathLike values still receive the complete ordinary parse. Every Git snapshot,
reference edge and final decision is checked afresh; no file, graph or passing
result is cached. The [bounded first study](../../tests/fixtures/authoring_sessions/ci-rust-parallel-v030/reference-parts-first.json)
compares the original and initial prototype on the same immutable snapshot:
34.43 and 17.89 seconds, with all 9,986 reached paths equal. This is a warm macOS
Python 3.14 observation, not a hosted full-CI speedup claim or semantic proof.
The [first subclass counterexample](../../tests/fixtures/authoring_sessions/ci-rust-parallel-v030/reference-input-first.json)
retains the original match and the initial optimization's unhashable-input failure.
Keep both size ceilings unchanged and run the ordinary immutable-tree budget
gate after reviewed consolidation.

`--base BASE_SHA --head HEAD_SHA` gives a committed local fixture preflight,
with complete history, exact hashes and no PR-growth exception. Whole-PR
preflight remains a separate required check. Put new `--report` output outside
`tests/fixtures`; existing destinations are refused, including hardlinked files.
An internal report could invalidate its own measured totals.
Policy fields, ceilings and the single exception are validated; hosted policy
bytes must match the counted commit. No environment variable or candidate
record can raise a cap or choose a PR exception. Offline environment/JSON
can simulate the caller but cannot authenticate GitHub provenance. Reports
are small external observations, not new fixture snapshots or release approval.

Constitution, governance records, constitutional fixtures and Reference changes
select the full policy-risk lane. Each selected documentation job also checks
the adopted constitutional identity, historical candidate evidence, pending
ledger, separately adopted initial interpretations and scoped admissions. PR completion checks compare
the available event base; the separate tag/readiness gate requires complete
scoped acceptance and exact-candidate validation evidence. This is the first identity-enforcement
component of #141, not complete interpretation/proof/artifact enforcement.
Human decisions and changes to enforcement code or workflows still need review.

Edition coverage distinguishes filesystem projects from exact historical
experiments, including refused filesystem authoring attempts.
`scripts/edition_history.json` pins the original routed
control experiment, generator, 42 sources and 14 unused manifests. The generator
passed source strings directly to `ParsedProgram`; its malformed manifests were
never filesystem-admission evidence. The checker preserves those bytes and
reports them separately. It also pins the operation-application study's
first invalid manifest, source and actual CLI refusal; its separately corrected
second attempt receives ordinary edition coverage. Changed or additional inputs do not inherit this
classification; ordinary projects still require a valid schema-2 manifest.

The live v5 ledger retains the v4 separation of append-only admitted identities
from current evidence bindings and adds the human-adopted, pending EXACT-2026-01
supplement across QS, PR and RS. Explicit code registrations bind reviewed human events and exact
proposal entries; fixed verifier profiles name their precise identity coverage.
Candidate JSON cannot register an approval, select executable commands or omit
an existing guarantee. Trusted-base checks preserve earlier entries across
schema migration and append, while current source/proof evidence may refresh.
`check_constitution.py --verify-lean` dispatches every selected fixed profile
against one ledger/evidence snapshot and rejects replacement during checking.
No new guarantee or full constitutional discharge follows from this migration.

The scoped QS checker validates the separately recorded human admission and
binds two declarations, independent predicates and current proof evidence to
the current Lean source closure. The always-run job checks identities and rejection regressions;
`model`/`full` also compare elaborated types, axioms and the complete Acceptance
and Artifact structure fields after building and auditing the Lean environment.
The fixed continuity extractor additionally compares the actual elaborated
definition/constructor/recursor closure with the separately rebuilt historical
baseline. This permits unchanged-meaning source formatting and theorem proof
maintenance while rejecting witness, decoder or predicate weakening. Current
checker-success types still quantify the actual input bytes and original root;
recorded extraction alone is not a live proof check. Source and evidence records
must remain unchanged throughout replay. The explicit atomic-Bits extension
additionally requires the fixed Lean
basis/artifact embedding and its fixed type/axiom review. Its profile checks
unchanged independent meanings and original-byte/root binding templates,
compiles the transport review, and binds fresh extraction to the current source
revision. The legacy full-expression identity profile remains available.
Other representation changes need reviewed checked transport support; a
candidate cannot select arbitrary proofs, roots or extraction commands.
Historical reviewed meanings remain protected
separately from current implementation evidence. These checks preserve the
recorded admission; they cannot supply the human adequacy judgment or complete
production-wide QS, PR or RS.

## Progressive test-oriented CI (#223)

Lean reduction helpers may live under `QleisliKernel.Tests`. Their explicit
roots must match in `Tests.lean` and `Audit.lean`, and every test module must
be reachable from those roots. Production modules cannot import this namespace;
test reachability cannot satisfy a production module's root requirement. The
same source restrictions and compiled ownership audit cover test declarations,
including private and generated helpers. Test sources use kernel-checked
reductions rather than `#eval` or native proof evaluation.

Concrete runtime static-header, Basis/Nat substitution and signature comparisons
run in `tests/runtime_static.lean` through the existing compiled native harness.
They are executable tests, separate from the general correctness proofs in the
production modules and small header reductions in `QleisliKernel.Tests`.
Expanding a complete symbolic checker for each example is not needed to prove
those general properties; compiled comparison success is not a kernel proof or
source/runtime preservation claim.

| Lane | Selection | Work |
| --- | --- | --- |
| `tests` | Ordinary known implementation/test changes; explicit manual tests | Native kernel build, source/compiled policy and Audit, all native positive/negative/differential comparisons; registry source identity and policy tests. |
| `model` | Changed mathematical proofs or normative contracts | Tests plus Mathlib package build and compiled declaration audit. |
| `full` | Tags, release branches, default manual runs, policy/toolchain/registry changes, retained reduction or equivalence files, missing diff or unknown inputs | Tests plus both packages' proofs, retained reductions/equivalence, fresh kernel/Main replay and rebuilt schema-type binding. |

A change to a file compiled by the retained reduction and equivalence replay
selects `full`. That includes `lean-kernel/Tests.lean` and
`tests/fixtures/hierarchical_prepared_v030/Current.lean`.

Both platform bundle jobs forward this same lane to `package_lean_kernel.py`.
`tests`/`model` build from a fresh copy, audit every native declaration and run
relocated acceptance/rejection tests; `full` also freshly replays both roots.
The packager defaults to `full`, rejects unknown lanes, and records the selected
lane, whether fresh replay ran, source/file hashes and per-command times in its
manifest. `model` describes only the native bundle; mathematical maintenance
still runs in the separate required Lean job. Packaging-policy changes select
`full`. No previous executable or validation output is reused.

Full macOS/Linux jobs also retain native distribution archives and SHA-256 files.
Fresh bundle preparation compiles all library modules in import order, at most
64 modules per command, then builds the complete library target before native
code generation and linking. Each command retains the existing 600-second deadline.
The compiled declaration audit and full-lane replays run on those same fresh
products in the isolated source copy.
`archive_lean_kernel.py` requires a clean commit, matching source/payload hashes
and full fresh replay. It preserves licenses and records the exact source commit
inside the archive. CI artifacts are candidates: publishing GitHub Release assets
still requires all required checks on that same commit. Never relabel artifacts
from a PR merge commit as a different release commit or overwrite published assets.

| Validation obligation | Routine `tests` | Additional `model` / `full` work |
| --- | --- | --- |
| Actual native correctness theorems | Typechecked with native build | Retained; `full` replays compiled kernel/Main independently |
| Mathematical bridges | Source identity only | `model`/`full`: package build and declaration audit |
| Reduction/equivalence examples | Covered native regressions continue | `full`: retained Lean reduction/equivalence files |
| Native execution, original-input protocol and independent oracles | All retained comparison groups, relocated bundle tests | Same required comparisons in heavier lanes |
| Source/compiled policy and forbidden-declaration mutations | Required, including private/generated helpers | Retained in all lanes |
| Schema/release binding | Exact source identity; no proof claim | `full`: rebuilt theorem types and exact-source release assurance |

The native kernel's existing proofs necessarily typecheck in its ordinary
build. Their statements are retained; no theorem is downgraded to a test claim.
The deliberate first step is to remove whole-project Mathlib/reduction/fresh
replay from routine implementation CI, not to delete proofs or complete every
future harness migration. No authority, public acceptance or schema gate moves.
Tests and full validation operate on the same source/toolchain binding. A
registry update changing only `source_revision` uses the exact current-source
identity check without forcing full replay; exported types, domains, enablement
or other registry fields changing (or unavailable/invalid previous data) force
`full`. Both sides are parsed with duplicate-field rejection. This prevents
routine kernel source edits from accidentally selecting full via their required
source-hash refresh.

`validation=tests` is explicitly weaker than release proof validation. Only
`validation=full` (or the forced full tag/release route) satisfies the full
release lane. Rollback is to select `full` in `ci_profiles.py` for all executable
changes; the retained full commands require no reconstruction.

## Local MSRV tool selection

Validate the executable identities before reporting a local MSRV result.
Use `python3 scripts/run_msrv.py clippy --version` and then the same wrapper
for Cargo commands, for example `python3 scripts/run_msrv.py test --test
classical_functions`. It resolves Cargo.toml's MSRV through rustup, explicitly
selects compiler/doc binaries and places matching subcommands first on PATH.
It installs nothing and preserves caller-supplied native/target/work settings.
`rustup run 1.85.0 cargo clippy` can discover an ambient `cargo-clippy` through
Cargo's external-subcommand lookup; Cargo's version alone does not establish
the compiler or Clippy version. Resolve all four executables from the selected
toolchain, inspect their `--version` output, and retain the selected identities
with the command result:

```sh
qleisli_msrv_cargo=$(rustup which --toolchain 1.85.0 cargo)
qleisli_msrv_clippy=$(rustup which --toolchain 1.85.0 cargo-clippy)
qleisli_msrv_rustc=$(rustup which --toolchain 1.85.0 rustc)
qleisli_msrv_rustdoc=$(rustup which --toolchain 1.85.0 rustdoc)
"$qleisli_msrv_cargo" --version
"$qleisli_msrv_clippy" --version
"$qleisli_msrv_rustc" --version
"$qleisli_msrv_rustdoc" --version
RUSTC="$qleisli_msrv_rustc" RUSTDOC="$qleisli_msrv_rustdoc" \
  "$qleisli_msrv_clippy" clippy --all-targets -- -D warnings
```

Use the resolved Cargo with the same explicit compiler/doc selection for tests.
Select an audited native kernel for tests that require acceptance. Keep bounded
validation targets separate by toolchain; incompatible cached compiler artifacts
are a failed invocation, not a test failure or permission to suppress a check.
Qualify earlier mistaken toolchain claims explicitly while preserving historical
records. All-target Clippy, focused tests and complete all-target tests are
different evidence and must be reported separately.

## Corpus runtime visibility

At the maintainer's request, all hosted corpus validation uses `--quick`,
including Issue-completion checks, release tags, release PRs, manual full
validation and release readiness. Exhaustive corpus execution is no longer a
CI or release requirement. Other full-validation, proof, package, installation
and constitutional gates retain their existing scope.

The representative corpus run checks all 88
shipped entries, both X/Y measurements of 20 deterministic representative entries
stratified by source and existing qubit width, six selected type-correct semantic
faults and all rejection cases. It omits the other matrix entries, all additional
protocol probes and 59 semantic faults. The report explicitly names this reduced
mode, selected entries and omitted faults; its success is not exhaustive coverage.
Each actual execution still checks source declarations and obtains fresh native
acceptance. The standalone oracle's explicit `--exhaustive` option remains
available for focused historical replay; CI never selects it. A representative
corpus pass alone is insufficient release evidence.

The checker writes case starts, progress every 64 completed semantic probes,
elapsed monotonic time and completion/failure to stderr with immediate flushing.
Existing stdout summaries and JSON fields remain available; quick reports add
their mode and coverage selections. Progress is diagnostic; only completed
checks and the retained failure report determine success. Full validation
remains separately requested; no corpus sharding is enabled.

## Companion tooling validation

Extract the `qargo`, `qlippy`, `qlifmt` and `qlidoc` binaries into this
repository's root `bin/` directory before testing the companion bundle.
Run bundle and runtime validation using explicit paths to those four files,
which must come from the same checked build.

Before registry publication, validate the companion pairing against the
Qleisli candidate's checked `.crate`. Verify its digest and commit against the
distribution report. Use its extracted source as an explicit Cargo override
for the isolated development build and pass that same source to the companion
bundle verifier. Keep the exact dependency declaration and lockfile. Record
the selected crate, companion revision, native checker and four binaries in
the test evidence. The official distribution checks require the published
registry dependency and supported-host installation.

When executable implementations are available, also extract `qlt`, `qdb` and
`qcp` into this same repository-root `bin/` directory and validate them using
explicit paths. QLT, QDB and QCP remain planned until those implementations and
their checks are available.


The `check-qleisli` job uses the checked package from the same run and a
native checker built and audited from the candidate checkout. Development
builds whose Cargo version is 0.3.0 link the qlirgo source and lock pinned
in `qleisli-companion.toml`. For v0.3.1, the maintained-source audit and
stdlib API jobs run during pre-tag and tagged release checks with the
independently approved companion. The reviewed criteria bind the product
version, Qleisli commit and tree, and the exact qlirgo commit and lock
digest. The core branch checks also run on v0.3.1 pull requests and main
pushes while that release approval is being prepared.
For the aligned v0.3.1 pre-publication pair, qlirgo can pin a lock with a local
Qleisli dependency. Cargo resolves it through the checked crate override
using `--locked`, and the qualification preserves the lock bytes exactly.

The audit runs lint with denied warnings and formatting in check mode under
each maintained manifest in `stdlib/` and `examples/`. Its report records
every input path, excluded source trees, embedded std, tool hashes and the
qlidoc inventory. It also exercises successful checking, denied lint and
format-only failure on disposable inputs.
The v0.3.1 release gate compares the audit with the site input receipt from
the same run and attempt. It checks the package producer digest, exact crate,
original and linked companion locks, and the effective bundled std identity.

The `check-stdlib-api` job independently uses that same pinned companion and
candidate package. It checks the effective bundled `std` with the candidate's
native checker, then runs `qlidoc --stdlib --output-format=markdown`. The job
checks the public module index, generated file digests and full constrained
signatures. Its `stdlib-api-<commit>-<attempt>` artifact contains `markdown/`
and `reference.json`, which binds those bytes to the candidate, the exact
package, the audited kernel, and the locally built companion. The site build
can consume this artifact without waiting for lint or a registry release.

The `check-versioned-site` job consumes the checked stdlib reference and the
Book from the same run. It compiles QPTL and doc-gen4 before generating HTML
in a fresh Lake process with two Lean worker threads. The second build requests
the GitHub source URLs for QPTL and its locked dependencies first to reduce
memory pressure during Git launches. The job checks the Lean and library locks
against the candidate. mdBook renders
the stdlib Markdown beside the generated QPTL HTML. The job serves the release
under `/Qleisli/v<version>/`, checks both API entries, a commit-bound theorem
link and a nested Mathlib page, then rehearses a later main Book deployment
with the release payload preserved byte for byte.

The main Pages publisher composes its archive with each checked release in
the current Pages mirror. The release-site artifact supplies the verified
input for the separately qualified release promotion. Ordinary main pushes
carry forward the retained releases alongside the moving root Book.

## Native comparisons (#206)

The native-acceptance task also replays the frozen 799 artifact/request pairs
in explicit `R_3` and `R_infty` domains. Every originally accepted pair
requires a fresh Lean check of canonical inclusion. The runner checks that
the inclusion handle retains the original artifact, request and live Raw
view. Process and protocol failures fail the comparison.

The same task tests the kernel's bounded request stream. It compares each
framed decision with the response from a fresh single-request process and
checks that replies arrive before input closes. It also exercises truncated
frames, oversized frames, and the 256-request limit. On Unix the ordinary
project compiler probes an empty stream before its first native verification.
An older kernel's explicit usage response selects single-request transport.
Framed replies must pass the same request digest and typed checks. The
compiler waits for a clean stream close before returning a result.

Local reproduction uses the same command manifests as hosted checks:

```sh
python3 scripts/ci_profiles.py --checks ci-preflight --plan
python3 scripts/ci_profiles.py --checks source-contracts --compiler /absolute/path/to/qleisli --plan
python3 scripts/ci_profiles.py --checks rust-msrv --plan
python3 scripts/run_native_ci.py --plan --task lean-observation --task lean-streamed-instrument
qleisli_validation_dir=$(mktemp -d)
python3 scripts/ci_profiles.py --checks ci-preflight --output "$qleisli_validation_dir/preflight"
python3 scripts/ci_profiles.py --checks source-integrity --output "$qleisli_validation_dir/integrity"
python3 scripts/ci_profiles.py --checks repository-integrity --output "$qleisli_validation_dir/repository"
python3 scripts/ci_profiles.py --checks source-contracts --compiler /absolute/path/to/qleisli --output "$qleisli_validation_dir/contracts"
python3 scripts/ci_profiles.py --checks rust-latest --output "$qleisli_validation_dir/rust"
python3 scripts/ci_profiles.py --checks rust-latest-lint-research --output "$qleisli_validation_dir/lint"
```

Historical source consumers use explicit current-source mappings. The phase-layout
first project remains immutable; `current_source_fixtures.py --check` validates
its registered migration chain and records the selected source hashes before
calling the supplied compiler. It propagates compiler refusal and rejects missing
or changed mappings without falling back to the historical source.

The groups live in `source-checks.json`, with applicable producer lanes, required
tool versions, prerequisites, preparation groups and per-command timeouts.
The internal runner accepts `--partition differential` or `--partition remaining`
only with the complete `rust-latest` or `rust-msrv` group. Each selection keeps
fresh native preparation, its existing whole-command guard and complete test
harnesses. Plans and results retain the canonical command list, selected indices
and omitted indices. A successful partition does not complete the Rust suite.
Without that explicit option, the existing complete group runs unchanged.
Hosted Rust validation runs these two partitions on separate Ubuntu runners for
each pinned toolchain. The common `rust-producer` action installs the exact tools,
selects fresh native preparation, runs the assigned commands and retains their
actual source-bound result bytes. Only the remaining partition runs source
contracts, latest source semantics/quick corpus, lint and research. Each runner
builds and audits its own native checker. The latest producers run their
complete harness partitions offline from isolated extractions of the clean
candidate's deterministic Git archive. The original Rust commands surrounding
the harnesses and the MSRV suite still use the checkout. The latest remaining
producer builds the checkout compiler for source contracts, semantics and corpus.
Project build outputs and results from other workflow runs remain uncached.

The stable `check-rust` and `check-rust-msrv` jobs independently verify both child
artifacts against the same commit, tree, run and attempt. Expected producer hashes
are checked before parsing; canonical plans, every executed command, tool/binary
identities and corpus coverage must match. Metadata records are bounded to 16 MiB.
Neither a successful child nor an expected hash completes the pair. The eight
required context names depend on selection and all ten suite results.

Rust release receipts retain both original child byte streams and the aggregate
descriptor. Final readiness checks these payloads again through its source
snapshot; old empty Rust receipts and partial, stale or changed pairs reject.
This is CI execution evidence, not source/runtime preservation, authentication
from offline JSON, a constitutional discharge or release approval. Full hosted
speedup remains a measurement to perform on the completed final candidate.
The latest and MSRV Rust groups retain two literal native-gated selections:
ownership/source-IR correspondence and corpus execution/round trips, then every
other integration target plus libraries, binaries, examples and benches. Before either selection,
`check_rust_test_partition.py` compares their
positive selections with the same pinned Cargo's complete root-package
metadata. Missing, extra, duplicate, overlapping or unreviewed target conventions
fail; adding a target requires updating the explicit selection. The guard records
the inventory and exact commands in the existing immutable command log. It does
not execute tests or replace native validation. `run_rust_tests.py` builds each
selection once, checks every returned root-package harness against Cargo's
metadata, and schedules at most two harnesses together. Cargo retains its normal
runtime environment. Each harness runs every default case with two test threads,
fixed across hosts rather than derived from CPU count; no test-name filter is added. Exact
executable hashes, complete logs, elapsed times, failures, running targets and
unstarted targets remain in the command artifact. A failed harness stops new
submissions; every selected harness must pass before later checks can run.
The outer process-group deadline also terminates worker/native descendants.
One worker retains a fresh serial scheduling route for bounded comparisons.
The complete `computed_derived_source` harness runs first, alone with one test
thread. Its original 205-T and ordered-chunk equations reached the fixed
60-second native deadline during extracted-source parallel validation. This
isolation reduces competition for those queries without filtering any case,
changing an acceptance rule or increasing a deadline. Per-harness records state
the actual isolation and thread count. Failure leaves all later targets not run.
Local single-query timings do not establish the Linux failure's cause or repair;
the new candidate must pass hosted extracted-source validation.
The separate ignored-dialect,
catalog, documentation and doctest commands retain their existing coverage.

The execution and round-trip tests share one compilation of each of the 87
current corpus projects per toolchain. Their execution tests also perform exact
native decode/re-encode and every reachable
receipt's implementation/cache comparison through a shared test helper. Each
round trip still obtains its own fresh native decision. The native round-trip
harness separately compiles all 14 examples and retains its explicit evidence,
Meaning and discovery regressions. This removes repeated corpus compilation
while preserving the complete project inventory and each existing assertion.
The complete corpus harness runs in the differential partition to balance the
two runners. At the pre-change PR #443 MSRV checkpoint, that partition's two
harnesses took about 2,389 and 1,932 seconds, while the remaining partition took
3,566 seconds against its 3,600-second deadline. Corpus scheduling retains both
test cases, the complete independent checks and the existing two-worker bound;
the revised candidate's hosted time remains to be measured.

Each command retains its 3,600-second timeout. Two commands provide more
aggregate available test time than the former single invocation; this is not a
preservation of an aggregate time cap. Job limits, required contexts,
case counts, existing skips and native gates remain unchanged. No passed
partition substitutes for another, and failure retains later commands as not run.
The [bounded experiment](../../tests/fixtures/authoring_sessions/ci-rust-parallel-v030/README.md)
measures the same 34 small-system tests at 24.17 seconds with the original
selection and 16.68 seconds in the initial two-worker scheduler window. This is a warm development
measurement, not a claim about hosted full-CI time. Optimization level 1 was
measured separately and not adopted; compiler profiles remain unchanged.
The current fixed two-thread harness configuration is a later validation window,
distinct from that initial timing comparison. Failed-target reasons are emitted
last so bounded distribution-log previews retain them after other workers finish.

The shared `rust-suite` action owns the latest/MSRV source-contract and lint
sequence. Only latest runs source semantics and the existing quick corpus profile.
Producer jobs, pinned toolchains, native preparation, dependency archives,
successful-evidence receipts and stable required contexts remain distinct.
The hosted distribution package job runs package, documentation, installation
and extracted research checks in parallel with the latest Rust producers. Its
report has partial status. The stable distribution job checks the exact uploaded
report and archive bytes against producer digests, then validates both latest
Rust partitions against their same-run aggregate. Each partition binds the
archive hash, candidate, native checker, pinned toolchain, Cargo inventory and
complete harness results. The join requires the same archive hash from both
partitions and the package job. Release readiness checks the binding again
against the original Rust receipts and source tarball. The local distribution
command still runs its complete offline source suite directly.

The `ci-preflight` group runs whole-tree Git whitespace checks and the CI
infrastructure regressions before the changes job can schedule heavy builds.
It also runs release-policy/corpus-wiring regressions, so a broken workflow
adapter fails before scheduling Rust/native jobs. That unchanged test command
moves from repository integrity into preflight and is not duplicated there.
It runs for both documentation and full profiles. The same local invocation
includes unstaged, staged and non-ignored untracked inputs; a clean hosted
checkout checks the complete committed tree. `check_whitespace.py --committed`
can separately inspect HEAD. Git attributes preserve frozen evidence bytes;
the seven exact migrated Basis paths retain only their inherited final blank
lines, while other whitespace rules and source-map identity checks still apply.
Preflight command logs and explicit unexecuted checks share the normal result
report and selection artifact, including on failure.
The early `source-integrity` group checks linked VM-22/VM-29 source identities
before corpus selection and before the changes job schedules heavy builds.
Later repository checks retain their full rejection regressions.
`--plan` displays these without executing or installing anything. The Rust and
MSRV groups build/audit the native checker before running tests; their separate
lint/research groups retain the original Clippy and research checks. Both use
the same commands locally and in Actions. The MSRV wrapper also selects matching
compiler, rustdoc and Clippy binaries. `source-semantics` preserves the seeded
differential and frozen-artifact comparisons, and `book` checks mdBook's exact
version before building and checking rendered links.

For individual MSRV commands, use `python3 scripts/run_msrv.py` followed by the
Cargo arguments. It fixes PATH, rustc, rustdoc and Clippy together. A separately
queried Rustup version does not establish which compiler Cargo finds on PATH;
local validation records must identify the tools that actually execute.

The repository-integrity group retains 33 static checks formerly written in
the documentation job; the remaining release-policy regression runs earlier in
preflight. The complete prior 34-command coverage remains enforced. Its tools are
Python 3.11+ and Git, with full history for the historical archive check; no
Rust or Lean build is required. Constitutional continuity against the reviewed
base is a separate `check_constitution.py --base-ref COMMIT` invocation because
the base is supplied by the review or event, not chosen by a command manifest.
Both Rust jobs execute the
same source-contract group; source identity checks run before hosted builds.
Results bind tracked and untracked working inputs, observed tool versions, the
chosen compiler/kernel bytes and commands, including explicit unexecuted
commands after a failure. Versions are checked before and after execution;
missing or mismatched tools fail before checks are run. Build preparation can
replace its declared native checker, whose bytes are bound before its consumers.
The common runner retains the native runner's bounded Cargo settings, omits
ambient compiler overrides, and records the selected environment. A local
`CARGO_TARGET_DIR` may select a separate build directory for each toolchain.
Source checks accept a development working tree and reject changes during the
run. Their reports are diagnostic evidence, not release receipts.
Both source checks and native comparisons use `ci_runtime.py` for their fixed
execution environment, command records, process-group termination and owned
scratch cleanup. Each caller retains its own source binding, toolchain checks,
selection and coverage requirements. Moving this shared mechanism does not
cache acceptance decisions or remove any native comparison.

Hosted steps use six small local composite actions under `.github/actions/`:
`source-check` executes a manifest group and retains its report even on failure;
`native-runtime` installs Lean and delegates build/audit to that same manifest;
`cargo-archives` retains only the registry index/download cache and reports its
actual status; `release-receipt` binds and uploads the successful calling job's
evidence. `rust-toolchain` installs the caller's exact Rust version, components
and target at the existing preparation point; only distribution selects a
Rustup default. `native-bundle-smoke` runs acceptance and source checks against
the same relocated checker. Packaging, the macOS CLI rebuild, optional interop,
full-lane archive/upload and receipts remain explicit in their producer jobs.
Both `native-paths` and the bundle comparison keep their shared-file prefix serial
and run at most two independent small-corpus pairs concurrently. Each pair retains both
environment-selected and explicitly selected CLI calls in that order, fresh
native decisions, the same results comparison and the existing 70-second command
deadline. Every selected case (currently 84 at at most four qubits) remains;
failure drains running pairs and records unstarted cases without success credit.
Standalone comparison defaults to one worker. Reports retain input order and
declare concurrency; they do not imply chronological execution across pairs.
The [first serial source and complete macOS timing](../../tests/fixtures/authoring_sessions/ci-rust-parallel-v030/bundle-smoke-first.json.gz)
remain inert history, distinct from current checking and any speedup measurement.
Rust groups own their native preparation, so their setup action uses
`prepare: 'false'`; the four other native consumers use the default preparation.
The mathematical Lean job retains its separate model/full proof work.

The compiled audit regression suite builds its neutral reduction-root fixtures
once per invocation with the pinned Lean compiler. Each mutation retains its
own directory, freshly compiled runtime roots and fresh execution of
`lean-kernel/Audit.lean`. A fixture that imports the mutation is rebuilt in that
directory. The real project audit and its release evidence remain separate.

The workflow keeps scheduling, platform/tool installation, corpus/release
conditions and the eight stable required contexts visible. Shared actions keep
the previous report paths, artifact names, action pins, tool versions and trusted
receipt outputs. Receipt calls remain conditional on tags or explicit readiness;
PR completion tests do not create release evidence. Infrastructure regressions
execute the actual shell adapters with literal paths and failed commands and
check every caller's preparation, coverage, cache and receipt wiring.

Native comparisons require a clean checkout and the pinned tools. Without
`--plan`, supply a new `--output` directory; `--task` selects named groups only
for local reproduction and reports every omitted group. Hosted runs reject
partial selection. A common Rust all-target build precedes comparison execution,
so no source test depends on another worker having built the CLI first. When
selected, `native-paths` runs alone before the remaining groups use the worker
pool. Its recorded failure does not skip the remaining groups. The 900-second
per-command timeout, complete command inventory and acceptance checks remain
unchanged; this ordering does not establish a hosted runtime bound. Fresh
native decisions and independent oracles still execute for every selected test.
Preflight failures retain a failed report without overwriting earlier runs.
Every selected group is explicitly unexecuted until preparation succeeds;
timeouts retain the terminated command and remaining unexecuted commands.
The recorded native-runner environment fixes Cargo debug information to zero
and disables incremental output. Assertions and test coverage are unchanged;
temporary comparison crates no longer retain unnecessary build products.
Each task owns its default temporary directory. The runner closes the command's
process group and removes this scratch area after success, failure or timeout;
explicit logs and comparison records remain available outside that area.

`native-comparisons.json` retains all 65 comparison groups (66 commands) from
the v0.2.6 workflow, including small independent complex/rational/source oracles
and existing capacity cases. No new maximum-size corpus benchmark is added.
The inventory regression pins the original command/environment coverage; only
the four explicit record destinations change to isolated task directories.
Direct native VM-27 request, lossless decoder and named-QPE host-fault
regressions are added (69 commands total). Full hierarchy execution also compares native-only
decisions and named-QPE residual/reference coefficients against independent
small-system oracles. These tests do not claim a universal parser/compiler proof.

The current manifest contains 73 groups and 118 commands. The finite-carrier group
also executes 20 complete ordinary input/history controls against the actual
compiled definitions, including omitted inputs and zero-probability histories.
It compares 33 shared qmatch request shapes and two exact scalar controls with
24 original source/evidence/execution-view refusals. This internal named-arm
component has an execution-only native mode and retains the actual compared Rust
graph/request. Its private component handle grants no ordinary/selected source
execution or inverse/control access. Fresh compiled-native checks remain required.
The same group runs the actual qmatch QROM corpus against an independent exact
16-by-16 oracle, including valid arm/phase mutations. Normal and MSRV Rust jobs
discover the same regression under `static_semantics`.
These are conformance observations; generic domain/signature/history properties
remain separate Lean proofs. Concrete IO tests do not use kernel reduction as
a performance-intensive substitute for execution. The pure tensor group
checks all six original artifacts, ordered parent equations, closed additive
budgets and the independent small-system composition oracle. The OpenQASM group
binds literal emitted target bytes, the complete original ideal instrument and
closed engineering bound under its explicit one-qubit terminal profile; exact
source/export preservation, control, cleanup and resources remain separate.
Local module and fold
shadowing regressions run in the sized-corpus group. Preparation/readout
transport tests require the exact product version, exercise both dynamic modes,
and distinguish version rejection from malformed or semantically invalid frames.

The native-paths group exercises the single Lean acceptance boundary through
source, raw, QIRF, foreign and Python entry points. Environment selection and
explicit kernel arguments use the same implementation; missing and incompatible
checkers cannot fall back. The VM-28 script flushes its current phase or corpus
case, completed process count and elapsed time to stderr, retaining progress if an outer
process-group timeout prevents its final JSON record. Runtime Rust/MSRV/installation
jobs first build and
audit the matching kernel, then set an absolute `QLEISLI_KERNEL` path.

The native-acceptance group exercises immutable accepted handles, explicit
predicate domains and canonical ordinary types, and replays all
799 retained original Rust/Lean decision pairs. Those input bytes and baseline
results are immutable. It also requires the accepted-artifact round-trip suite,
including receipt-path coverage, as a distinct command. The obsolete two-verifier generator has been removed;
current Rust adapters are not described as an independent semantic verifier.
Transport failures never count as matched semantic rejection. Existing pure
component proofs, independent semantic oracles and audit jobs remain required.

The diagnostic replay uses the same build to check the 294 historical
classification disagreements through the native runner and the public JSON
CLI. It verifies the original artifact and request hashes and records the
checkout, protocol and binary digests under the native-acceptance group.
The expectations use the decoder and request reader from `fe8f326a` to
identify malformed inputs and dependency failures. The typed historical replay
identifies the native reason for pairs that reached semantic checking.

The 294 rows cover 283 malformed artifacts or requests, five dependency graph
failures (191, 312, 369, 564, 772), five semantic refusals (181–183, 560, 724),
and one empty proposal (297). The three workspace restoration refusals keep
their native reason and share the public `contract` code. The replay also
checks an unavailable checker and a mismatched request digest.
See [historical QIRF diagnostic expectations](../../tests/fixtures/verification_v031/native-diagnostics/expectations.json).
The [local replay at `461796b4`](../../tests/fixtures/verification_v031/native-diagnostics/results-461796b4.json)
records all 294 case results, the two infrastructure controls and the binary
identities. A release candidate reruns both replay lanes on its own build.

The same group checks the streaming JSON prescan's rejection rules and host
memory use on macOS/Linux. Long strings and arrays are measured at 1, 4, 8 and
just below 16 MiB through the parser and original native packet boundary.
Each child gets a fresh RSS observer; missing measurements and abnormal process
results fail. The test ceiling is 96 MiB plus 16 times the input byte size,
separate from all production input/work limits and quantitative RS obligations.
These are transport payloads, not maximum-size quantum programs. Reproduce with
`python3 scripts/test_json_prescan.py --record /tmp/qleisli-json-new`; the record
directory must be new. The source prescan already streamed before this test.

## Project checker startup benchmark (#274)

The [recorded comparison](../../tests/fixtures/verification_v031/native-stream-benchmark.json.gz)
uses the ordinary release CLI on eight existing one- to four-qubit projects.
It compares main at `65d59024` with the stream compiler at `a1018454` on
macOS arm64, using Rust 1.85.0 and Lean 4.30.0. Each route has three warmups
and twenty measured runs per client and command. Times are wall milliseconds.
The brackets enclose the first and third quartiles. Process counts come from
a separate untimed run.

| Client | Single-request median [quartiles] | Stream median [quartiles] | Native launches |
| --- | ---: | ---: | ---: |
| Add | 1593.3 [1549.3, 1656.5] | 111.1 [108.7, 115.1] | 81 → 2 |
| Bell | 1349.0 [1280.8, 1371.8] | 96.7 [94.3, 102.3] | 67 → 2 |
| Classical branch | 1190.9 [1154.2, 1233.8] | 91.4 [89.4, 93.9] | 60 → 2 |
| Grover | 1461.9 [1400.7, 1488.1] | 99.6 [94.5, 101.3] | 73 → 2 |
| Negative rotations | 1437.2 [1387.1, 1484.7] | 96.2 [93.3, 98.9] | 73 → 2 |
| QAOA path | 1808.3 [1728.0, 1849.3] | 107.4 [104.1, 110.6] | 91 → 2 |
| QFT | 1257.9 [1205.7, 1297.0] | 97.4 [95.0, 102.6] | 62 → 2 |
| QPE | 1903.3 [1827.8, 1933.2] | 122.8 [118.8, 126.1] | 95 → 2 |

The two launches are the empty capability probe and the project worker.
The ordered SHA-256 identities of all 602 requests and the emitted QIRF bytes
agree across both routes. The standalone `verify-ir` control launches once
per route. The record contains the build and input digests and all samples.

Build the CLI and kernel in the current checkout and in a clean checkout of
`65d59024`, using the same toolchains. Set `benchmark_base` to the older
checkout, then run the following from the stream checkout.

```sh
python3 scripts/benchmark_verification.py \
  --stream-baseline "$benchmark_base/target/release/qleisli" \
                    "$benchmark_base/lean-kernel/.lake/build/bin/qleisli-kernel" \
  --record /tmp/qleisli-native-stream-benchmark.json
```

The harness matches the recorded inputs, ordered decisions and output digest.
The existing native comparison jobs exercise the transport and its failure
cases. Latency samples are local measurements.

## Scoped release readiness (Issue #142)

`release-readiness` runs after the eight real validation jobs for tags and for
an explicitly selected `workflow_dispatch.release_readiness`. Issue-completion
checks and manual full validation are separate from release approval.
The gate requires both the full suite profile and full proof lane. The legacy
`check_constitution.py --require-release-ready` delegates to the same checker;
it rejects missing caller context instead of treating the three broader pending
QS/PR/RS obligations as an intrinsic pre-v1 release prohibition.

The human/workflow caller supplies an exact trusted base commit through the
manual `release_base` input or repository variable `QLEISLI_RELEASE_BASE` for a
tag. There is no fallback to candidate HEAD. For complete feature releases,
review and commit `release/requirements.json` at that base: the exact
13 groups/127 audit IDs fixed by the 2026-10-12 beta plan in #142, complete
applicable criteria and the maintainer-approved exclusions,
immutable Issue snapshot references and an explicit review record. The checker
reads these from Git blobs at the base. A candidate `release/acceptance.json` supplies evidence for
exactly those criteria. GitHub remains the only decisions/progress ledger;
these files are verification indices. The complete source archive retains
both indices and the linked review records. Missing reviewed requirements
or acceptance evidence is an actionable failure.
The checker retains the historical 111-Issue groups separately and adds exactly
the sixteen beta-scope Issues. Closed Issues require the same criterion evidence.
#83 remains resumed: its historical deferral cannot pass the complete feature
gate, even when present in an older caller-reviewed requirements base.
The maintainer excludes #39 and #63 from all v0.3.0, including beta, and the
current goal, superseding #39's earlier beta resumption. Retain the 127 audit
entries as **125 applicable Issues plus two approved exclusions**. Audit both
reviewed exclusions using the schema's `explicit-later-version` value. A base
that marks their criteria required or excludes every criterion of another
Issue fails validation. The existing
explicitly approved generic-QFT exclusion also remains separate.

### Stable 0.3.0 supplement

The approved requirements base must include `release/stable-requirements.json`.
It binds the frozen #142 requirements digest, the stable interface identities,
the exact qlirgo candidate commit, a reviewed file reference, and the criterion
IDs and evidence roles for #349 and #622. The candidate supplies fresh tracked
baseline and supplement evidence in `release/stable-baseline-acceptance.json`
and `release/stable-acceptance.json`, respectively. Use the fixed criterion
inventory in the checker. The stable packet retains the historical baseline's
criterion IDs and covers the current request/reply protocol separately.

The stable-only companion lane links an isolated qlirgo 0.2.0 candidate to the
exact Qleisli 0.3.0 crate from the same run. It uses the same-run native bundles
on Linux x86_64 and ARM64 macOS and runs full source replay on Intel macOS. The
release gate binds the host results to that run, attempt, crate, std, native
inputs and both commits. The registry qualification for qlirgo follows
publication of Qleisli 0.3.0 and uses the published exact dependency.

Dispatch full release readiness against the final candidate on `main` with
the reviewed base. Once the gate and run complete, record their run ID and
attempt in repository variables `QLEISLI_STABLE_PRETAG_RUN_ID` and
`QLEISLI_STABLE_PRETAG_ATTEMPT`. Use `QLEISLI_RELEASE_BASE` for the same reviewed
commit on the tag run. The tag gate checks GitHub's run, job and artifact
metadata for the previously completed pre-tag record and also verifies all
fresh tag-run producers. An expired or mismatched record fails the gate.

### v0.3.1 requirements approval

The v0.3.1 gate accepts pre-tag requests from `main` and tag evidence for
`v0.3.1`. The maintainer selected `independent-review` for this version.
Keep the requirements and approval commits on a separate review branch after
freezing the Qleisli candidate on `main`. Starting the review branch at the
candidate retains the constitutional records needed for the continuity check.
[Scope decision](https://github.com/MGYamada/Qleisli/issues/703)
[Lineage issue](https://github.com/MGYamada/Qleisli/issues/791)

The requirements commit holds `release/v0.3.1-requirements.json`.
Set `product_version` to `0.3.1` and `lineage` to `independent-review`.
The `candidate` object contains `product_version`, `commit`, and `tree`.
The `companion` object contains `version`, `commit`, and `lock_sha256`.
The `host_routes` array selects from `linux-x86_64`, `macos-arm64`, and
`macos-x86_64`. The [reviewed scope](../../release/v0.3.1-requirements-review.md#reviewed-scope-fields)
defines required checks, candidate evidence, deferrals and post-publication
checks. Select the requirements commit with the dispatch input `release_base`
or the repository variable `QLEISLI_RELEASE_BASE`. The tag run uses the
repository variable.

A separate approval commit holds `release/v0.3.1-requirements-approval.json`
with format `qleisli.stable-requirements-approval` and schema version 1.
Set `QLEISLI_RELEASE_APPROVAL_COMMIT` to that commit. The record binds the
product version, requirements base and SHA-256 to the
`approved-before-release` decision by the repository owner. The gate reads
both immutable blobs and checks the linked comment through the GitHub API.
The standalone owner comment uses the exact statement below with the selected
commit and digest substituted.

```text
Approve Qleisli v0.3.1 release requirements `<commit>` with SHA-256 `<digest>`.
```

Pre-tag and tagged v0.3.1 runs use the checked site from the same run and
attempt. The readiness check verifies live constitutional replay, both Rust
profiles, native archives, and complete package and source evidence from the
successful full producer jobs. It compares the site's producer digest, both
API receipts, the approved companion pin and the joined distribution receipt.
It checks the original crate digest and the bundled std manifest and
module bytes against the stdlib API receipt. The stdlib reference producer
also checks that the published qlidoc record identifies the candidate source,
the bundled std and the verified Fourier theorem replay under the pinned Lean
toolchain and Lake manifest. The maintained source audit and stdlib reference
use the checker from the tested Linux distribution archive.
Their receipts must identify that exact checker. A mismatched package or site
blocks readiness for the pair.

Dispatch pre-tag readiness against `main` with `release_readiness` enabled.
The gate checks that the candidate is still the tip of `main` and retains
the checked package and site pair with the approval commit, requirements
digest, companion lock, native checker and other producer digests. Record the
successful run ID and attempt in `QLEISLI_STABLE_PRETAG_RUN_ID` and
`QLEISLI_STABLE_PRETAG_ATTEMPT`. On the tag run, readiness verifies the
candidate and approval against that retained record and checks fresh producer
evidence. The two runs retain their own artifact digests.

### Alpha snapshot scope

The separately approved [alpha snapshot scope](../../release/alpha-scope-proposal.md)
and [human approval](../../release/alpha-scope-approval.json), recorded in
[Issue #351](https://github.com/MGYamada/Qleisli/issues/351), apply only to
`0.3.0-alpha`. Their exact approved bytes must exist at the caller's trusted
base and remain identical in the candidate. `release/alpha-acceptance.json`
binds that approval, the registry and all admitted/pending proof disclosures;
it makes no feature-completion claim. Every producer, full proof/replay lane,
same-attempt receipt and distribution check below remains required. Other
versions still use the complete-feature requirements gate. Hashes preserve
the recorded approval; they do not independently authenticate its human author.

The complete-feature criterion review includes the
[primitive admission and replacement policy](../../docs/src/reference/primitive-boundary.md#admission-and-replacement-process)
from #154: any new sealed semantic authority needs its expressibility,
independent contract, QS/PR/RS impact, actual human specification review and
applicable proofs before admission. Current source/constructor inventory and
production-route checks detect drift; refreshing their hashes is not admission.
A release requirement referencing this policy does not assert that the release
has passed, create a new human act or authorize publication. The actual full
same-commit package, installation, proof and CI gates remain separate.

The requirements schema is `qleisli.release-requirements`, integer version 1,
with `release_line`, `identities`, `groups`, `review`, and `issues`. Each Issue
has `id`, a `snapshot` file reference and nonempty `criteria`; each criterion
has `id`, verbatim snapshot `text`, `scope` (`required` or the already reviewed
`explicit-later-version`), and required evidence `roles`. The latter range over
implementation, reference, migration, positive, negative, jurisdictions,
production and compatibility, with all categories covered by the index. Only
the caller-reviewed requirements may mark a criterion as later-version scope.
Updating the complete criterion list or its adopted meaning requires another
explicitly reviewed base and Issue decision before release use. The gate does
not infer adoption from Issue state, reviewer names, checkboxes or hashes.

The candidate schema is `qleisli.release-acceptance`, integer version 1, with
the exact `requirements_sha256`, separate `identities`, `schema_registry`,
`proof_scope` and `issues`. Criterion entries retain their ID and disposition,
review reference and precisely the required role-to-file `evidence` map. Every
file reference is `{ "path": "repository/relative/file", "sha256": "..." }`.
The proof scope declares `scoped-pre-v1`, the exact ledger digest, sorted admitted
guarantee IDs and sorted pending obligation IDs. Edition `2026`, Qargo schema
`2`, native protocol, product version, and artifact identity remain separate.
A frontend edition check alone is not evidence that edition reaches native
acceptance; that criterion must have its own reviewed implementation evidence.

Each successful producer emits a receipt containing commit/tree, repository,
run/attempt/event, job identity and actual file digests. Its digest travels in
trusted `needs` job outputs. The final job downloads only same-run artifacts,
checks their actual bytes against those outputs, and rechecks mutable inputs
before reporting success. All producers must belong to the same run attempt;
rerunning only failed jobs cannot combine old successful receipts into a new
readiness result. The Lean producer records the result of the existing
fixed live constitutional verifier; source-only checks cannot replace it.
Distribution evidence includes the checked crate, complete source archive and
fresh installation record. Both expected macOS arm64 and Linux x86_64 native
assets retain full fresh replay, exact source and payload identities.

The CLI trusts workflow/caller-supplied hosted context; it does not authenticate
GitHub by examining a user-written environment or offline report. The supported
hosted invocation obtains context from GitHub and digests directly from `needs`,
never from candidate JSON. Local synthetic tests simulate that boundary and
cannot establish real hosted CI provenance or human adequacy. No record may
choose executable commands or validators. Successful schema/index validation
cannot substitute for human specification review or admit a new guarantee.

Generated receipts stay outside the candidate tree. The checker neither tags,
pushes nor publishes. Publication needs separate authorization and later readback
of the peeled tag, downloaded GitHub/registry assets and installed artifact
identity. A publishing workflow, if added later, must explicitly depend on the
readiness result; the existing ordinary `required` contexts remain test gates.

## Local distribution work directories

The crates.io package excludes historical fixture records, archived snapshots
and experimental material, while retaining production sources, executable
fixture inputs, migration maps and notices. All tracked records and experimental
sources remain in the complete GitHub source archive, whose full tests and
proof checks remain required. The distribution gate rejects a compressed crate
over 10,000,000 bytes; registry packaging does not change repository size budgets.
Use the complete source archive to reproduce historical validation and proof
maintenance, rather than the reduced registry package.

`scripts/check_distribution.py --report PATH` retains the report, command logs,
crate and source archive beside the report. Extracted sources, the temporary
installation and default Cargo targets live in a separate owned work directory
and are removed on success or failure. `--keep-work` retains that directory for
debugging; its location and cleanup status are recorded in the report. A failed
cleanup makes the validation fail and preserves the original validation error.
If Cargo emits a crate and then fails verification, the archive is retained as
unverified evidence. A failed durable copy retains the owned work with an
explicit preservation-error reason; partial copies never count as artifacts.
An explicit external `--target-dir` remains the caller's responsibility and is
never deleted by this cleanup. Historical output directories are unaffected.
