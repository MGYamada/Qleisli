# CI scheduling and evidence

[ci.yml](../workflows/ci.yml) runs the same lightweight checks on branch
pushes except the generated `gh-pages` mirror, pull requests, manual runs
and `v*` tags. A newer push or PR update cancels obsolete work on that ref.
Tags and manual runs are independent. Require the eight public smoke checks
and both `check-qleisli` and `check-source-audit` when configuring branch
protection. Each job reports its own result.
The independent `check-qleisli` job runs on the same checkout and verifies
phase execution through the ordinary CLI. The paired package rehearsal retains
the compatibility matrix against the pinned v0.3.1 checkers from
[legacy-kernels.toml](../../packaging/legacy-kernels.toml) (#823 D14 and D15).

| Check | Hosted work | Minutes allowed |
| --- | --- | ---: |
| distribution | Exact PR and fixture budgets, preflight regressions, constitutional continuity, schema and guarantee identities, package inventory and policy | 9 |
| rust | Rust 1.99.1 formatting, Clippy, library and parser tests, corpus discovery and GMP crate tests under Valgrind | 10 |
| rust-msrv | Rust 1.85.0 library and binary check, GMP crate tests | 6 |
| macos-source | Rust 1.85.0 descriptor-relative source tests | 7 |
| interop | Python host isolation and Julia 1.13.1 reference tests | 7 |
| lean | QPTL proofs, tactic tests and declaration audit | 10 |
| lean-kernel | Compile Lean library and Main, audit declarations, run scalar, wide scalar and diagnostic fixtures | 13 |
| docs | Pinned mdBook and KaTeX build, link and math checks | 5 |
| check-qleisli | Same-run native checker, Rust–Lean wide codec comparison, native R∞ scalar, selected-source and CLI phase checks, verified support crate and maintained-source audit | 25 |
| check-source-audit | Run the [structural source audit](../../scripts/lean-source-audit.md), parser regressions and cold Lake comparison, then retain the module report | 20 |

The `lean-kernel` job also runs the focused compiler-name and tactic-default
regressions before building the library. Keep the independent
`check-source-audit` job required for the full parser and build regressions.

The hosted Lean library and CLI jobs each use their own fresh
[audited Lake build](../../scripts/ci_lean_build.py). The source job's result
cannot substitute for either build. Before each module elaborates, the
frontend validates the planned header and checks each command. The library
job isolates the checked early imports for the family replay. The native
job binds the checker to its build report and exact runtime object list.
Both jobs require stock Lake to recognize the complete targets and run the
compiled declaration audit. Local and release checks retain independent
source review, the stock Lake build and the established fresh replay gates.

The Rust and maintained-source jobs build the same compiler against the
pinned native GMP archive. See the [source build setup](../../docs/src/learn/install.md#build-from-source)
for the equivalent Cargo environment.

The checks start in parallel. Pages on main requires distribution and docs,
then has six minutes to assemble and deploy the checked Book. The longest
smoke path has 13 minutes and the Pages path has 15. Of the two independent
source checks, `check-qleisli` has 25 minutes and `check-source-audit` has 20.
Runner queues, environment approvals and service delays can extend elapsed
time. A timeout fails the check. There is no successful timeout fallback.

The separate [dependency audit](../workflows/audit.yml) runs `cargo-deny` on
every Cargo workspace that has its own lockfile. It runs weekly, on pushes to
`main` and pull requests that change a Cargo manifest, a lockfile or
`deny.toml`, and on manual runs. It checks advisories, yanked versions,
licenses and sources against the root `deny.toml`, allows 15 minutes per
workspace, and is not a required check.

The audit checks the SHA-256 of the Linux x86-64 `cargo-deny` release
archive before extraction. To update the tool, review the upstream
release and compare the downloaded archive with its published digest.
Update the version and digest in the workflow and in
`scripts/test_ci_actions.py` together. The test also runs the workflow
step on a local archive and checks that changed bytes stop extraction.

For a manual PR check set `completion_pr` to bind the checkout to the PR head.
For other manual comparisons use `release_base` with the full reviewed commit.
Normal PRs use their event base and pushes use the previous commit when available
for source and evidence continuity. New refs without a comparison base verify
current identities. Suite selection stays the same for every hosted push,
including a documentation-only push on top of source changes. Each run tests
its own event checkout. A tag must match Cargo.toml. The separate
`pages_release` input on protected main takes an already qualified tag run and
attempt for v0.3.1 or an [owner-approved site archive](#manual-v032-pages-promotion)
for v0.3.2.

The [paired package rehearsal](../../release/paired-macos-pkg-rehearsal.md#manual-hosted-rehearsal)
runs via `workflow_dispatch` in the individual
[Ubuntu](../workflows/unsigned-package-linux.yml),
[Apple Silicon](../workflows/unsigned-package-macos-arm64.yml) and
[Intel Mac](../workflows/unsigned-package-macos-intel.yml) workflows. Each
requires the full `source_commit` at the selected ref and retains its own
unsigned package and rehearsal receipts. Each host then checks
the rehearsed pair, bound by the receipt's executable digests, against its pinned
v0.3.1 checker. It then times the provisional wide
limits on the same pair and records the AC5 benchmarks on its pinned GMP for
#823 D4. The Intel host's rebuild of that checker,
when the cache has no copy matching the pin, accounts for the 90-minute
allowance.

The Intel workflow for 0.3.3 through 0.3.6 uses two native jobs. The first builds the
package and runs the native, compatibility, QFT, timing and GMP checks.
It passes an intermediate ZIP and its independently recorded digest
to the same run and attempt. The second verifies and expands that
component on a fresh Intel runner. It tests the pinned companion against
the extracted binaries, checks the original files again and retains the
combined rehearsal artifact. The intermediate ZIP cannot be selected
for signing. On failure, rerun the entire workflow so both jobs and the
package receipts use one attempt.

For 0.3.3 through 0.3.6 the same pair also runs the Book's three-qubit QFT project
and the exercise without the final axis reversal. See
`evidence/book-qft/report.json` for project and binary digests, the
native decisions and both distributions. The replay requires `run` and
`check --entry-only` to accept the same requests, all of them covered by
the project `check`. It compares all eight outcomes with an
independent discrete Fourier calculation. The exact phase and order
comparison with `std::transform::qft` remains in
[the native lesson tests](../../tests/qft_hierarchy/book.rs).
These observations do not establish general source preservation.

The package job for 0.3.3 through 0.3.6 also stages the support crate and fetches the
source companion pinned by that commit. It verifies all four locks
before and after local linking. Run the four frozen workspace test
suites before isolation because their process tests require `ps` on
macOS. Bind the logs, tool binaries, support archive and native pair
across that transition. Deny networking and check that a control
connection fails. Inside the isolated process, run the sparse matrix
comparison and four opt-in doctor, installation and nonempty qrate
exercises. On Linux
the prebuilt route uses musl tools with the GNU verifier. Both Mac
routes use native hardware. The executable digests must match both
the paired build and the package extraction. Separately run the actual
source-built tools with the selected checker on `doctor`, `new`,
`check` and `doc --test`. Compare each bundled module with the support
archive and retain the native request counts. This direct source test
selects the development checker explicitly. Retain
`evidence/source-companion/receipt.json` and its logs. The exercises
use fixture authorities and locally built tools. They cannot issue
the official candidate, public or registry pair records.

The isolated probes also run `qualification-trial` in the selected
qlirgo executable. Use a fresh tracked installation from the linked
source for the Cargo route and the native bundle target for the prebuilt
route. The separate reviewer checks online, fresh-offline and replay
observations for each simulated stage. Require all three stage results
in order with the observed executable digests. These are synthetic pass
roles on one network-isolated host. Actual distribution requires
separate environments, authenticated acquisitions and independent review.

### D12 recipient relinking

For v0.3.6, select the reviewed source and tree in the
[unsigned host checks](../../release/v0.3.6-host-rehearsals.md).
Select `product_version=0.3.6` explicitly. The separate
[measurement](../../release/v0.3.6-host-rehearsals.md#measure-the-source-companion-after-requirements-approval)
requires approved criteria and an owner dispatch on protected main.
Keep the signer, installer, protected trials and publication decisions
separate from these checks.
After reviewing the actual distribution and D12 materials, use the
[v0.3.6 candidate procedure](../../release/v0.3.6-native-qualification.md)
for the initial online and fresh offline trials and independent replay.
The protected jobs accept the reviewed v0.3.6 inventory only.
After publication, follow the [public download checks](../../release/v0.3.6-public-qualification.md)
to repeat the three passes per host using the versioned downloads and
the authenticated candidate records. Keep v0.3.5 as Latest.

For v0.3.5, follow the [unsigned host rehearsals](../../release/v0.3.5-host-rehearsals.md).
Select `product_version=0.3.5` and supply both the commit and the tree
to the three-host relink and Mac review workflows. Their original
`v034-` paths default to v0.3.4. The unsigned ZIP reader compares the
three packages with the selected CI tooling crate. The separate native
measurement requires owner-approved criteria and issues no release decision.
Follow the [v0.3.5 Mac distribution procedure](../../release/v0.3.5-distribution.md)
for the separate owner decision on each installer and its two encrypted copies.
The [clean-host procedure](../../release/v0.3.5-native-qualification.md)
requires its own acquisition review and owner dispatch. After separate
publication approval, follow the [public download procedure](../../release/v0.3.5-public-qualification.md)
to recheck every asset and repeat native trials with the candidate replay.
Ordinary CI exercises the input checks using disposable fixtures.

For v0.3.4, run the [three-host relink workflow](../workflows/v034-relink-rehearsal.yml)
on the reviewed source commit. Supply both the commit and its tree. The controller
checks both identities before fetching the independent source. Use the matching
[unsigned Mac input review](../workflows/v034-macos-inputs.yml) and
[distribution procedure](../../release/v0.3.4-distribution.md). Verify external
inputs under the [v0.3.4 acquisition profile](../../release/v0.3.4-acquisition.md).

For v0.3.3, run the [three-host exercise](../workflows/v033-relink-rehearsal.yml)
with the reviewed `source_commit` and `source_tree`. Select the ref that
points at that commit. The controller verifies both identities before
checking out the source a second time. The reader checks the product,
stages the same external Lean inputs as the native build and uses the
selected version for each request. Keep the Apple Silicon, Intel Mac and
Ubuntu receipts separate. The job has no signing or publication stage.

```sh
gh workflow run v033-relink-rehearsal.yml --ref "$ref" \
  -f source_commit="$candidate" -f source_tree="$tree"
```

The Intel Mac and Ubuntu workflows above also accept `d12_relink=true`
for the [v0.3.2 static GMP review](../../release/v0.3.2-requirements-review.md#d12-static-gmp-review-packet).
This selects a separate job. Leave the flag off for the normal package
rehearsal. Supply the full commit of the reviewed workflow branch as
`source_commit`. The D12 job checks this controller identity and separately
checks out Qleisli `c194dfdaf36dbdab44288ec7dcc4bb57a3679150`.

```sh
ref=$(git branch --show-current)
controller=$(git rev-parse HEAD)
gh workflow run unsigned-package-linux.yml --ref "$ref" -f source_commit="$controller" -f d12_relink=true
gh workflow run unsigned-package-macos-intel.yml --ref "$ref" -f source_commit="$controller" -f d12_relink=true
```

After obtaining the locked dependencies and the pinned GMP source, the job
builds offline with fresh home and Cargo directories. It exercises a local
change to `mpz_init` in both the checker and the CLI. The checker is
relinked first, then the CLI is rebuilt with that checker's identity.
The Cargo links override is local to this exercise. The ordinary package
builder keeps its source pins and receipt requirements.

Review the `d12-relink-*` artifact for the chosen run and attempt. Require
job success and `results/relink.json` with the matching target, candidate,
tree and file digests. Inspect the patch and GMP tests, both link-map
excerpts, Lean audit, relocated first use, wide-phase replies, per-program
call counts and mixed-checker refusals. Failure logs can lack a completion
record. These records contain no deliverable executables. They support the
named review required by #823 D12. The reviewer must still assess the actual
distribution materials, installation path and terms before distribution.

### Maintained Qleisli source

`check-qleisli` builds and audits a native Lean checker from the event's
checkout. It runs the native-gated `rinf_scalar`, `selected_source_cli` and `sim`
Rust tests against that checker through `scripts/run_kernel_tests.py`, which
fails on a conditional native skip or when no test passes. The ordinary CLI
also runs the phase cases on both sides of the word boundary and records the
exact native requests for R∞ forward and adjoint phases. The job also compares
the Rust/GMP codec with exact rational results and the same native checker,
then retains `wide-phase-cross.json`. The audit checks
the saved native build report against the exact checkout, reviewed commands
and selected checker bytes. It packages
`qleisli-tooling` from the same Git tree and verifies
the Cargo archive against the captured source, manifests and locks. The
ordinary `support-pair` pin records the exact companion revision and original
locks for its root and all three independent engine workspaces. The job builds
all four frozen workspaces against the verified support package. Each
workspace retains Cargo's actual resolution, the original and linked lock
digests, and the resulting executable digests.

The job runs `qlilint --deny-warnings` and `qlifmt --check` over every
nonempty maintained manifest under `stdlib/` and `examples/`. A nonempty
consumer check records native requests to the same-run checker and verifies
the embedded standard library. Disposable probes check a clean pass, a denied
warning on compiler-valid input and a format-only failure. Input digests are
checked after execution. The report includes the source inventory, observed
identities, and intentional exclusions.

The `maintained-support` artifact is named for the event checkout and run
attempt. It includes the native qlidoc stdlib reference and its receipt from
the same audited workspace. The source check compares the reference's
effective std with the one used by the audit. No Pages promotion runs from
this artifact. It is ordinary pre-publication evidence. Public registry builds,
signed installers, release approval and Pages promotion retain their own
requirements.

GitHub evaluates required checks on the test merge commit when it has statuses,
or on the latest PR head when the test merge commit has none. Results from an
earlier commit carry no credit toward those checks. Push and PR jobs use the
same executable smoke workloads. See
[GitHub's required-status-check rules](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/troubleshooting-required-status-checks).

## Command support

The [Book](../../docs/src/reference/command-support.md) and
[machine-readable comparison](route-matrix.json) cover one shared corpus.
The preflight compares source and wrapper digests, expectations, applicability,
commands, budgets and outcomes against the event base. It prints the diff.
Keep old cases and profiles when adding new ones. A lost passing cell fails
even when another improves.

The independent `check-qleisli` job runs the commands with its own compiler,
native checker and support-linked qlirgo. The job summary lists affected cells
and counts. The `maintained-support` artifact retains `route-matrix.json`
with every measurement and the tool hashes. Wrong observations, missing
commands and unsupported required cases always fail. Full and release local
validation run this comparison too.

The record separates unsupported operations from exhausted work budgets.
The analysis adapters also report fixed width limits as `work_limit`.
The matrix records those refusals as `capacity` and checks the original
diagnostic against the declared width. Unknown failures cannot become
supported outcomes or exclusions.

For a focused rerun after building the compiler and running
`check_maintained_support.py`, set `WORK` to its work directory,
`QLEISLI_KERNEL` to the same checker and `BASE_SHA` to the full reviewed
commit ID. From the repository root run

```sh
python3 scripts/test_check_route_matrix.py
python3 scripts/check_route_matrix.py --check-scope --base-ref "$BASE_SHA"
python3 scripts/check_route_matrix.py --base-ref "$BASE_SHA" \
  --compiler target/debug/qleisli --qlirgo "$WORK/target/release/qlirgo" \
  --report "$WORK/route-matrix.json"
```

When a mismatch is fixed, append `--write` to the last command locally.
Review and commit both generated changes with the fix. The count and exact
set must decrease together. No historical command in a fixture is executed.

When a width limit is lifted, update the matching `selected` bound in
`scripts/route_corpus.py` before running the same live `--write` command.
Keep the original input, flags and oracle. An excluded cell may become
applicable only if its command now succeeds and passes that oracle. An
increase in `carrier_bits` or `typed_word_bits` must admit a previously
excluded width. Reversing this change, loosening a tolerance or changing
unrelated budgets still fails. The scope-only check cannot replace the live run.

The same run measures [basis-phase4](../../tests/fixtures/authoring_sessions/command-routes-v035/basis-phase4.qli)
against the separately declared `m3_target` in the matrix. The report's
`mixed` section retains the actual observations. The six wider-domain
commands must succeed and the nine eighth-turn commands must diagnose
the coefficient restriction. The legacy ceiling counts only the original
comparison. Do not enter observed refusals as target outcomes.

On v0.3.x, CI reports pending phase and table restrictions. Missing commands,
bad results and unexpected failures fail immediately. Append `--require-mixed`
to the live comparison to enforce all targets early. The compiler package
version enables this automatically from v0.4.0, including prereleases.

## Local validation

Use a clean checkout with full history. The following commands run from the
repository root and write logs and artifacts to a new temporary directory.
Supply a reviewed full Git commit ID for `BASE_SHA`. Local checks never push,
publish, change proof status or issue GitHub producer receipts.

```sh
bash scripts/validate_local.sh full "$BASE_SHA"
```

For release rehearsals from v0.3.2 through v0.3.6, use a trusted verifier checkout and pass the
independently reviewed criteria and approval commits. The positional commit
still selects the continuity comparison. The approval check precedes builds
and records its receipt with the local results.

For v0.3.6, keep the product candidate, reviewed requirements and owner
approval in three separate commits. The candidate must supply a
`support-pair."0.3.6"` table in [the pairing file](qleisli-companion.toml).
Record the exact unpublished qlirgo commit and the original SHA-256 of
each of its four locks. Linking the staged graph frontend from
`qleisli-tooling` must preserve every lock byte. A native build plan must
also identify that companion's full Git tree in `companion_tree`. Until
the new pin has been reviewed, the v0.3.6 checks fail without selecting a
previous companion.

At the requirements commit, use `release/v0.3.6-requirements.json` with
format `qleisli.v036-release-requirements`, version 1 and lineage
`independent-review`. Bind the candidate's exact commit, `scope.source_tree`
and complete `scope.support_pair`. Bind the path and SHA-256 of
`release/v0.3.6-requirements-review.md` in `scope.review` at that same
requirements commit. The later `release/v0.3.6-requirements-approval.json`
must identify the owner's unedited approval of the exact requirements
commit and file digest. Check the original candidate from an independent
verifier checkout containing all three commits.

```sh
python3 "$TRUSTED_VERIFIER/scripts/check_v036_requirements.py" \
  --root "$TRUSTED_VERIFIER" --candidate "$CANDIDATE_SHA" \
  --base-ref "$REQUIREMENTS_SHA" --approval-commit "$APPROVAL_SHA"
```

Run local `release` validation below from the clean product candidate.
Its verifier selects the candidate from that checkout's HEAD. A successful
requirements check authenticates the recorded review. Signing,
publication and promotion require their own approvals.

For the historical v0.3.5 inputs use `scripts/check_v035_requirements.py`
and the corresponding v0.3.5 records and support pin.

For v0.3.4, authenticate the release criteria with
`scripts/check_v034_requirements.py`. The candidate, criteria and owner
approval use three distinct commits. The review binds the exact source tree,
the 0.3.4 source companion and all four original locks from the pairing file.
The companion resolves the staged graph frontend from `qleisli-tooling`.
Use `release/v0.3.4-requirements.json`, `release/v0.3.4-requirements-review.md`
and `release/v0.3.4-requirements-approval.json` for this version. Follow the
[signature and publication checks](../../CONTRIBUTING.md#tags-and-releases)
at each boundary.

For v0.3.3, the separately reviewed `release/v0.3.3-requirements.json`
identifies the exact candidate. Its `scope.source_tree` is the candidate
Git tree. Its `scope.support_pair` must match the whole `support-pair."0.3.3"`
table from that commit, including the four lock digests. Bind the issue
dispositions and stage requirements in `scope.review` with `path` set to
`release/v0.3.3-requirements-review.md` and `sha256` set to the digest
of that file at the criteria commit. The owner's
version-specific decision must bind the criteria commit and file hash in
`release/v0.3.3-requirements-approval.json`. Keep the reviewed criteria,
approval and candidate in separate commits. Approval of the criteria does
not authorize signing, tagging, publication or promotion.

For the v0.3.3 Mac distribution, bind both reviewed unsigned builds at the
criteria commit in `scope.macos_inputs`. Use `path` set to
`release/v0.3.3-unsigned-macos.json` and `sha256` set to the digest of its
exact bytes. See the [distribution checks](../../release/v0.3.3-distribution.md).
The signing preflight requires this binding and the separate approval commit.
Unsigned development rehearsals do not require an approval record.

```sh
RELEASE_VERIFIER_ROOT="$TRUSTED_VERIFIER" \
RELEASE_REQUIREMENTS_BASE="$REQUIREMENTS_SHA" \
RELEASE_APPROVAL_COMMIT="$APPROVAL_SHA" \
  bash scripts/validate_local.sh release "$BASE_SHA"
```

Install Python 3.11+, Git, rustup with Rust 1.99.1 and 1.85.0 including
Clippy and rustfmt, elan with Lean 4.35.0, Julia 1.13.1, mdBook 0.5.4,
mdbook-katex 0.10.0 and a C compiler. For external interop use LLVM 18
(`llvm-as-18`, `opt-18`) and a virtual environment. Install the third-party wheels with the required hashes
and install the local Python package separately.

```sh
python3 -m pip install -r scripts/interop-validation-requirements.txt -r scripts/qir-reader-requirements.txt
python3 -m pip install --no-deps ./python
python3 -m pip check
```

Cargo and Lake need access to their locked dependencies. Run host-specific
validation on each target host.

To check the LLQ 1 exporter against a separate [LLVQM](https://github.com/llvqm/llvqm-project)
build, first build the Qleisli CLI and audit the native checker. Then run
`python3 scripts/test_interop_native.py --llvqm ../llvqm-project/bin/llvqm`.
This optional test compiles only source generated from the test cases and
checks the gate sequence, operand order and terminal slots in the resulting IR.

| Mode | Work |
| --- | --- |
| `proofs` | Rebuild and audit the schema, kernel and mathematical proofs, replay the fixed constitutional verifiers, audit QPTL and its application modules with private-axiom regressions |
| `rust` | Native-gated Rust and MSRV suites, research and lint, source contracts, semantics and representative corpus |
| `native`, `interop`, `bundle` | Complete comparison manifest, independent external validators, or fresh relocated native archive |
| `distribution` | Verified support crate and maintained-source audit with the pinned companion in v0.3.2 through v0.3.6. The v0.3.1 path uses the compiler package and source archive. |
| `full` | Size, integrity, proof, Rust, native, interop, Julia, bundle, distribution and Book checks on this host |
| `site` | Distribution plus stdlib API, QPTL HTML and site rehearsal |
| `release` | Full checks and versioned site rehearsal. v0.3.2 through v0.3.6 authenticate the approval as shown above and use the support-linked audit. For v0.3.1 set `RELEASE_APPROVAL_COMMIT` and use the reviewed requirements commit as the base. |
| `shadow` | Opt-in native driver comparison |
| `records` | Regenerate a reviewable proof-record patch in a disposable checkout |

The retained full-profile selector chooses the `full` proof lane for a change
to either `lean-kernel/Tests.lean` or
`tests/fixtures/hierarchical_prepared_v030/Current.lean`. The hosted workflow
uses its fixed smoke lane. Local `proofs`, `full`, `release` and `records` runs
explicitly replay both files.

The library, application and doc-gen4 commands use
[fetch_mathlib.py](../../scripts/fetch_mathlib.py) to request the official
`lake exe cache get` artifacts for imported Mathlib modules and their dependencies.
A `lake --no-build build` check catches missing build products before the project
build. The Mathlib-free native checker stays independent. Only `site` and
`release` generate API HTML. For QPTL HTML alone run
`bash scripts/build_qptl_docs.sh`. A new docbuild shares QPTL's package directory
after checking both locks. Its persistent doc-gen4 database avoids repeating
unchanged documentation work. The initial generation still indexes imports.
After a Git commit change, QPTL's own pages refresh their source links while
the dependency documentation remains cached.

The [constitutional CI specification](../../CONSTITUTIONALCI.md) defines the
evidence boundary. Hosted reports use `smoke`. They cannot satisfy the existing
full release verifier. The historical same-run protocol is documented below
for audit and reproduction. New hosted release receipts are no longer produced.
Do not treat local results as authenticated hosted evidence or release approval.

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

Every name-filtered Rust invocation must also report a positive libtest pass
count. The macOS source filter and the Rust smoke checks use
`scripts/run_selected_tests.py`. The parser check distinguishes runtime exits,
unsupported macro calls and unrelated punctuation. When the finite corpus
changes, review the provider counts in `tests/common/roundtrip.rs` against
the added or removed projects. The smoke check verifies those counts and the selected migration
snapshots. The full profile also verifies and executes each current project.
Dedicated Fourier, instrument, sized and decoder schedules check their own captured
output. Native comparisons check each direct Cargo test separately and
require its count in the command record. A successful exit, ignored tests or
a previous command's output cannot satisfy an empty selection.

The local `rust` stage of `full` runs `scripts/check_tooling_phase.py` on a
fresh copy of the exact commit's GMP-free support crate. Cargo selects the
library harness explicitly and runs the support-only structural phase test
by its full name. Repository fixtures are available only for that temporary
build. Published source contents and the root compiler's GMP selection do
not change.

PRs with **50,000 or more added plus deleted text lines** are forbidden. The
human-authorized exception is only the existing `MGYamada/Qleisli#307`; it does
not cover later PRs, branches or repositories. `scripts/check_pr_size.py` counts
the exact event head against the unique merge base of its exact base/head,
using Git `--numstat -z --no-renames`. A move counts as deletion plus addition.
Both size gates read the compared objects through an empty bare repository.
Git detects text and binary from the blobs without candidate, checkout, local,
user, or system attributes. Binary records are reported separately. The
first `changes` check binds repository/PR number, merge ref and both merge
parents to the workflow context, rejects missing/malformed/shallow data, and
runs during preflight. Failure of `changes` fails the `distribution` check. Non-PR push/manual runs report the PR rule as not applicable;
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

Run `bash scripts/validate_local.sh records "$BASE_SHA"` in a clean disposable
checkout whose directory name is exactly `Qleisli`. The registry records
the final directory name for the source audit. The [record verifier](../../scripts/check_initial_guarantees.py)
checks it after both Lean builds. For concurrent worktrees, use separate
parent directories such as `/tmp/review-A/Qleisli` and `/tmp/review-B/Qleisli`.
Supply a distinct exact ancestor for cumulative size, fixture and
reference checks. This path works even when the current schema records are
stale. It builds both Lean packages before the fixed verifier runs.
The producer runs the full reductions and fixed protected-output comparisons before
proposing changes to the schema registry, three current-evidence records and the
derived current continuity snapshot. Its full command streams and five-file
patch stay in the external output directory. Failed or incomplete verification
produces no successful patch. The checkout is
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

The [v0.3.6 timing observations](native-baseline-v036.md) separate
ordinary hosted job times from local driver measurements.

The experimental `run_native_ci.py --shared-drivers` option implements the
bounded driver slice of [#223](https://github.com/MGYamada/Qleisli/issues/223).
It prepares one fresh executable for the eleven existing driver commands,
then each original test explicitly selects its driver and runs its original
inputs, assertions and independent Python/Rust oracles. The generated original
Lean bodies retain exact byte identities. Preparation reports
`prepared-not-executed`. Only completed original tests count as executions.
The exact, finite, raw, observation, completion and branch-function commands
each generate and execute an independent Cargo client. In the opt-in arm,
the six distinct clients share one empty Cargo target so the common library
can compile once. Each retains its own manifest, original inputs and binary
name. The runner removes the target after that invocation. Other groups and
the standalone arm retain their existing build paths.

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

The default local runner uses fresh standalone
drivers pending equivalent execution, coverage and representative timing/shadow
evidence. The [native comparison manifest](native-comparisons.json), cases, seeds, timeouts, work limits,
actual-definition proofs, policy audits and full release/manual replay remain.
Use the existing clean-checkout and pinned-tool requirements, for example:

```sh
python3 scripts/run_native_ci.py --shared-drivers --output "$qleisli_validation_dir/native-shared"
```

Run `bash scripts/validate_local.sh shadow` or invoke the paired experiment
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
The comparison checks the original generated Main, raw stdin, stdout,
stderr and exit status for all eleven processes. It retains Cargo manifests,
locks, generated Rust sources and outcomes, six raw and five observing QIRF
files, all reported decisions and independent oracle results. It verifies
each binary against its own build and the observation companion against
that arm's bindings before comparing the two arms. A missing or changed
trace, oracle mismatch or incomplete test fails the experiment.

### Overlapping the two builds locally

Add `--overlap` only to the paired experiment. Use two or four workers
and an offline Cargo cache. The shared arm starts an empty library crate
depending on the checkout while Lean compiles the driver bundle. Cargo
gets one fewer job than the worker count. Both builds run inside the
measured preparation interval. All six Rust clients must still compile
and run in that invocation. The runner checks each manifest and compares
the lock graphs after removing just the named root package. It verifies
the setup inputs again after execution. Neither the empty crate nor a
successful preparation counts as an executed comparison.

```sh
for first in shared standalone; do
  python3 scripts/shadow_native_drivers.py --workers 4 --overlap \
    --first "$first" --output "$qleisli_validation_dir/overlap-$first" || exit 1
done
```

These reports use `qleisli.native-driver-overlap`. Keep them separate
from hosted shadow qualification. Omit `--overlap` to repeat the previous
experiment. The routine runner and the hosted workflow retain their
existing behavior.

### Measuring the hosted shadow workflow

The [manual shadow workflow](../workflows/native-driver-shadow.yml) uses
four workers in each arm on the same runner and commit. Run both orders
for the same case, base and registry condition. The source commit must be
the tip of the selected branch at dispatch. Use a reviewed, distinct
ancestor as the comparison base. With `case=source-proof` the diff must
include Rust, Lean or Qleisli source. For `case=descriptive` only explicitly
listed documents and result records qualify. The `manual-kernel` case adds
fresh replay of the library and Main plus both reduction fixtures. The
workflow never replaces full local proof, release or complete native checks.

```sh
gh workflow run native-driver-shadow.yml --ref "$branch" \
  -f source_commit="$head" -f comparison_base="$base" \
  -f case=source-proof -f first=standalone -f dependencies=cold
```

Pass `-f reverse=true` to repeat both comparisons in the opposite order
on that same runner. This optional mode keeps the original dispatch,
checkout, native verifier, shared host setup and worker count. Each order
creates separate driver outputs and support targets. The registry seeds for
the two support builds in **both** orders must match. The repeat can see
warm OS caches. It does not measure a second independent cold machine.
Select the same explicit comparison base, case and dependency condition
when comparing separate runs. Alternate the first arm where possible.

The `manual-kernel` case with `reverse=true` has a 90-minute job limit.
The other combinations retain 60 minutes. Both the
[empty](https://github.com/MGYamada/Qleisli/actions/runs/52727660774)
and [primed](https://github.com/MGYamada/Qleisli/actions/runs/52727665988)
registry runs completed fresh replay but reached the previous hour limit
during the reverse order. Retain those attempts as incomplete. Require
both support reports and the final order check from a single successful
attempt before using a two-order result.

The [December comparisons](native-baseline-v036.md#hosted-comparisons-on-2026-12-30-and-31)
retain each order and the separate whole-workflow observations. Check
the final job and the macOS queue alongside any change in support time.

The [order check](../../scripts/check_shadow_orders.py) reopens both sets
of actual process traces, oracle records, linked builds and standard-library
observations. It requires the same host, job, attempt, input and selector
coverage, then compares all four arms. Inspect `both-orders.json` alongside
the original `driver-shadow` and `support-shadow` records and the new
`driver-reverse` and `support-reverse` records. Retain per-arm times and
failures. These timings do not include the entire smoke workflow.

The same dispatch separately measures the maintained-source audit on the
current smoke workflow's longest job. The standalone arm builds the support
tools with the default release profile. The shared arm sets
`CARGO_PROFILE_RELEASE_OPT_LEVEL=0` only for this proposed routine build.
Both start with fresh targets and fresh Cargo homes. `cold` starts empty.
`primed` seeds each home from the same downloaded index and archive files,
verifying the initial inventory. Additional dependencies can still be
downloaded. The offline driver clients always use pre-fetched archives.
No project build outputs or successful results pass between arms.
Check the four companion lockfiles, linked manifests, package identity,
all audit and diagnostic observations and generated standard-library
reference. Tool binaries are checked against their own reports. These
experimental builds supply no release, package or site qualification.

The `native-driver-shadow` artifact retains both `comparison.json` reports,
individual logs, traces and disagreements. Driver wall time includes bundle
preparation. Per-command times can overlap. Cargo run timings include
compilation and execution. The independent support interval includes
fetching, packaging, all four workspace builds and the source audit.
The optional drivers are outside routine hosted smoke CI. To measure the
complete smoke workflow, use a dedicated `codex/ci-shadow-<case>` branch in
`MGYamada/Qleisli` with a lower-case alphanumeric suffix and optional hyphens.
Dispatch the same commit twice, then repeat in reverse order. Leave the
completion, release and site inputs empty. Wait for each run to finish
before starting the next one.

```sh
gh workflow run ci.yml --ref "$branch" -f support_profile=baseline -f support_commit="$head"
gh workflow run ci.yml --ref "$branch" -f support_profile=opt0 -f support_commit="$head"
```

Both invocations retain every smoke check. The only override in `opt0` is
`CARGO_PROFILE_RELEASE_OPT_LEVEL=0` for the maintained-source subprocess.
Neither comparison arm produces the normal `maintained-support` artifact.
The workflow uses the `support-experiment` prefix for both. Omitting both
inputs leaves normal behavior unchanged. Measure the run and all jobs for
one exact attempt. Pass the corresponding `ci-selection.json` from the
preflight artifact to bind the support profile to the run and attempt.
Keep the artifact IDs and digests with each measurement. Select the exact
name for that run, commit and attempt. Reject expired, missing or duplicate
matches and verify the archive digest before relying on a download.

```sh
gh api "repos/MGYamada/Qleisli/actions/runs/$run/attempts/$attempt" > "$out/run.json"
gh api "repos/MGYamada/Qleisli/actions/runs/$run/attempts/$attempt/jobs?per_page=100" > "$out/jobs.json"
gh api "repos/MGYamada/Qleisli/actions/runs/$run/artifacts?per_page=100" \
  --jq '.artifacts[] | [.id, .name, .digest, .expired] | @tsv' > "$out/artifacts.tsv"
gh run download "$run" -n "ci-preflight-$head-$attempt" -D "$out/preflight"
gh run download "$run" -n "support-experiment-$head-$attempt" -D "$out/support"
python3 scripts/measure_ci.py "$out/run.json" "$out/jobs.json" --smoke \
  --validation "$out/preflight/ci-selection.json" --comparison-host "$out/support/comparison-host.json" \
  --output "$out/summary.json"
```

For a separate paired driver run, use its own run and job snapshots,
download `native-driver-shadow-$head-$attempt` and pass the top-level
`comparison-host.json` to `--comparison-host`. Omit `--smoke` and
`--validation` for this run. Only experimental jobs emit that host record.
It binds the run, attempt, commit, job and selected arm to the runner image
version, architecture, CPU model, available logical CPUs and memory limit.

### Comparing original regression inputs

After the native build and audits, run the eleven manifest driver suites
in both modes to check coverage independently of the small-system timing
experiment. Select a fresh external directory for each run.

```sh
python3 -B scripts/shadow_native_drivers.py --manifest-cases --workers 4 \
  --first standalone --output "$out"
```

The [comparison](../../scripts/shadow_native_drivers.py) keeps every original
case selector, including `--small --semantic` for the semantic QFT suite.
It adds a record path where needed. It checks the actual generated source,
input and output streams, independent oracle reports and companion files.
The `qleisli.native-driver-coverage` record lists all omitted groups.
Command times diagnose individual runs only. Exclude them from performance
claims. This subset cannot replace the complete native suite, fresh proofs
or a release check.

For a [hosted comparison](#measuring-the-hosted-shadow-workflow), add
`-f manifest_cases=true`. The extra step runs after the timing experiments
and uses fresh targets in `driver-coverage`. Inspect `comparison.json` in
that directory and retain the original traces even on disagreement. Check
the manifest digest, source, toolchain, run and attempt against the selected
checkout. Require matching observations and independent oracle counts for
all eleven selectors. `measure_ci.py` labels the step `manifest-coverage`.
Exclude the entire dispatch from workflow timing comparisons. The existing
timeout still applies, so run reverse-order timings separately.

### Isolating the support registry in a complete smoke run

For a new comparison, add all three inputs below to each `ci.yml`
dispatch. Keep the branch and commit fixed. Use an ancestor that
changes production source or proofs, or a descriptive-only change
classified by the existing CI policy. The preflight checks the actual
diff and records its paths. Every smoke job still runs.

```sh
gh workflow run ci.yml --ref "$branch" \
  -f support_profile=baseline -f support_commit="$head" \
  -f support_registry=primed -f support_case=source-proof -f support_base="$base"
```

Run both `baseline` and `opt0` twice in opposite orders. Use `cold`
for an empty Cargo home and `primed` to fetch with the exact support
and companion locks before timing the audit. Only registry index
files and checksum-checked archives enter the primed home. The support
subprocess then runs Cargo offline. The kernel, compiler, metadata
checks and route matrix use their ordinary settings. Include the setup
time in total runner and feedback time. There is no project build cache.

Pass `--support-registry "$out/support/support-registry.json"` to
`measure_ci.py` as well as the selection and host records. Compare the
full registry digest and archive digest separately. Preserve other
differences including runner queues, CPU, memory and host image. Cold
and primed describe only this support step. Neither observation measures
the eleven-driver experiment or establishes a proof or release result.
Compare like hosts and keep unmatched observations separate.

The summary keeps
initial queue, per-job start offsets, observed queue and step times, feedback
and summed runner seconds distinct. Missing queue observations stay unknown.
Before adoption compare matched source/proof, descriptive and manual runs
with the same workers, cache conditions and obligations. Keep standalone
drivers and ordinary support builds if improvements fail to reproduce,
timing is incomplete, or any decision, audit or coverage check differs.
The rollback is to omit `--shared-drivers` and leave Cargo release settings
unset. Full and release validation retain their normal build and replay
commands throughout.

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
rejects 50,000 or more added plus deleted text lines. Raising a budget
requires explicit human instruction; changing config, adding an ignore rule,
relocating or compressing required records to evade a budget is unauthorized.
Keep protected sources, proofs, counterexamples, notices and historical evidence.

`check_fixture_budget.py --hosted` runs in `changes` during preflight.
Totals count the exact checkout Git tree, using uncompressed **stored blob
sizes per path**, including dotfiles and repeated content. Symlinks, gitlinks,
missing roots and malformed data reject. Canonical Git LFS pointer fixtures
reject without fetching external payloads. Stored archive bytes are counted;
expanded archive contents and external payloads are not measured. PR additions
use the event's exact base/head and unique merge base with no rename detection;
moves into a fixture path count as additions. Binary changes are reported
separately, and deletion counts cannot offset additions. Non-PR push/manual
runs still check committed totals. A violation fails the `distribution` check.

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

On 2026-12-07, the maintainer approved retaining the 150 MiB limit and using
the original v0.2.5 commit for four historical validation records outside
current tests and guarantee checks. See the
[archive references](../../tests/fixtures/verification_v025/README.md#archived-validation-records)
for the exact files and replay commit.

The maintainer authorized lossless consolidation of the historical common-AST
implementation packet and, on 2026-10-10, seven historical frontend validation
log groups after reference and budget preflight. Each
`*.archive.json` manifest binds the entire original inventory to the original
Git commit; `check_fixture_archives.py --git-baseline` compares every byte and
executable mode in local `full` and `release` validation with full Git history.
Hosted preflight checks fixture budgets and references. The local comparison
rejects omitted, duplicate, nonregular, changed and
out-of-prefix members. Each archive has an additional 150 MiB expanded-content
and 18,000-member ceiling. This archive check supplements the stored-size gate;
it does not waive budgets or authorize future automatic record deletion.
Current executable fixtures remain ordinary files; historical member references
remain recoverable from the archive and Git. Archive checks never run records.
Keep routine validation output outside `tests/fixtures`; retain focused first
sources, counterexamples and changed-result evidence instead of copying complete
logs or source inventories for each toolchain. Consolidating another historical
group requires checking its current consumers and exact original inventory.

The two maintained current inventory/coverage views are plain UTF-8 JSON at
`tests/fixtures/verification_v022/inventory.json` and
`tests/fixtures/verification_v029/coverage.json`, read and written only through
`scripts/current_metadata.py`. Each value has exactly one accepted text: one
entry per line, nested containers compact up to 480 UTF-8 bytes, inventory
source rows on one line and sorted by path, and both inventory `pinned_files`
tables sorted by key. Readers refuse any other bytes, more than 16 MiB, links
and retired `.json.gz`/`.json.xz` siblings; `python3 scripts/current_metadata.py
--write` rewrites a hand edit canonically. Inventory re-pins of rows at least
one line apart merge in Git. Each VM29 surface binding covers one group or
boundary (`check_production_coverage.py --rebind ROW`). Claim review is
separate from structural review.

For Rust files with an inventoried public function, the group binds named
public declarations, signatures including `const`, `async`, `unsafe` and
`extern` qualifiers, explicit trait impl headers, public named and tuple
fields on public structs and unions, `pub use` trees, public static and
constant signatures, and the existing `MAX_` and `DEFAULT_` capacity records.
The scanner records written syntax without resolving imports, evaluating
configuration or expanding macros. It masks comments and literals, including
ABI string contents. VM22 alone pins changes confined to function bodies,
other initializers, restricted fields, attributes and details outside that
syntax in these files. Constructor and capacity records still apply.
Files without an inventoried public function also bind their entire source
digest in VM29.
Only these two views are text: the other compressed fixtures stay compressed
under the fixture budget.
Immutable-Git reference inspection reads the exact selected blob. It refuses
a historical compressed current-view HEAD explicitly, rather than omitting its
fixture edges; its matching historical checker remains in Git. Base comparisons
still use path-only trees. No historical metadata or proof result is rewritten:
released records keep the old paths and digests, and Markdown under `release/`
may keep linking a retired XZ path while its successor exists.

Fixture retention separates live test inputs/expected outputs and their source
maps from historical validation/provenance. Keep authoring first sources and
observations, active inputs, protected constitutional records and notices. A
reviewed historical log group may use the existing lossless archive format:
retain every original byte and mode, the complete inventory, exact source commit
and SHA-256, and run `check_fixture_archives.py --git-baseline`. An archive is
inert evidence; it never supplies a passing test or proof. Do not archive an
active consumer's inputs or execute archived commands.

`check_fixture_references.py --hosted` runs during preflight. It reads the
exact event checkout's Git blobs and rejects new fixture paths with no rooted
test/script reference or transitive manifest reference. Manifest-only cycles
and self-declared approval are insufficient. The reviewed pre-retention tree
`22dccc5bdbf62f802f12fe7ce457132ae51e036d` is a historical baseline, not a claim
that every old file is consumed; new paths are checked on pushes and PRs.
Additions since the event's exact PR base or previous push are checked too,
so reintroducing a removed historical path cannot evade the gate. A new ref,
or a forced push whose previous commit is absent from the checkout, has every
addition in the head's history after that baseline checked instead; other
pushes without their previous commit fail closed.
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

Changes to constitutional records, workflows, the Reference or verification
policy require full local validation. Hosted source identities alone cannot
establish preservation. Review enforcement changes independently.

Edition coverage distinguishes filesystem projects from exact historical
experiments, including refused filesystem authoring attempts.
[`scripts/edition_history.json`](../../scripts/edition_history.json) pins the
following six records under `tests/fixtures/`. The checker reports their
31 historical manifests and 64 sources separately.

| Record root relative to `tests/fixtures/` | Manifests | Sources |
| --- | ---: | ---: |
| `constitution_v030/routed-control-commutation` | 14 | 42 |
| `authoring_sessions/operation-application-v030` | 1 | 1 |
| `authoring_sessions/const-parameters-v030` | 8 | 8 |
| `authoring_sessions/structured-exit-v030` | 6 | 6 |
| `authoring_sessions/general-arrows-v030` | 1 | 6 |
| `authoring_sessions/direct-arrow-adjoint-v030` | 1 | 1 |

The routed control generator passed source strings directly to `ParsedProgram`
and never read its manifests. The operation-application record includes the
first invalid manifest, source and CLI refusal. Its corrected second attempt
receives ordinary edition coverage. Only the pinned inputs qualify. Changed
or additional inputs and ordinary projects require valid schema-2 manifests.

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
the current Lean source closure. Hosted checks verify identities. Local proof checks also compare elaborated types, axioms and the complete Acceptance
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
including private and generated helpers. Test sources combine kernel-checked
proofs with `#guard` assertions. Lean's evaluator checks each `#guard` Boolean.
Passing this executable test supplies no kernel proof. The source policy
forbids `#eval` and native proof evaluation.

Concrete runtime static-header, Basis/Nat substitution and signature comparisons
run in `tests/runtime_static.lean` through the existing compiled native harness.
They are executable tests, separate from the general correctness proofs in the
production modules and small header reductions in `QleisliKernel.Tests`.
Expanding a complete symbolic checker for each example is not needed to prove
those general properties; compiled comparison success is not a kernel proof or
source/runtime preservation claim.

Every native bundle lane uses a fresh copy, audits the compiled declarations
and runs `leanchecker --fresh` on both `QleisliKernel` and `Main` before
the relocated acceptance and rejection tests. The manifest records the lane,
source and file hashes, replay results and per-command times. Only the full
lane qualifies for release archiving. The paired build and GMP relinking
exercise run the same two replays in the toolchain used to build the checker.
The unlinked CI compilation job issues no checker or package receipt.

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

Local Rust, full and release validation use `--quick`. Exhaustive corpus
execution remains opt-in. The hosted smoke profile omits corpus execution.

The representative corpus run checks all 127
shipped entries, both X/Y measurements of 20 deterministic representative entries
stratified by source and existing qubit width, twelve selected type-correct semantic
faults and all rejection cases. It omits the other matrix entries, all additional
protocol probes and 90 semantic faults. The report explicitly names this reduced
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

v0.3.1 is the last release of the `qleisli` CLI crate on crates.io; the root
manifest sets `publish = false`. For later releases, the companion tools
`qlirgo`, `qlilint`, `qlifmt` and `qlidoc` depend on the `qleisli-tooling`
support crate rather than on a `qleisli` registry release. The ordinary audit,
`scripts/check_maintained_support.py`, packages that crate from the
candidate's Git tree and verifies the Cargo archive. It checks the four
original workspace locks of the companion revision pinned by
`[support-pair."<version>"]` in `qleisli-companion.toml`, then builds all four
workspaces against the verified archive. A Cargo resolution that contains a
`qleisli` crate fails. [Maintained Qleisli source](#maintained-qleisli-source)
describes the evidence. This source-linked run is pre-publication evidence.
Registry-companion qualification is a separate step: it needs the published
`qleisli-tooling` crate and the published qlirgo release, used through qlirgo's
normalized Cargo package with no checkout, dependency patch or source
substitution. A passing source-linked run does not qualify the registry
package.

The v0.3.1 pairing used the registry route. Its checks built the companion
against the Qleisli candidate's checked `.crate`, after verifying its digest
and commit against the distribution report, through an explicit Cargo source
override. The companion kept its exact dependency declaration and the
lockfile that `[pair."0.3.1"]` pins by commit and SHA-256. Its
official distribution required the published registry dependency and
supported-host installation.

Build the [standalone analysis commands](../../qdb/PLAN.md#development-cargo-environments)
with their locked manifests. Copy `qlt`, `qdb` and `qcp` to the Git-ignored repository-root
`bin/` directory and compare their JSON output with the integrated commands
on the same source and selected native checker. Use explicit paths with
the driver absent from `PATH`. Run `python3 scripts/check_analysis_commands.py`
with `QLEISLI_KERNEL` set. The script uses `QLEISLI_BIN` or `target/debug/qleisli`
as the reference driver. Set `QLEISLI_ANALYSIS_BIN` to select a separate directory for all three binaries. This comparison runs offline without the optional QPTL worker.


Local distribution checks use the exact package from the checked candidate
and the source and lock in `qleisli-companion.toml`. Release mode requires
the approved companion and independently reviewed scope instead.

The audit runs lint with denied warnings and formatting in check mode under
each maintained manifest in `stdlib/` and `examples/`. Its report records
every input path, excluded source trees, embedded std, tool hashes and the
qlidoc inventory. It also exercises successful checking, denied lint and
format-only failure on disposable inputs.
Local site validation also stages the public stdlib signatures and qlidoc
output, generates QPTL API HTML and checks a commit-bound theorem link and
QPTL search index for the native reference. It rehearses a later Book deployment with the release
payload preserved byte for byte.

The main Pages publisher treats `gh-pages` as an untrusted mirror. On an
ordinary main push, the version directories must exactly match
`published_manifests()` in `scripts/assemble_release_site.py` on protected
`main`. The publisher verifies each `release-site.json` against its recorded
SHA-256, then checks every file against that manifest before and after
copying it alongside the moving root Book. This includes v0.3.1 even when
it is the only release. Its manifest digest comes from the fixed
[published tree](https://github.com/MGYamada/Qleisli/tree/37f3cb7b62d62f92e3fa26517819357fb719cc37/v0.3.1).
An extra, missing or changed release blocks publication.

On 2026-12-15 JST the GitHub branch and rules APIs showed no protection
or branch rules for `gh-pages` at `2ab418c4a2d2e3b4172e672c87aff788596565d1`.
The collaborator list showed only the owner MGYamada with push access.
The protected-main `deploy-pages` job has a token with `contents: write`.
This snapshot does not enumerate external apps or other credentials.

Starting with 0.3.2, `bash scripts/validate_local.sh site` stages the native
qlidoc HTML with the search, source and verification pages. It renders the API
with the same support-linked tools and audited checker used for the maintained
source audit. The reference receipt binds the rendered inventory to the
candidate, checked std and exact qlidoc executable.
Staging requires the search page to list each public declaration and
reexport in the qlidoc Markdown inventory exactly once. Each result opens
the declaration's own section; a reexport opens its original declaration.
Each module page must have exactly one section for each public declaration
and reexport in that module's inventory.
Assembly also verifies the exact companion support crate against the
candidate's Git tree. The stdlib reference receipt pins the maintained-source
audit, and assembly compares the checked workspace locks, qlidoc, checker,
bundled std and source identity against that audit and the actual crate.
Its receipt records the original qlidoc index hash and the published index
with the link back to the version's Book. The versioned Book links to the
native reference and the existing QPTL API through its API Reference chapter.
The version 2 site receipt uses the `stdlib-html` input. The published
0.3.1 receipt continues to use version 1 and `stdlib-markdown`.

The mixed-site rehearsal reads the published 0.3.1 baseline from the fixed
Pages commit and verifies its manifest and every retained file. It serves
the assembled versions together under `/Qleisli/` and checks the native
search assets. Every documented declaration links to one line of its own
module source that declares it. A reexport lands on its `pub use` line and
links to the original declaration. Declarations and verification records
must link to each other. `qft` and `qft2` remain named witnesses, and `qft2`
links to its Lean verification record. The same run checks the existing
0.3.1 QFT page. [#882](https://github.com/MGYamada/Qleisli/issues/882)

Run the read-only [site rehearsal](../workflows/v034-site-rehearsal.yml)
on the candidate before any versioned publication. Select `product_version`
explicitly for v0.3.5 or v0.3.6 and supply the reviewed commit and tree. The default
remains v0.3.4. Compare the checked site with the registered mirror and
retain the browser result.

The read-only [v0.3.3 rehearsal](../workflows/v033-site-rehearsal.yml)
requires the full commit at the selected ref. It builds the Book, native
checker, support-linked tools and pinned QPTL reference in the same run.
It reads the current Pages mirror and compares the retained versions
with the independent publication register. After simulating a later root
Book refresh, Chrome follows the legacy deep link and checks native
search, source and proof links, assets and Book navigation under each
registered native prefix and the candidate prefix. A failed browser check
fails the rehearsal. The run retains the receipts and browser result.
Version promotion still requires the separate protected-main process.

The v0.3.2 QPTL reference contains QPTL's own module pages, navigation and
search index. Dependency links open the retained v0.3.1 page when the generated
HTML matches it byte for byte. Other references link to the generated upstream
source permalink when available and to the public upstream reference otherwise.
Assembly verifies the complete doc-gen4 output against its receipt before
selecting the project files. Composition checks the
[GitHub Pages 1 GB limit](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits)
with both versions and the root Book present.

### Rehearsing the corrected v0.3.2 reference

The original source audit for `c194dfdaf` uses qlirgo `f3e0b330b`. Its
qlidoc includes earlier example and theorem records. Keep this audit intact.
For this candidate, run the additional local rehearsal from a separately
reviewed, clean Qleisli verifier checkout. Use a clean candidate for
`CANDIDATE` and a clean [qlirgo #229](https://github.com/MGYamada/qlirgo/pull/229)
checkout at `b92503037a0d1475fd1321c9391cf45ab11e304c` for `QLIRGO`.
It must have the full source history including the reviewed support commit.
The verifier checks the source inventory before running any qlirgo scripts.

Use absolute paths, a new output directory outside all three checkouts,
the local validation toolchains, the frozen Cargo cache, the reviewed GMP
build environment and the candidate's built Lean imports. Set `LEAN_BIN` to
the pinned Lean 4.35.0 bin directory. The following commands run locally.
The candidate repository must also contain the immutable Pages commit.

```sh
set -eu
export CARGO_NET_OFFLINE=true RUSTUP_TOOLCHAIN=1.99.1
export PATH="$(dirname "$(rustup which --toolchain 1.99.1 rustc)"):$PATH"
python3 -B scripts/replay_v032_pages.py build --root "$CANDIDATE" \
  --qlirgo "$QLIRGO" --lean-bin "$LEAN_BIN" --work "$WORK"
(cd "$CANDIDATE" && bash scripts/build_qptl_docs.sh)
mkdir "$WORK/retained"
git -C "$CANDIDATE" --no-replace-objects archive \
  37f3cb7b62d62f92e3fa26517819357fb719cc37 v0.3.1 > "$WORK/previous.tar"
tar -xf "$WORK/previous.tar" -C "$WORK/retained"
python3 -B scripts/replay_v032_pages.py assemble --root "$CANDIDATE" \
  --work "$WORK" --retained "$WORK/retained"
```

The first command builds the CLI and native checker and runs the original
maintained source audit. It stages the reviewed 15-file transition in a
private Git object store and reruns the examples and Lean theorem. Only the
plan and measured record may change after the transition. It builds all four
workspaces again at the same absolute path with a new target directory, then
replays the record using the resulting qlirgo. Only qlidoc may change among
the four tools. Only `evidence.html` may change in the native reference.
The two audits must agree on the support package, four workspace manifests
and locks, native runtime, toolchains, effective std, projects and probes.

Keep the output directory and the source repositories together until review
is complete. The assembly step checks the exact verifier, candidate, staged
objects, measured executables, both audits, native files and rendered evidence.
It verifies the QPTL source stamp and full input, checks the retained release
and rehearses the next main Book update. Only then does it move the site to
`$WORK/v0.3.2`. This run is local. It does not issue hosted CI, release or
Pages approvals. Changes to the candidate, companion or rendered contract
require a new review of the pins and checks.

### Manual v0.3.2 Pages promotion

Before selecting a release archive, review the exact native output produced
by the qualified companion. Replay the two stdlib examples and the Lean
theorem at the selected Qleisli commit. Check the proof statement, premises,
executable identities and toolchain against the rendered record. In the
independently approved requirements, bind `scope.pages_evidence` to these
two fields in `$WORK/pages-evidence.json` from that reviewed producer run.

- `reference_sha256` is the lowercase SHA-256 of the native stdlib input
  receipt, including the exact companion tools and the support audit.
- `native` is the producer's complete `html` map of relative paths and
  lowercase SHA-256 values after adding the Book link.

Obtain these values independently of the site archive. The publisher verifies
the requirements digest, both fields, the runtime and proof source commits,
the example checks and execution results, and the Lean replay status before
accepting the extracted site. An earlier review lacking this selection cannot
qualify the site. Keep the source qualification and the issue #882 decision
separate. Continue to retain the immutable v0.3.1 reference.

1. Verify the [release requirements](#local-validation) and candidate identity
   against the `v0.3.2` tag. After completing the release gates, use the
   separately reviewed [Pages rehearsal](#rehearsing-the-corrected-v032-reference)
   for this candidate. Set `REHEARSAL_DIR` to its exact `$WORK` directory and
   create the Pages archive. Do not substitute the ordinary audit output.

   ```sh
   COPYFILE_DISABLE=1 tar -czf qleisli-v0.3.2-pages.tar.gz -C "$REHEARSAL_DIR" v0.3.2
   shasum -a 256 qleisli-v0.3.2-pages.tar.gz "$REHEARSAL_DIR/v0.3.2/release-site.json"
   ```

2. Attach `qleisli-v0.3.2-pages.tar.gz` to the GitHub Release for the exact tag.
   A draft Release can stage the archive. Record the asset ID and compare its
   reported SHA-256 with the local SHA-256.
3. Obtain the repository owner's decision as a comment on
   [#882](https://github.com/MGYamada/Qleisli/issues/882) with the following exact
   text after substituting the full IDs and hashes. The publisher requires
   matching GitHub `created_at` and `updated_at` timestamps. If the decision
   needs correction, post a new comment and use its ID.

   ```text
   Approve Qleisli v0.3.2 Pages for `CANDIDATE_SHA` from release asset `ASSET_ID` with archive SHA-256 `ARCHIVE_SHA256` and manifest SHA-256 `MANIFEST_SHA256`.
   Release requirements `REQUIREMENTS_SHA` and approval `APPROVAL_SHA`.
   ```

4. Start the workflow on protected `main` with that comment ID.

   ```sh
   gh workflow run ci.yml --ref main -f "pages_release=v0.3.2:$COMMENT_ID"
   ```

   The publisher verifies the release tag, the separately approved criteria,
   the owner's Pages decision, the archive digest and the manifest before
   staging the site with the retained releases. Composition refuses a full
   site above 1 GB before mirroring or deploying it.

5. After successful promotion, add the version and the manifest SHA-256
   from the owner's verified decision to `published_manifests()` by reviewed
   change on `main`. Cite the decision and the successful publication run.
   The manual promotion alone can introduce that new digest. Ordinary
   deployments refuse the new directory until this record lands. Never
   derive the digest from the current mirror. A local rehearsal simulates
   registration with its separately supplied candidate digest in temporary
   storage and leaves the publication record unchanged.

## Native comparisons (#206)

The native-acceptance task also replays the frozen 799 artifact/request pairs
in explicit `R_3` and `R_infty` domains. Every originally accepted pair
requires a fresh Lean check of canonical inclusion. The runner checks that
the inclusion handle retains the original artifact, request and live Raw
view. Process and protocol failures fail the comparison.

The same task tests the kernel's bounded request stream. It compares each
framed decision with the response from a fresh single-request process and
checks that replies arrive before input closes. It also exercises truncated
frames, oversized frames, the 256-request limit, and a flat array that fills
the largest packet. On Unix the ordinary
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
first project remains immutable. Before calling the supplied compiler,
`current_source_fixtures.py --check` validates the registered migration chain
and records project-relative hashes for `.qli`, `Qlirgo.toml` and `Qargo.toml`
files in `source_sha256`. If the project root has no manifest,
`ancestor_manifest_sha256` records the manifest or pair in the nearest enclosing
directory with a manifest, using repository-relative paths. These observed
ancestor hashes are separate from the pinned project snapshots. Before launching
the compiler, `--check` refuses a missing in-repository manifest or a symlinked
inherited manifest. The script propagates compiler refusal and rejects missing
or changed mappings.

The groups live in `source-checks.json`, with applicable producer lanes, required
tool versions, prerequisites, preparation groups and per-command timeouts.
The internal runner accepts `--partition differential` or `--partition remaining`
only with the complete `rust-latest` or `rust-msrv` group. Each selection keeps
fresh native preparation, its existing whole-command guard and complete test
harnesses. Plans and results retain the canonical command list, selected indices
and omitted indices. A successful partition does not complete the Rust suite.
Without that explicit option, the existing complete group runs unchanged.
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
metadata, and schedules at most two harnesses together. On macOS a second
`cargo test` can replace the CLI while the first harness launches it,
even when Cargo reports a fresh binary. Run one Cargo invocation at a time
there. The report records the requested worker limit and the effective count.
Cargo retains its normal runtime environment. Each ordinary harness runs
every default case with two test threads and no test-name filter. Exact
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

The local distribution command runs the complete offline source suite.
The hosted `ci-preflight` group checks whole-tree Git whitespace and CI
infrastructure regressions in parallel with other jobs. Its local invocation
includes unstaged, staged and non-ignored untracked inputs; a clean hosted
checkout checks the complete committed tree. `check_whitespace.py --committed`
can separately inspect HEAD. Git attributes preserve frozen evidence bytes;
the seven exact migrated Basis paths retain only their inherited final blank
lines, while other whitespace rules and source-map identity checks still apply.
Preflight command logs and explicit unexecuted checks share the normal result
report and selection artifact, including on failure.
The early `source-integrity` group checks linked VM-22/VM-29 source identities
before full local builds.
Later repository checks retain their full rejection regressions.
`--plan` displays these without executing or installing anything. The Rust and
MSRV groups build/audit the native checker before running tests; their separate
lint/research groups retain the original Clippy and research checks. The MSRV wrapper also selects matching
compiler, rustdoc and Clippy binaries. `source-semantics` preserves the seeded
differential and frozen-artifact comparisons, and `book` checks mdBook's exact
version before building and checking rendered links.

For individual MSRV commands, use `python3 scripts/run_msrv.py` followed by the
Cargo arguments. It fixes PATH, rustc, rustdoc and Clippy together. A separately
queried Rustup version does not establish which compiler Cargo finds on PATH;
local validation records must identify the tools that actually execute.

The local `full` and `release` modes run the 33 static checks in
`repository-integrity` and the entire release-policy suite. The static checks
use Python 3.11+ and Git with full history for the historical archive comparison.
Hosted preflight checks that a smoke result cannot issue a release receipt.
Constitutional continuity against the reviewed
base is a separate `check_constitution.py --base-ref COMMIT` invocation because
the base is supplied by the review or event, not chosen by a command manifest.
A hosted push uses its previous commit. A new ref, or a forced push whose
previous commit is absent from the checkout, has no continuity base, as in the
fixture-reference rule; other pushes without their previous commit fail closed.
Results bind tracked and untracked working inputs, observed tool versions, the
chosen compiler/kernel bytes and commands, including explicit unexecuted
commands after a failure. Versions are checked before and after execution;
missing or mismatched tools fail before checks are run. Build preparation can
replace its declared native checker, whose bytes are bound before its consumers.
The common runner retains the native runner's bounded Cargo settings, omits
ambient compiler overrides, and records the selected environment. The local
Rust stage builds the source-check CLI with the same debug and incremental
settings. The nested VM22 integration test can otherwise replace the selected
binary at `target/debug/qleisli`. The final compiler digest must still match.
A local `CARGO_TARGET_DIR` may select a separate build directory for each
toolchain.
Source checks accept a development working tree and reject changes during the
run. Their reports are diagnostic evidence, not release receipts.
Both source checks and native comparisons use `ci_runtime.py` for their fixed
execution environment, command records, process-group termination and owned
scratch cleanup. Each caller retains its own source binding, toolchain checks,
selection and coverage requirements. Moving this shared mechanism does not
cache acceptance decisions or remove any native comparison.

The compiled audit regression suite builds its neutral reduction-root fixtures
once per invocation with the pinned Lean compiler. Each mutation retains its
own directory, freshly compiled runtime roots and fresh execution of
`lean-kernel/Audit.lean`. A fixture that imports the mutation is rebuilt in that
directory. The real project audit and its release evidence remain separate.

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
regressions extend that historical set. Full hierarchy execution also compares native-only
decisions and named-QPE residual/reference coefficients against independent
small-system oracles. These tests do not claim a universal parser/compiler proof.

The current manifest contains 72 groups and 122 commands. The finite-carrier group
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

This section records the former hosted protocol consumed by the retained
release verifier. Its producer jobs and dispatch inputs are retired. The
current local release command produces validation artifacts for review only.
The following instructions describe historical runs and their evidence.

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
Both v0.3.1 and v0.3.2 require an unedited owner comment. The gate requires
GitHub to return identical `created_at` and `updated_at` timestamps. This
checks for edits visible at GitHub's timestamp precision. To correct a
decision, post a new comment and bind its URL in the approval record.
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

The Cargo package excludes historical fixture records, archived snapshots
and experimental material, while retaining production sources, executable
fixture inputs, migration maps and notices. All tracked records and experimental
sources remain in the complete GitHub source archive, whose full tests and
proof checks remain required. The distribution report records the compressed
crate size for information only. Repository size budgets still apply.
Use the complete source archive to reproduce historical validation and proof
maintenance, rather than the reduced Cargo package.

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
