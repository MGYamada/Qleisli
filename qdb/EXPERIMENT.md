# Experimental finite debugger

The [#457 experiment](https://github.com/MGYamada/Qleisli/issues/457)
reports observations about a selected implementation. QDB cannot issue
accepted handles, replace a request, or establish source, compiler or target
correspondence. The matching Mathlib-free native verifier remains required.
Ordinary check, build, run and debug need no model or Lean development
environment. A prebuilt QPTL proof worker is future work.

[QPTL #347](https://github.com/MGYamada/Qleisli/issues/347) supplies the
mathematics and tactics. QDB owns the binding and proposed search under
[#814](https://github.com/MGYamada/Qleisli/issues/814).
The [full debugger #51](https://github.com/MGYamada/Qleisli/issues/51) and
[public CLI #232](https://github.com/MGYamada/Qleisli/issues/232) remain
separate v0.4.0 decisions. This experiment changes neither the production
acceptance rules nor the constitutional proof status.

## Offline commands

Build with `cargo build --locked --bin qleisli` and select the matching
native checker using `QLEISLI_KERNEL`. Run from the repository root.

```sh
example=tests/fixtures/authoring_sessions/analysis-v035/first-source
target/debug/qleisli debug "$example" --entry=main::hh --claim=I --format=json
target/debug/qleisli profile "$example" --entry=main::hct --target=clifford-t --format=json
target/debug/qleisli test tests/fixtures/authoring_sessions/analysis-v033/simulation --format=json
```

To investigate a failed numerical test, save the JSON from `qleisli test`
and select its `case_id` with `qleisli debug ROOT --qlt-report=FILE --case=ID`.
Repeat the source and any `--qrate` and `--doc` selections.
The debugger reruns the original tests through ordinary acceptance and
compares the full case. Its assurance remains a floating-point observation.
Select a numerical mismatch. The debugger identifies missing cases, passing
assertions and exact mismatches before rerunning the suite. A different or
missing case in the rerun gives `stale_subject`.

For exact diagnosis the native hierarchy checker binds the requested source
instance or the explicit `--artifact=FILE --request=FILE --edition=2026`
pair. With `--entry` the source judgment checks every loaded declaration.
Concrete checks follow the entry, its dependencies and their evidence, as
in QLT and QCP. QDB traverses implementation definitions in port order, tracking
ownership rearrangements. The search path rejects an unmatched final permutation.
The proof profile accepts one or two separate Bit ports, no assumptions,
and R₃ identity, H, X and Z layers. A one-wire H-Z-H sequence can represent X.
Products are written in matrix order, with the rightmost layer acting first.
The independent claim is identity, or Z on one bit. A two-bit product of
length m costs 4m nodes including the target. The replay ceiling is 8,192.
Unsupported shapes, including other basis trees, receive no proof.

## Ordered replay

Use `--exact` to compare a checked word and its final output order with
an independent claim. The command runs locally. It cannot be combined
with `--thinking`, `--codex` or `--method`. The
[worked examples](../tests/fixtures/authoring_sessions/analysis-v036/README.md)
include both a sign change and a swap.

```sh
example=tests/fixtures/authoring_sessions/analysis-v036/first-source
report=$(mktemp)
target/debug/qleisli debug "$example" --entry=main::crossed --claim=I --exact --format=json > "$report"
target/debug/qleisli debug "$example" --entry=main::crossed --claim=I --exact --replay="$report"
```

The draft `qdb.ordered.v1` obligation records the exact claim, ordered
interface, native request, checked subject, implementation word and output
layout. It also records identities for definitions, hierarchy proofs,
source and standard library when available, the proof worker and its
environment pin. `obligation_sha256` covers that object. Supply
`--expect-obligation=SHA256` to refuse a changed input before proof work.

`source_map.entry` identifies the original declaration name. The first
64 entry steps carry available source coordinates, including callees.
Columns count Unicode scalar values starting at one. The IR pointer locates
the root body in the checked definition table. Source steps support navigation
without asserting a one-to-one correspondence with lowered gates. For a
native-checked `--artifact=FILE --request=FILE --edition=2026` pair the
report uses a null source map and retains the IR pointer.

The host evaluates each wire in exact R₃ arithmetic and combines the two
matrices with the first wire as the low axis. The replay bound permits
4,096 one-wire factors, each charging 16 units, and at most one 16-entry
tensor product. A rewire changes the output row index only.
`comparison.witness` records the requested coordinates, the row before
the final rewire, and both exact values. QDB distinguishes a global
minus sign, an output permutation that alone accounts for the difference,
and other entry discrepancies. This classification uses the full matrix.

For a Lean run, supply the same `--qptl=DIR` on both commands above.
The embedded offline worker independently calculates signed integer
numerators and a common power of √2. It rebuilds the checked equality
or a theorem for the differing entry, including the output swap when
present. The latter proves both values and their inequality. QPTL's
Hadamard-square theorem supplies the coefficient relation. The axiom
audit below applies. The proof covers the regenerated QPTL statement.
The host decoding, whole-matrix fault classification and source map
remain observations. An unavailable environment or failed tactic
leaves the proof inconclusive even when the host found a difference.

Replay compares the reconstructed goal, witness and entire result with
the saved report. It reruns Lean for a proof report. A proof cannot be
downgraded to a host-only observation on replay. A changed input, witness,
proof digest or dependency refuses replay. Saved report text never
becomes a Lean expression or executable code.

## Optional local proof environment

The first recorded configuration is a macOS arm64 development build.
Use Python 3.11 or later and the already provisioned elan toolchain
`leanprover/lean4:v4.35.0` with the locked Lake dependencies in `qptl`.
The [build snapshot](macos-arm64.json) binds the native executable,
Lean binaries, QPTL source files, dependency commits, and local compiled
module inventory. The worker verifies the release in the QPTL lakefile
and the last commit affecting the clean, tracked `qptl/` tree. Use a full
checkout with that history and provisioned dependencies.
Binary hashes can vary across builds. A matching version string alone
does not suffice. Other builds need their own reviewed pins compiled into
the debugger. The user-provisioned host, Python, filesystem and toolchain
remain trusted. The worker never installs packages or searches PATH for Lean.

```sh
target/debug/qleisli debug "$example" --entry=main::hh --claim=I --qptl="$PWD/qptl"
target/debug/qleisli debug "$example" --entry=main::hx --claim=Z --qptl="$PWD/qptl"
target/debug/qleisli debug "$example" --entry=main::neg --claim=I --qptl="$PWD/qptl"
python3 -I -S qdb/test_worker.py
python3 scripts/test_qdb_experiment.py
```

With no proof directory, the CLI reports the obligation only. With a
matching directory, the embedded Python worker checks the fixed Lean
template in a fresh directory with an explicit search path, one Lean thread,
warnings as errors, and a 120 second timeout. The only allowed dependencies
in the final axiom audit are `propext`, `Classical.choice` and `Quot.sound`.
The worker never imports, evaluates or interpolates provider-supplied code.
An equality requires the checked proof. A separate integer matrix calculation
retains the common power of √2 and the sign to check an unequal entry.
For two wires, row and column each use the first wire as the low bit.
Against identity, IZ first differs at (2, 2) and ZI at (1, 1).
A negative report can therefore have both a failed tactic and a witness.
The `status` describes the result and `reason` describes the proof attempt.

## Comparing searches

Generate untrusted inputs in a fresh directory. The generator uses the
ordinary lowering of a small alphabet and assembles new hierarchy requests.
Every invocation independently checks them. See the
[recorded comparison](../tests/fixtures/authoring_sessions/analysis-v035/README.md).

```sh
work=$(mktemp -d)
python3 qdb/experiments/circuits.py "$work/input"
python3 qdb/experiments/compare.py "$work/input" "$work/reports"
```

`--method=direct` tries `unitary_equiv` once. `--method=enumerate` tries
cuts in increasing order of remaining context, then block length and
prefix. It uses exact local matrix comparisons to filter candidates.
The model and enumeration share the same restricted grammar and checker.
Each reduction selects a zero-based initial left edge, a count, and up to
16 distinct equalities. Each left side extends a common one-to-four-layer
right side by one layer at each end. The model supplies both sides in
factored form, as described below.
At step i the current match at `start-i` selects its unique lemma by
left side. QDB rejects unused, duplicate, missing and mismatched lemmas.
At most four layers remain outside the region. The proof builds the
original term from the input slices, proves each distinct equality once,
lifts each use by congruence and checks final composition. This grammar
restricts discovery to nested cuts. It supplies no specific cut or invariant.

Both search paths have 65,536 work units. Enumeration charges inspected
layers and exact local comparisons. Both paths charge matched layers,
local proof sizes, original product length, applications and final
composition. Reserve 16 units per tactic call (256 simplifier steps per
unit). Reservations are conservative and do not measure Lean CPU work.
The simplifier separately allows at most 4,096 steps per call.
Replay uses `--replay=REPORT` with the same subject and proof environment.
Only the proposal is reused. QDB reconstructs the goal and proof, compares
their identities, and reruns Lean. A receipt does not authenticate authorship.
Replay requires the same worker digest. The initial four live trials and
their matching replays were produced by the worker in commit
`a570d4f943235fd0ad97546d2beda6d51f4cb885`. The low-first coordinate fix
changed that digest. The offline tests inspect those historical proposals
and verify that the current worker rejects the stale binding.

For `--replay`, success requires the worker to reproduce the recorded
evidence, including the exact proposal, outcome, reason, axiom report
and any witness. An independent inequality witness
cannot make a rejected proposal a successful replay. This case reports
`invalid_replay` and exits with code 1. A validated abstention accompanied
by an exact witness can still be replayed.

## Searching for reusable lemmas

The provider receives every layer in order, in blocks of 16 with zero-based
offsets, the target, the basis and the empty assumption list. QDB counts
layer frequencies and, for every offset `d` from −4 to 4, all pairs of
positions `i < j` with `i+j = N-1+d` in the length-`N` product. The summary
gives the total, the number of distinct ordered pairs of symbols and the
number of positions where the symbols differ. It includes pairs inside any
potential middle block. QDB does no algebra or cut selection in this pass.
It charges one work unit per frequency input and two per inspected pair.

For `reduce`, the model chooses the untouched prefix and suffix lengths
`p, s` with `p+s <= 4`, a literal `rhs` of length `k` from 1 to 4, and
up to 16 ordered `left, right` pairs. Each pair specifies a lemma
`[left] ++ rhs ++ [right] = rhs`. From the length alone QDB converts the
selection to `count = (N-p-s-k)/2` and `start = p+count-1`. The count must
be a positive integer. The shared decoder checks every match, including
the literal middle block. It never fills in missing pairs. Direct attempts
and abstentions use zero margins and empty lists. A validated report records
both the selection and the expanded proposal. Replay expands it again and
checks the proof against the original obligation without invoking a model.

The [repeated 768-layer trials](../tests/fixtures/authoring_sessions/analysis-v035/README.md#repeated-high-effort-trials)
and original survey used compiler version **0.3.4**. Their high-effort
worker is preserved in commit `d352d28d9b1318d1f4f6d08675af522bdf2f8fe4`.
Use the original worker, native checker and environment for historical
replay. The current worker refuses those bindings. Keep the original
receipts unchanged when measuring a new candidate.

## Source circuit survey

The [source survey](../tests/fixtures/authoring_sessions/analysis-v035/README.md#source-circuit-survey)
captures 22 live proposals and their replays. A separate exact reference
propagates each basis vector according to hand-written single-wire words.
It checks the reconstructed matrix, the target and the first differing
entry. The proof worker and the provider receive none of these references.

To run the survey controls offline, use the matching build and a new
report directory. Replace `--survey` with
`--case many` or another entry to select one circuit. These cases load
the fixed source project directly and need no generated IR directory.

```sh
survey=tests/fixtures/authoring_sessions/analysis-v035/survey
out=$(mktemp -d)
python3 qdb/experiments/compare.py "$survey/source" "$out" --survey
```

## Explicit paid search

Only `--thinking --codex=/opt/homebrew/bin/codex` together with `--qptl`
enables live search. The fixed provider is Codex CLI 0.179.0 with
`gpt-6-luna` and high reasoning effort. It reads the macOS Keychain item
with service `qleisli-qdb` and account `qdb-dev-mac`. The key is passed
only to the isolated CLI process via its environment. There is no login
fallback. The CLI has a temporary home and empty work directory, read-only
sandbox, no tools or subagents and a 240 second provider timeout.
The 120 second Lean timeout and proof budgets are unchanged. The user prompt
contains the ordered circuit, typed target and proposal rules. Only
validated structured data, digests and usage metadata enter reports.

Each explicit live CLI invocation launches at most one session. The
comparison harness accepts `--case` for each desired input. By default
it selects all four. Run the offline controls before any live comparison.
Output files are exclusive. Keep the reports from different runs separate.

For example, the following commands cover the two long inputs. Only the
command with `--thinking` spends money. It requests six independent sessions. No
session receives previous proposals, outcomes or feedback.

```sh
work=$(mktemp -d)
python3 qdb/experiments/circuits.py "$work/input"
python3 qdb/experiments/compare.py "$work/input" "$work/runs" --case positive --case negative
python3 qdb/experiments/compare.py "$work/input" "$work/runs" --case positive --case negative --thinking --samples 3
python3 qdb/experiments/compare.py "$work/input" "$work/runs" --replay
```

Each sample permits one launch. The harness makes **zero retries**,
including after a transport failure. It rejects plans above 30 launches.
Both offline controls must match before the first launch. The CLI compares
`--expect-obligation=SHA256` to its own freshly reconstructed obligation
before starting a worker. The run stops on unknown or inconsistent usage,
provider failure, changed binding, missing proposal or cumulative estimated
spending of USD 0.05 times the sample count (USD 0.15 for this example).
The CLI can retry transport internally. The API request count remains
unknown. A launch limit and a soft cost threshold cannot cap the final bill.
The recorded
[standard text prices](https://developers.openai.com/api/docs/models/gpt-6-luna)
per million tokens were USD 0.10 for input, 0.01 for cached input and
0.50 for output. The reports use billionths of a US dollar.

## Checking the native package without a proof toolchain

Use the extracted prefix from a separately verified package. Supply the
two unprefixed SHA-256 digests from the reviewed build record. The
[payload check](../scripts/check_installed_qdb.py) verifies both members
before and after running them. It never activates the package.

```sh
python3 -B scripts/check_installed_qdb.py --prefix "$prefix" \
  --version "$version" --cli-sha256 "$cli_sha" --kernel-sha256 "$kernel_sha"
```

With an empty home and search path, check and run the README Bell pair.
Ordinary debugging must reproduce the exact release-specific H² obligation
and reject a stale digest. In separate copies, remove or replace the native
checker. All three commands must refuse those copies. The optional proof
test supplies a Python interpreter, an absent QPTL directory and an absent
provider. It requires `environment_unavailable` before any search.
Add `--incompatible-qptl DIR` to check an existing mismatched development
tree as well. Those additional direct and Thinking checks can see the
provisioned home. Both require the reviewed worker identity, the exact
original obligation and zero search work.
Repeat ordinary debugging after the refusals. This smoke test cannot qualify
an installation or a working proof environment.

## Candidate study for v0.3.5

The [original study](../tests/fixtures/authoring_sessions/analysis-v035/README.md)
retains the controls and live trials for the earlier sources. Use its
original checkout and protocol to replay those results. The next section
describes the shared preparation and the new version-specific selection.

## Candidate study for v0.3.6

The [completed development study](../tests/fixtures/authoring_sessions/qdb-live-v036/README.md)
includes all 30 live trials and their offline replays. Across 26 distinct
inputs, direct proof and live search each proved 14, with different misses.
Enumeration proved 15. All three methods identified the same 11 exact
counterexamples. Live search proved the 768-layer positive example three
times. Enumeration also proved it and took less time in this study.
Use the [data checks](../tests/fixtures/authoring_sessions/qdb-live-v036/README.md#inspect-without-a-provider)
to inspect the existing results without a model call.

The [candidate harness](experiments/candidate.py) runs outside the default
build, CI and installation paths. The tests use synthetic responses and
the retained reports as data.
A clean candidate run uses a reviewed source commit, the matching
`QLEISLI_KERNEL` and a CLI built with the reviewed inventory.

### Prepare and review the environment

Start at the synchronized source commit with a locally built native kernel
and matching QPTL modules. The [inventory command](experiments/snapshot.py)
writes a new file outside the checkout. It does not install dependencies,
change the compiled pin, verify binary provenance or approve its own output.

```sh
work=$(mktemp -d)
python3 qdb/experiments/snapshot.py --commit "$source_commit" \
  --kernel "$QLEISLI_KERNEL" --output "$work/proposed.json"
diff -u qdb/macos-arm64.json "$work/proposed.json"
```

Review the changed fields against the actual build evidence, including
the native binary hash, QPTL revision, source and compiled module closure.
Retain the original QPTL source commit in Git history. Embed a reviewed
inventory in a subsequent commit, then rebuild the CLI. The pin identifies
this host's development build. A separately built distribution can have
different executable bytes.

### Freeze the inputs and run the offline controls

Set `candidate` to the full reviewed commit and `binary` to the path to
its CLI. Keep the generated inputs and reports outside the checkout. Use
one report directory for all three phases. The first phase requires a new
directory and makes no model calls.

```sh
python3 qdb/experiments/circuits.py "$work/input" --binary "$binary"
python3 qdb/experiments/candidate.py "$work/input" "$work/runs" \
  --commit "$candidate" --binary "$binary"
```

[The controls](experiments/controls.py) reconstruct all 26 obligations
without a worker first, then run direct proof and enumeration separately
on each. The four-layer reduction must use three distinct lemmas at four
sites. The positive 768-layer enumeration must use nine lemmas at 768
sites. The two stress words must match the generated inputs exactly and
charge 6,160 nodes each. A separate basis-vector calculation checks
every matrix entry and the negative witness at (0, 0).

The run also checks three unsupported entries, a mismatched digest, an
invalid cut, a valid equality at the wrong site and a false local equality
whose sites all match. It tries the valid H² proof against Z and on a different artifact,
reuses a checked `flip[2]` proof on the separately checked `flip[4]`
specialization, and attempts replay of a historical 0.3.4 trace. All must
be rejected. The [worker tests](test_worker.py) add mutations of the claim,
assumptions, basis order, phase, dependency, source and proof identities.
They simulate credential, quota, timeout and malformed-provider failures
and repeat an ordinary direct proof after each failure.

### Offline control audit

Each development build needs its own reviewed inventory and measurements.
For 0.3.6, review the offline audit before selecting a live comparison.
Keep the 0.3.5 captures and invocation separate.

```sh
python3 -B qdb/experiments/candidate.py "$work/input" "$work/runs" \
  --commit "$candidate" --binary "$binary" --audit-controls "$work/controls-audit.json"
```

Use a new output file outside the checkout and report directory. The
audit checks the candidate and control captures before and after fresh
proof replay. It counts each of the 26 cases once per method. It also
reconstructs both `flip` specializations and retains each trial's original
obligation digest, even when the resulting scripts have identical bytes.
Only locally generated Lean terms reach the fresh checker. No launch plan,
live trace, model executable or credentials are required. Keep the raw
captures, `controls.json` and the external audit together.

For 0.3.6 set `reviewed` to the exact lowercase `controls_sha256` from
the retained, independently reviewed audit. Both the live phase and the
replay check the selected manifest's bytes, the candidate, the CLI, all
control captures and the input bindings. Keep the selected value fixed
through the study. An edited capture, mismatched release or different
candidate requires a new review. The checksum grants no permission to
spend money. Only the operator can authorize a new live study.

#### Local macOS arm64 rehearsal for #457

The development build at `9a7202402feeb29976b62b360e4f9bc9336882a8`
and an unpublished 0.3.6 staging tree produced identical stress inputs,
outcomes, witnesses and work counts. The staging tree synchronized the
versions from `9e7b9bd6db51cd1495089b1141c311071ef2d177`, then selected
a local inventory and the offline audit. It precedes the source contract
change in #633. Repeat the checks on the final source and build.

| Method on 26 cases | Proved | Counterexamples | Inconclusive | Candidates | Work | Sum of CLI seconds on 0.3.5 / staging |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 14 | 11 | 1 | 26 | 4,068 | 671.990 / 507.070 |
| Enumerate | 15 | 11 | 0 | 166 | 22,611 | 703.209 / 494.756 |

On each build, direct proof hit `tactic_limit` on the positive 768-layer
word. Enumeration used seven candidates, nine distinct lemmas, 759 reuses
and 8,787 work units. Both words charged 6,160 replay nodes. Both methods
found −1 instead of 1 at row 0, column 0 on the phase-flipped word.
Including the two specialization proofs gives 31 checked trials with
24 distinct scripts. The combined Lean source had SHA-256
`3073760e947f49cf42d3366b583c6c6238a54106a25389ae201cf03505afb91b`
on both builds. Fresh checking took 223.359 and 178.873 seconds. Other
builds ran concurrently, so the timings cannot establish a speedup.

| Local identity (SHA-256) | 0.3.5 development | 0.3.6 staging |
| --- | --- | --- |
| CLI | `634413fc6a2fb9174ce83b82b35fd1836fed4c286f919ded12998fd549c60b98` | `bbf9465f600b0d83b50b0e432c43e4eda3cba0947d643138b5ff67efd33e27b6` |
| Native kernel | `98a646d76c4f48612ccec4fadbf1f6d95b5aa95e17deaa94386c8499751d36ad` | `b057804f49bbce1dc7881c4681c27640e5adc30b4076adb90ff49952d7d06c6b` |
| Control manifest | `65d1e4c24a6dab1700d1dd908d2d1724a95c014c8479f18aad792f5e6616cdc8` | `983a8c20e1af3688d903d4802e99a0c39f4a5ed01327f59750af5bb1680f0cb9` |

The 88 captures per build include ordinary bindings and negative controls.
The [payload checks](#checking-the-native-package-without-a-proof-toolchain)
also passed on the separately built, extracted 0.3.5 distribution and
the local 0.3.6 package layouts. The development hashes above cannot
identify another distribution. No provider was launched. The historical
[live trials](../tests/fixtures/authoring_sessions/analysis-v035/README.md)
remain separate. This rehearsal supplies no live success rate or model cost.

### Explicit live phase

Only the following phase requests paid sessions. Run it once for the
authorized study. It includes the short, stress and survey trials in one
launch plan. The separate comparison examples above are outside this plan.

```sh
python3 -B qdb/experiments/candidate.py "$work/input" "$work/runs" \
  --commit "$candidate" --binary "$binary" --reviewed-controls-sha256 "$reviewed" --thinking
```

The commands here and below target 0.3.6. Omit `--reviewed-controls-sha256`
and its value only when using the 0.3.5 protocol.

| Inputs | Sessions | Estimated group threshold |
| --- | ---: | ---: |
| H² and four layers | 1 each | USD 0.05 |
| Positive and negative 768-layer products | 3 each | USD 0.15 |
| Source survey | 22 × 1 | USD 0.05 |

The combined ceiling is **30 launches** and the cumulative soft threshold
is USD 0.15. The exclusive launch plan prevents restarting in the same
directory. The CLI sees the original inputs and expected obligation digest.
The provider sees only the indexed word, basis, empty assumptions, target,
syntactic summaries and fixed proposal rules. It receives no prior answers,
control results, source paths or reference calculations.

### Offline replay and retained evidence

```sh
python3 -B qdb/experiments/candidate.py "$work/input" "$work/runs" \
  --commit "$candidate" --binary "$binary" --reviewed-controls-sha256 "$reviewed" --replay
```

[Report checks](experiments/records.py) recompute the proposal, prompt,
schema, cost estimate, tactic reservations, work and proof-source digest.
Every validated live proposal goes back through the candidate CLI and
the same pinned worker. The [fresh audit](experiments/fresh.py) groups
byte-identical checked scripts, retaining each trial and original obligation
digest. It recompiles the scripts in separate namespaces, compares each
axiom report and runs the pinned `leanchecker --fresh` on that module.
Compilation has the same 120 second limit as the worker. The separate
offline checker has 900 seconds to replay all imported dependencies.
For another offline check, add `--replay-output "$work/independent"`
to write fresh captures and a new summary in a separate, new directory.
This option is only available with `--replay`.

Retain the raw reports and four records together. `controls.json` binds the
candidate commit and tree, CLI, inputs, checker, worker, controls and CLI
timings. `launch-plan.json` records the requested order and retry limit.
`live.json` gives confirmed usage, entries with unknown usage and unattempted
trials. `summary.json` records the replay outcomes, unverified cases and
fresh proof audit. A stopped study stays incomplete. Never repeat a
possibly billed invocation to fill a gap. Estimated cost and CLI launches
do not establish the number of API requests or authenticate a receipt.
These measurements alone cannot establish a speedup or proof completeness.
