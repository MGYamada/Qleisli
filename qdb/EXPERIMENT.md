# Experimental finite debugger

This development command reports observations about the selected implementation.
It cannot issue accepted handles, replace a request, or establish source,
compiler or target correspondence. The installed compiler and ordinary checking
need no model or mathematical development environment.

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
The same source, test root and optional `--qrate` selection are required.
The debugger reruns the original tests through ordinary acceptance and
compares the full case. Its assurance remains a floating-point observation.

For exact diagnosis the native hierarchy checker binds the requested source
instance or the explicit `--artifact=FILE --request=FILE --edition=2026`
pair. QDB traverses implementation definitions in port order, tracking
ownership rearrangements and rejecting an unmatched final permutation.
The proof profile accepts one or two separate Bit ports, no assumptions,
and R₃ identity, H, X and Z layers. A one-wire H-Z-H sequence can represent X.
Products are written in matrix order, with the rightmost layer acting first.
The independent claim is identity, or Z on one bit. A two-bit product of
length m costs 4m nodes including the target. The replay ceiling is 8,192.
Unsupported shapes, including other basis trees, receive no proof.

## Optional local proof environment

The first recorded configuration is a macOS arm64 development build.
Use Python 3.11 or later and the already provisioned elan toolchain
`leanprover/lean4:v4.35.0` with the locked Lake dependencies in `qptl`.
The [build snapshot](macos-arm64.json) binds the native executable,
Lean binaries, QPTL source files, dependency commits, and local compiled
module inventory. The QPTL commit identifies the last change to that tree.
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
right side by one layer at each end. The model supplies both sides.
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
Replay requires the same worker digest. The retained live trials and
their matching replays were produced by the worker in commit
`a570d4f943235fd0ad97546d2beda6d51f4cb885`. The low-first coordinate fix
changed that digest. The offline tests inspect those historical proposals
and verify that the current worker rejects the stale binding.

## Explicit paid search

Only `--thinking --codex=/opt/homebrew/bin/codex` together with `--qptl`
enables live search. The fixed provider is Codex CLI 0.179.0 with
`gpt-6-luna` and high reasoning effort. It reads the macOS Keychain item
with service `qleisli-qdb` and account `qdb-dev-mac`. The key is passed
only to the isolated CLI process via its environment. There is no login
fallback. The CLI has a temporary home and empty work directory, read-only
sandbox, no tools or subagents and a 60 second timeout. The user prompt
contains the ordered circuit, typed target and proposal rules. Only
validated structured data, digests and usage metadata enter reports.

For the comparison harness, append `--thinking` to the comparison command
after running the offline controls. Use `--replay` separately to check
saved live proposals offline. Output files are exclusive. Each direct CLI
invocation launches at most one session. The harness shares two additional
launches among four inputs, with at most three per input, for transient
transport failures with known usage only. It stops on unknown usage,
provider unavailability or a cumulative estimate of USD 0.05.
CLI transport retries are internal. This is a launch budget and a soft
spending threshold, with no hard billing cap. The recorded
[standard text prices](https://developers.openai.com/api/docs/models/gpt-6-luna)
per million tokens were USD 0.10 for input, 0.01 for cached input and
0.50 for output. The reports use billionths of a US dollar.
