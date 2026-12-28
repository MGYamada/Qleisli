# Experimental qRAII for local Bit owners

The [phase oracle](phase/main.qli) and [Grover search](grover/main.qli)
leave a fresh local owner live at the oracle return. The user specifies
the intended action with an ordinary, pure `apply_contract(F, V, q)`.
Neither input contains a cleanup annotation or the missing inverse.

| Input | Original work on a fresh a | Required V | Added at the exit | Readout |
|---|---|---|---|---|
| Phase | CNOT(q, a), Z(a) | Z | CNOT(q, a) | 1 |
| Grover | Toffoli(x, y, a), Z(a) | CZ | Toffoli(x, y, a) | 11 |

The data are in superposition when the oracle runs. The conditional
minus sign survives the inverse. Undoing the phase as well would erase
the mark. Grover uses the existing uniform reflection in the caller.
Its own internal auxiliary is separate from the mark's local variable.

The [generalization study](generalization/README.md) tests twelve
Bell-pair callers. It separates CLI replay from isolated proposals and
explicit joint-wire controls, including a counterexample to reversing
the last update.

## Try the development build

Use a paired development binary and native checker. From the checkout root,
after the normal Rust and Lean builds, run the following in a shell.

```sh
export QLEISLI_KERNEL="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
cli=target/debug/qleisli
demo=experimental/raii
out=$(mktemp -d)
for example in phase grover
do
  "$cli" think uncompute "$demo/$example" --method=baseline --out="$out/$example.json"
  "$cli" run "$demo/$example" --qraii="$out/$example.json"
done
```

To compare both recorded results against fresh Baseline searches and
replay each file in separate processes, run
`python3 experimental/raii/check_records.py target/debug/qleisli`.
This check is offline.

The output path must be new. The search writes the proposal there and a
separate JSON observation to stdout. For a replay without search, use
`"$cli" run "$demo/grover" --qraii="$demo/records/grover.qraii.json"`.
The regular `check` and `run` commands still diagnose the original open
obligation. Neither command discovers proposals implicitly.

## What the verifier checks

1. Capture one bounded source project and resolve its bundled imports.
   Require exactly three local functions in `main.qli`, one direct
   `let` in the observing caller that applies the contract, and independent
   unary, same-space `unitary fn` declarations F and V. F and V may each
   occur only in their declaration and that contract. The pilot reserves
   `qrJoint`, `qrPair`, `qrScratch` and `qrLogical` for generated bindings.
2. Follow the ordered data owners and one local from `init0()` through
   the update and Z to the return. A separate `let tmp = init0();` is
   accepted immediately before the update. For a pair of bits, split first
   and join the returned controls in original order. Reject other shapes,
   operations, duplicated or lost owners, and ambiguous contracts. Require
   the ordinary ownership checker to report implicit disposal at this
   precise binding before generating a candidate.
3. Make two in-memory projections from the captured bytes. One exposes
   the original work W as a unitary over data and an explicit scratch.
   The other keeps the caller and reserves its unique contract site with
   the profile's logical action. The ordinary contract checker compares
   that action with the independent V before search. Both projections
   go through source compilation. Neither projection runs.
4. Check the full lifted W and each extracted interval by native finite
   equations, including columns where scratch is one. On these two
   involutions and Z the allowed inverse is the same operation. Baseline
   walks the word backwards to the most recent reversible update of
   the local's basis value. Both producers may propose one inverse by
   occurrence index, gate and ordered axes. The verifier checks the
   selected interval again and appends it exactly once.
5. Build the completed function using the checked gate intervals as
   `CertifiedCompute.use_steps`. Its all-zero predicate contributes no
   gates. Validate the actual F against V with the ordinary function
   evidence checker. Replace the reserved call in the closed root with
   that same physical body on a fresh wire and require a new native
   acceptance of the complete root. Simulation uses that decision.
   The contract's extracted logical circuit alone would omit the local.

For zero embedding J and appended inverse C, the workspace obligation is
`C W J = J V` on **every** input, including inputs entangled with an
untouched reference. It fixes the phase, separation and zero restoration.
The reference simulator's floating point distribution is a separate
observation. The phase example can print a residual near 6.2e-33 for 0.

The untrusted `qleisli.qraii.v1` JSON records half-open UTF-8 source byte
ranges, source and dependency hashes, owners, the fixed word and target,
candidate, gate interval boundaries and native artifact digests. Axis 0
is the first data bit. The local is the high axis. Every replay reconstructs
the problem, rechecks the candidate and compares the evidence. Changes to
the inputs, version, gate, wiring, exit or proof data can invalidate the
file. Failure leaves the obligation open with no automatic retry.

## Explicit online comparison

Only the following form requests one online launch. It uses the existing
QDB macOS provider configuration, pinned CLI digest, Keychain service and
model. It requires Python 3.11+ and may incur API charges.

```sh
"$cli" think uncompute "$demo/grover" --method=codex \
  --codex=/opt/homebrew/bin/codex --model=gpt-6-luna --out="$out/live.json"
"$cli" run "$demo/grover" --qraii="$out/live.json"
```

The isolated worker receives data width, scratch axis, initial value,
ordered gate word and target. It has no project paths, names, user
comments, baseline answer or prior transcript. The CLI runs in an empty
directory with tools disabled. An unavailable provider, abstention,
missing usage, malformed reply, time or work limit ends that search.
No live call is part of building, testing or replay.

The pilot caps local source at 64 KiB, a proposal file at 16 KiB and
search at one candidate. The original ownership check and both projected
source checks each keep the standard compiler budgets. The subsequent
gate equations, function evidence and final admission share the standard
20,000,000 exact-work allowance.
The live transport allows 120 seconds for credential lookup, 240 seconds
for the provider, a 1 MiB event log, one message of at most 8,192 characters
and a 512-character candidate. The 10,000,000 nanodollar estimate limit
is applied to reported usage after the request. It cannot cap billing
in advance.

### Local observations

The [four search observations](records/comparison.jsonl) are in phase
Baseline, phase Codex, Grover Baseline, Grover Codex order. Each pair
produced byte-identical [phase](records/phase.qraii.json) or
[Grover](records/grover.qraii.json) proposals. One copy per pair is kept.
The initial sandboxed credential refusal started zero launches. The two
subsequent online runs used the isolated provider with its usual access.

| Case | Baseline total | Codex total | Provider input / output tokens | Estimated USD |
|---|---:|---:|---:|---:|
| Phase | 483 ms | 6,023 ms | 7,577 / 176 | 0.0008457 |
| Grover | 444 ms | 5,514 ms | 7,577 / 231 | 0.0008732 |

These are QDB estimates and single local measurements. They establish
neither relative performance nor generality. The recorded candidates are
also checked offline against the full lifted word. The simulator tests
observe the actual expanded update, phase, inverse and release. Negative
controls include omitted cleanup, cancelled phase, a reused wire, duplicate
discharge, missing checker and stale or altered files.

## Scope and constitutional impact

This development experiment extends the edit-only scope of
[#746](https://github.com/MGYamada/Qleisli/issues/746) for two finite
cases of [#969](https://github.com/MGYamada/Qleisli/issues/969).
The symbolic family in [#747](https://github.com/MGYamada/Qleisli/issues/747)
remains open. No language primitive, edition or release changes here.

- QS-2026-01 and EXACT-2026-01 require ordered exact maps, phase and one
  clean return. Only fresh native decisions can authorize execution.
- PR-2026-01 targets the reference simulator here. Hardware realization
  and source-to-device correspondence remain open.
- RS-2026-01 requires bounded work and accounting for the restored
  physical circuit. General resource bounds remain open.

The original QLV1 ownership and classical scope guarantees remain in
force. Rust recognizes this restricted source form and constructs the
projections. The Lean checks cover the submitted finite programs and
equations. A general theorem relating the original incomplete source to
those projections, general qRAII and simulator correspondence remain open.

## Local verification

On the development worktree based on `062996d16`, the native Lean 4.35
build and audit completed. The Rust library run had 785 passes, two
driver-only skips and one sandbox refusal for the existing process-tree
test. That test passed alone with access to `ps`. After adding the
full-word equation and original ownership diagnostic guard, the three
focused unit tests and 184 integration tests passed. The commands
below exercise the new behavior without a provider.

```sh
cargo test --locked --lib analysis::uncompute
cargo test --locked --test qraii
python3 experimental/raii/check_records.py target/debug/qleisli
```

Formatting, targeted Clippy with the development and MSRV compilers,
documentation links, the fixture budget, the verification inventory and
production coverage were checked locally. The full hosted CI, release
packaging, hardware tests and general soundness proofs were outside this
experiment.
