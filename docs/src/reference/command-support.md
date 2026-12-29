# Command support by example

A program that runs in its project may hit a size limit in an
example or require a different exact coefficient domain. The tables below
use the same source file on every command. Follow a fixture link to see the
complete input, including its readout.

## Reading the tables

- **S** means the command succeeded and its result passed the checks below.
- **C** means the same, at a boundary described below. `word6` uses the
  full ordinary result width, `narrow7` returns only the corrected bit
  and `phase4` needs wider coefficients.
- **U** means the operation is in scope and the implementation refuses it.
- **B** would indicate an exhausted budget in scope.
- **N** means the requested operation, domain or declared capacity excludes
  the case. CI runs that command and checks its refusal.
- **R** marks the required ownership error in the invalid `double-move` control.

Project check and run use `qleisli check .` and `qleisli run .`. Entry only
adds `--entry-only` to project checking. Named check and run instead supply
`--entry=main::main --module=main=main.qli --ir-profile=auto`. Each of these
commands selects the indicated `--paradigm`. The explicit hierarchy probe
changes only the named IR profile.

The first table uses `R_3` on project, named and QCP commands. QLT and the
finite documentation runner use their own fixed profiles with the same
eighth-turn restriction. The other tables use `R_infty`. QCP measures the
pure operation called by `main`, normally `main::apply` and for `wrapped`
the entry `main::wrapped`. For the measured control, coherent branch,
`clean` and affine examples the probe submits `main::main` itself.
Every input is closed, with no static arguments.

<!-- route-matrix:start -->

CI counts **3 mismatches** across the following command profiles.

### Eighth-turn profiles

| Fixture | Project check | Entry only | Project run | Named check | Named run | QLT | QCP | Lifetimes | Doc test |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [basis](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/basis.qli) | S | S | S | S | S | S | S | S | S |
| [computed](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/computed.qli) | S | S | S | S | S | S | S | S | S |
| [wrapped](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/wrapped.qli) | S | S | S | S | S | S | S | S | S |
| [if](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/if.qli) | S | S | S | S | S | S | N | N | S |
| [qif-named](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qif-named.qli) | S | S | S | S | S | S | N | N | S |
| [qif-block](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qif-block.qli) | S | S | S | S | S | S | N | N | S |
| [qmatch](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qmatch.qli) | S | S | S | S | S | S | N | N | S |
| [clean](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/clean.qli) | S | S | S | S | S | S | N | N | S |
| [word6](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word6.qli) | S | S | S | C | C | C | N | N | C |
| [narrow7](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/narrow7.qli) | S | S | S | C | C | C | N | N | C |
| [word8](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word8.qli) | S | S | S | N | N | N | N | N | N |
| [word9](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word9.qli) | S | S | S | N | N | N | N | N | N |
| [ctrl](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/ctrl.qli) | S | S | S | S | S | S | S | S | S |
| [plain](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/plain.qli) | S | S | S | S | S | S | S | S | S |
| [unused](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/unused.qli) | S | S | S | S | S | S | S | S | S |
| [phase3](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase3.qli) | S | S | S | S | S | S | S | S | S |
| [phase4](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase4.qli) | N | N | N | N | N | N | N | N | N |
| [affine](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/affine-ownership-v035/attempt-01/main.qli) | S | S | S | S | S | S | N | N | S |
| [double-move](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/affine-ownership-v035/counterexample/main.qli) | R | R | R | R | R | R | R | R | R |

### Wider dyadic profiles

| Fixture | Project check | Entry only | Project run | Named check | Named run | QCP |
| --- | --- | --- | --- | --- | --- | --- |
| [basis](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/basis.qli) | S | S | S | S | S | S |
| [computed](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/computed.qli) | S | S | S | S | S | S |
| [wrapped](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/wrapped.qli) | S | S | S | S | S | S |
| [if](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/if.qli) | S | S | S | S | S | N |
| [qif-named](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qif-named.qli) | S | S | S | S | S | N |
| [qif-block](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qif-block.qli) | S | S | S | S | S | N |
| [qmatch](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/qmatch.qli) | S | S | S | S | S | N |
| [clean](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/clean.qli) | S | S | S | S | S | N |
| [word6](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word6.qli) | S | S | S | C | C | N |
| [narrow7](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/narrow7.qli) | S | S | S | C | C | N |
| [word8](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word8.qli) | S | S | S | N | N | N |
| [word9](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/word9.qli) | S | S | S | N | N | N |
| [ctrl](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/ctrl.qli) | S | S | S | S | S | S |
| [plain](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/plain.qli) | S | S | S | S | S | S |
| [unused](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/unused.qli) | S | S | S | S | S | S |
| [phase3](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase3.qli) | S | S | S | S | S | S |
| [phase4](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase4.qli) | U | U | U | C | C | C |
| [affine](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/affine-ownership-v035/attempt-01/main.qli) | S | S | S | S | S | N |
| [double-move](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/affine-ownership-v035/counterexample/main.qli) | R | R | R | R | R | R |

### Explicit wider phase commands

| Fixture | Named hierarchy run |
| --- | --- |
| [phase3](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase3.qli) | S |
| [phase4](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase4.qli) | C |

<!-- route-matrix:end -->

## Mixed operation required for v0.4

The [combined input](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/basis-phase4.qli)
uses a two-bit `basis` table and a sixteenth turn in one reachable
operation. The [v0.3.5 phase restrictions](primitive-boundary.md#phase)
leave no execution route for this combination. The comparison records
this row as a [v0.4 target](../design/qleisli-v0.4.md#one-program-across-commands)
separately from the measured differences above.

| Input | Wider dyadic profiles | Eighth-turn profiles |
| --- | --- | --- |
| `basis-phase4` | Require project check, entry-only check, project run, named check, named run and the logical profile. Both runs must give `10` with probability one. | Require a coefficient-domain refusal. Include QLT, both profiler modes and documentation tests in their fixed domains. |

The mismatch count compares an applicable refusal with a success in
the same domain. A separate check requires a success in each applicable
domain for every positive example in the measured tables. The mixed
target checks each required result directly, even without a successful
peer. Its commands omit `--ir-profile`.

## Choosing a route

**Finer phases.** Both phase examples start with a Hadamard and accumulate
a half turn before the final Hadamard. A correct run observes `1`. The
eighth-turn example needs four applications and the sixteenth needs eight.
The latter cannot run exactly in `R_3`. No tested QLT, lifetime or
documentation profile supports that finer phase. Project checking and
execution require eighth-turn Raw phases even under `R_infty`.
Those refusals count as gaps because the named route accepts the same
source in the wider domain.

For that example, copy [the manifest](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/Qlirgo.toml)
and [the sixteenth-turn input](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/phase4.qli)
into an empty directory, naming the source `main.qli`. With the matching
tools and checker, run these tested commands there. The first executes the
whole example. The second counts the phase operation once.

```sh
qleisli run --entry=main::main --module=main=main.qli --ir-profile=hierarchy --paradigm=R_infty --format=json
qleisli profile . --entry=main::apply --paradigm=R_infty --format=json
```

**Coherent control and scratch.** Both `qif` spellings and `qmatch` give
`01` and `10` with equal probabilities. The zero arm flips the target.
The `clean` example restores its scratch qubit and returns `1`.
The QCP columns check rejection of the closed measuring entries.

**Measured control.** The `if` example measures the flag and the selected
qubit. Only `00` and `11` occur, each with probability one half. In the
word examples the first measured output bit varies and the rest stay zero.

The selected ordinary carrier holds at most six result bits. A typed word
can have at most eight bits. `word8` hits the carrier limit and `word9` hits
the word limit. The `narrow7` fixture uses seven qubits internally but
returns just the corrected bit. It fits the carrier. In both wider
full-readout cases the message points to the selecting `if`
and retains the location where checking reached the limit. The same files
run with `qleisli run . --paradigm=R_infty --format=json`. For these full
readouts there is no tested named, QLT or documentation route above six.
A smaller result can exhaust other work budgets.

**Profiling measurement.** None of the selected QCP metrics describes
the measurement-dependent arms, or the observing ownership example.
There is no supported schedule for those entries in these profiles. The
ownership counterexample must fail the common source check before the
profiler considers a metric.

## What a passing cell checks

- `basis` preserves two reference bits and reports the image of every
  two-bit input under `(a,b) ↦ (a,a xor b)`. The four joint results
  `0000`, `1011`, `0101` and `1110` have equal probability.
- `computed` and `wrapped` put a phase on a computed copy between
  Hadamards. Omitting the phase changes the result from `1` to `0`.
- `ctrl` measures the original reference, the retained control and the
  target. The equal outcomes `000` and `111` test both control settings.
  Adding the unused register helper to `plain` must keep its verdict,
  probabilities and profile counts, including work, unchanged.
- `affine` uses two distinct classical owners and returns `0`.
  `double-move` reads a field of the owner just transferred to a function.

For [QLT and QCP](packages-and-artifacts.md#development-commands), each QLT
assertion uses `probabilities(main)` in `closed-probabilities-f64-v2`.
The test compares the complete basis vector in ordinal order. CI also
checks that vector, project and named results and the observed
`qlirgo doc --test` distribution against the same written-order reference
to absolute tolerance `10^-12`. The finite documentation runner's own
tolerance is `10^-9`. These are numerical regression tests. They do not
establish source preservation or relax any exact checking obligation.

The default QCP profile checks the gates, calls, controls and width of
`hierarchy-logical-v1` or the checked finite schedule in `finite-logical-v1`.
The `--lifetimes` column uses `raw-workspace-v1`, restricted to `R_3`.
On `basis` the finite metrics count one two-bit action and no scratch.
Each computed oracle has three dependent actions and one scratch wire
live from layer 1 through 3. The controlled operation has one hierarchy
control over three primitives and three dependent actions on two live
wires in the lifetime schedule. These are structural measurements.

## Limits and comparison rules

The typed selected producer has a 100,000-unit allowance. Project
production uses 1,000,000 units. The exact work allowance is 20,000,000.
QLT allows eight live qubits, eight output bits, one million steps per
simulation and ten million reserved steps per suite. Documentation examples
allow 16 qubits, 256 result bits and one million steps. QCP allows 8,192
analysis work units, with at most 16 live wires in a lifetime schedule.
See [checking the budget](work.md#checking-the-budget) for the counters.

The [machine-readable matrix](https://github.com/MGYamada/Qleisli/blob/main/.github/ci/route-matrix.json)
fixes applicability, domains, limits, wrapper identities and expected
measurements before the commands run. An applicable refusal counts once
when another comparable route accepts the same valid input in the same
domain. [CI](https://github.com/MGYamada/Qleisli/blob/main/.github/ci/README.md#command-support)
reports the cells and diagnostics, protects prior successes and requires
the exact set and ceiling to fall with each fix. Missing checks, incorrect
results and refusals on the four required constructs fail independently.
