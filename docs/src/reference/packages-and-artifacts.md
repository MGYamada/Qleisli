# Qrates, source identity and external artifacts

A **qrate** is the smallest unit of Qleisli programs that has a version of
its own and that can be distributed by itself. A qrate or a source tree
declares itself in a **manifest**, a file named `Qlirgo.toml`.
A directory with only `Qargo.toml` may use that legacy name. If a directory
contains both names, the files must be byte-for-byte identical. The checker
selects `Qlirgo.toml` in that case. Both names require the same explicit
schema and edition. A conflicting or invalid pair fails in its directory.


This chapter specifies how much authority packages and artifacts have in
edition 2026, under the [authority hierarchy](authority.md). It states what a
qrate, a source file or an external artifact may establish, and what it
cannot authorize by itself. It also gives the format of the manifest and
says how the `qleisli` CLI selects source. [Status and limits](#status-and-limits)
states the limits of that CLI adapter.

## Source and the five artifact roles

Source files are not the only files around a program. Proofs, test reports,
target profiles and manifests accompany it. This section sorts all of them
into five **roles**, so that you can tell what a given file is able to
decide.

The language, its kernel and accepted ordinary `.qli` define the executable
meaning of Qleisli. An artifact has one or more of the five roles. A role
states what the artifact may establish or select. The
[primitive boundary](primitive-boundary.md) answers which meanings require
language rules. This chapter answers which artifacts may claim each role.

The table names three analysis tools. QLT is the Qleisli Testsuite, QDB is the
Qleisli Debugger, and QCP is the Qleisli Circuit Profiler.

| Role | What it may establish or select | What it cannot authorize by itself |
| --- | --- | --- |
| Semantic | The normative language, its kernel and accepted `.qli` define the requested computation, types, owners, effects and specified contracts. | A source name or an annotation cannot manufacture the required evidence or waive a failed check. |
| Evidence | Checked Lean proofs, certificates and verifier decisions establish the claims that they state. Each claim is about an exact subject and holds under recorded premises. | They cannot redefine what the source denotes or silently strengthen a contract. They cannot stand in for a missing correspondence between source and target. |
| Observation | QLT, QDB, QCP, diagnostics, simulations and analyses report bounded denotation, behavior or cost under explicit profiles. | A test pass, a resource estimate or a diagnosis cannot issue production acceptance or trusted Meaning evidence. |
| Realization | Target profiles, decompositions, routing and associated evidence describe or justify an implementation on a selected target. | A native gate set, a recognizer or a successful synthesis cannot change the logical meaning of the source. It cannot supply a resource bound that is absent. |
| Organization | Qrate manifests, dependency and build records, package provenance and documentation organize and identify inputs and artifacts. | Packaging, a hash, version equality or prose cannot install a semantic rule or certify a program. |

Rules:

- Every definition receives the same applicable source checks and the same
  independent native checks. This holds whether the definition is bundled,
  written by a user or generated. The origin of a definition supplies no
  primitive, ownership, effect, inverse, control or Meaning privilege.
- A file may contain several roles. The claim that a file makes decides its
  classification. Its extension does not, and neither does the origin of its
  distribution.
- Documentation tooling must distinguish prose, machine-readable
  declarations, requested contracts, test observations and checked evidence.
- Removing an external proof may remove evidence that acceptance requires. It
  cannot change what the declared program denotes.

For example, a doc comment that says “exact Fourier transform” is not a
Fourier equation and not a proof.

### Observation tools

Core defines the types, ownership, effects, coefficient domains and exact
meaning of `.qli`. Its independent checker uses those rules across all
analysis profiles and target realizations. The suite designs assign the
following responsibilities.

| Name | Responsibility |
| --- | --- |
| QLT, the Qleisli Testsuite | Reproducible NISQ-style simulation and bounded behavioral tests, including exact finite reference calculations. The testing APIs are available through `.qlt`. `.qli` source has access to its ordinary language and library interfaces. |
| QDB, the Qleisli Debugger | FTQC-oriented mathematical diagnosis and proof navigation. Its Lean 4 and mathlib proof model connects obligations, witnesses and counterexamples to the source and IR. |
| QCP, the Qleisli Circuit Profiler | Inspection of a compiled logical circuit or target artifact. It reports resources and the evidence for any claimed bound under a selected profile. |
| QPTL, the Qleisli Proof & Tactic Library | A standalone Lean 4 library of Qleisli-owned quantum mathematics and proof automation used by QDB. Its direct library dependency is mathlib. |

```text
Core (.qli) -> exact meaning and independently checked evidence
               |                 |                         |
               v                 v                         v
           QLT tests      QDB proof obligations       QCP artifacts
                                 |
                                 v
                           QPTL theorems and tactics
```

Each workflow records the analysis implementation and profile, the exact
artifact and evidence identities, and the inputs or assumptions needed to
reproduce the result.

1. **Test a checked program.** A `.qlt` test chooses a simulation or finite
   evaluation profile and an independent reference. It records the program
   identity, inputs, reference and sampling seed where applicable. A failure
   can supply QDB with a reproducible witness to investigate. A passing test
   establishes the observation stated by that test.
2. **Diagnose an obligation.** QDB translates a checked `.qli` definition or
   IR artifact and its exact `qontract` into Lean obligations. It records the
   source and artifact identities and the proof model. QPTL supplies reusable
   mathematical definitions, theorems and tactics. The first prover targets
   are `unitary_equiv` for exact operator equality, including phase, and
   proof-producing induction over the static parameter `const N: Nat`.
   The Lean kernel checks the resulting proof. Core checks any evidence
   submitted for acceptance at its independent boundary.
3. **Inspect a compiled circuit.** QCP selects a circuit or target profile
   and names the artifact, cost model and assumptions. A QLT assertion can
   consume an identified metric, and QDB can follow its source-to-circuit
   provenance. An independently checked realization or resource certificate
   carries the premises for its claim. A profile estimate carries its own
   assurance level.

The workflows allow logical analysis without physical hardware. Reports
distinguish `passed`, `failed`,
`unsupported`, `inconclusive`, `missing evidence` and
`resource budget exceeded`. The independent checker decides source acceptance.
A guarantee about realization or resources requires independently validated
evidence for the reported artifact and profile.

#### v0.3.2 analysis prototypes

The [suite release plan](https://github.com/MGYamada/Qleisli/blob/main/qdb/PLAN.md) starts with the selected-source
finite Raw route. QLT and QCP use an immutable subject made by the ordinary
source compiler, fresh native acceptance of the produced bytes, and replay of
the retained source steps. The prototype selects an exported function with
closed Nat arguments. A diagnostic from any of those stages prevents analysis.

The draft in-process report (version 1) has a tool ID, analysis profile, subject,
assurance, reference digest where applicable, work budget, charged work, and
tool-specific result. The subject records separate SHA-256 digests for exact
local source, embedded std, the selected instance, actual Raw artifact, and the
native request when present. It also records the edition, canonical entry,
compiler release and accepted coefficient paradigm. The encodings are:

- Source identity hashes the edition followed by each canonical local module
  name, its exact bytes and its captured manifest bytes or explicit-edition
  marker. Modules are sorted by canonical name. File paths are diagnostic
  coordinates for the explicit module mapping.
- Embedded std identity hashes its actual manifest and each module name and
  source, sorted by name. Instance identity hashes both source identities,
  the canonical entry and sorted Nat bindings encoded as unsigned 32-bit
  big-endian integers.
- These three hashes begin with distinct versioned domains. Each field,
  including the domain, has an unsigned 64-bit big-endian length prefix. The
  artifact and native request hashes each cover the complete accepted bytes.
  The independent QLT permutation table has its own domain and digest. Its
  ordered basis is checked against the artifact's retained interface.

An analysis request must identify the current subject. Changed source,
arguments, dependencies, artifact or native request make the prior identity
stale even when the entry spelling is identical. Changing only a comment can
change the source identity while retaining the same artifact. The transport
supplies the compiler release and checker compatibility decision. Portable
replay and wire encoding require a versioned protocol that binds both actual
executable images.

#### Development commands

The [command support matrix](command-support.md) compares project and named
entries, QLT probabilities, both QCP metrics and tested documentation on
the same sources. It includes size limits and coefficient choices.

The development build accepts `qleisli test ROOT [--doc] [--qrate]`, `qleisli debug ROOT --entry=MODULE::FUNCTION --claim=I|Z [--exact]` and
`qleisli profile ROOT --entry=MODULE::FUNCTION [--nat=NAME=N]... [--paradigm=R_3|R_infty] [--lifetimes | --target=clifford-t | --target=clifford-t-line]`.
[Standalone builds](https://github.com/MGYamada/Qleisli/blob/main/qdb/PLAN.md#development-cargo-environments)
provide `qlt ROOT`, `qdb ROOT --entry=MODULE::FUNCTION --claim=I|Z` and `qcp ROOT --entry=MODULE::FUNCTION` with the same
options. Choose a source directory with the ordinary edition manifest.
For source builds, set `QLEISLI_KERNEL` to the matching native checker or use
`--lean-kernel=PATH`. Packaged builds use their bundled checker and reject
`--lean-kernel` even when the path points to that checker.
Help and version queries run offline. Append `--format=json` for a draft
observation report. Exit 0 means a successful profile or all assertions passed,
1 means an unsuccessful analysis, and 2 means invalid command arguments.

##### QLT discovery and first assertion

A UTF-8 `.qlt` file imports public `.qli` functions and reference constructors.
For a function applying X a statically chosen number of times, this test
checks the exact matrix of three applications.

```text
use qli::main::flip;
use qlt::math::permutation;

#[test]
fn odd_power() {
    let expected = permutation([1, 0]);
    assert_eq!(denote(flip[3]), expected);
}
```

Supply decimal Nat arguments in declaration order. Each test contains
immutable local reference bindings and at least one assertion. References
can be inline or bound earlier in the same test. Line comments start with
`//`. Source resolution, argument checking and native verification use the
retained project. The test language cannot run arbitrary host expressions.

By default, QLT collects regular files in `tests/**/*.qlt` in ascending UTF-8
relative-path order. It skips symlinks and `target` directories in the suite.
Tests and assertions run in declaration order. The limits are 256 files,
64 KiB per file, 1 MiB total test bytes and 256 assertions. A malformed or
empty suite fails before execution. The ordinary project and selected-source
limits apply separately. The case digest binds the relative path, test-file
digest, test name, profile and assertion ordinal. On successful compilation
it also includes the instance, artifact and optional native request digest.
Moving an unchanged project retains the case identities.

For a qrate created with `qlirgo new`, run `qleisli test . --qrate`
or `qlt . --qrate` from the directory containing `Qlirgo.toml`. If
`[source].root` is `src` and `[tests].root` is `tests`, a test in
`tests/zero.qlt` imports `pub observe fn zero` from `src/lib.qli` with
`use qli::lib::zero;`. Only files below the declared test root supply
assertions, and only the source root supplies local modules. Paths in
reports and case identities are relative to the qrate directory, including
the declared test root. The same discovery order and suite limits apply.

##### Parameters, documentation and cost

A declaration can bind one `usize` parameter to an ascending `u32` range.
Use `a..b` to exclude the upper endpoint or `a..=b` to include it. An empty
range fails. Each value gets fresh bindings and runs the assertions in order.
Use the parameter in Nat arguments, reference data, thresholds or `1 << n`.
Integer conversion and shifts are checked.

```text
use qli::main::repeat_x;
use qli::main::distant;

#[test(n in 0..=3)]
fn repetitions(n: usize) {
    assert_eq!(cost(repeat_x[n]).iterations, n);
}

#[test]
fn route_budget() {
    assert_eq!(cost(distant).controls, 1);
    assert!(cost(distant, clifford_t_line).two_qubit_gates <= 4);
}
```

The [example project](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/analysis-v036/first-source)
contains the functions above. A case ID includes the parameter name and value
even if the selected program stays the same. The 256 assertion limit applies
after expansion across all files. Expanded function bodies together may use
at most 1 MiB. QLT checks these limits before evaluating any case. Exact
comparisons share 10,000,000 work units across the suite. Work already
spent on failed attempts counts towards the limit.

Run `qleisli test ROOT --doc` to select fenced `qlt` blocks in local `///`
and `//!` line documentation. A fence starts with at least three backticks
or tildes. Each block supplies its own imports and tests. Paths, original
line and column numbers, the opening fence line and the digest of the complete
module identify the example. Each suite accepts at most 256 blocks, 64 KiB
per block and 1 MiB of example lines including comment prefixes. Ordinary
comments, bundled modules and fences for other languages supply no tests.
With `--doc --qrate` only the declared source root is needed. The runner
does not read `.qlt` files in this mode.

The `cost` assertion uses the same R₃ selection, native check and metric
implementation as `qleisli profile`. It never evaluates a dense denotation
to count operations. Use `assert_eq!` or `assert!` with `==`, `<`, `<=`,
`>` or `>=` and an unsigned integer. An unavailable metric, unsupported
mapping or exhausted budget fails the case. Inspect `cost` in the case
report for the measurement and `subject` for the checked input.

| Expression | Profile argument | Examples of available quantities |
| --- | --- | --- |
| `cost(f)` or `cost(f, logical)` | default | `logical_width`, then `primitive_operations`, `stored_primitive_operations`, `definition_calls`, `controls`, `repetitions` and `iterations` on a hierarchy, or `logical_actions` on finite Raw |
| `cost(f, lifetimes)` | `--lifetimes` | `data_width`, `peak_live`, `peak_workspace`, `dependency_depth` |
| `cost(f, clifford_t)` | `--target=clifford-t` | `gate_count`, `depth`, `target_t_count`, `two_qubit_gates` and target workspace |
| `cost(f, clifford_t_line)` | `--target=clifford-t-line` | The same target counts, including `routing_swaps` and `routing_cnots` |

Each cost assertion reserves 8,192 logical work units and a further 8,192
emitted gate slots for a target. Reservations count against a shared
1,048,576-unit allowance, including failed attempts. Actual work is reported
separately. Source checking, hierarchy decoding and simulation retain their
own limits. Target cases also bind the measured target bytes to the subject.

Import `qlt::math::identity` for the exact identity permutation of a given
dimension. A bounded reference-only check can bind `let f = dft(1 << n);`
and assert `assert_eq!(adjoint(&f) * &f, identity(1 << n));` after importing
all three constructors. This uses independent exact matrices at dimensions
1, 2, 4 or 8. A `reference_only` result has no checked program subject.

##### Exact operator comparisons

The profile `exact-permutation-r3-v1` checks a unary unitary with one matching
ordered input/output basis of at most six bits. It evaluates the actual
accepted Raw body using exact R₃ arithmetic. The independent reference maps
input column `c` to row `table[c]` with coefficient one. Each row must occur
exactly once. The basis type must match, including products and Unit nodes.
There is no numerical tolerance. Each assertion has at most 1,000,000 charged
work units. The report distinguishes a pass, a mismatch with the first exact
differing entry in column-then-row order, an invalid reference, an unsupported
profile or exhausted budget, and ordinary compiler/checker failure.

Import `use qlt::math::dft;` to write
`assert_eq!(denote(four), dft(4));` for an imported transform. The
`exact-dft-r3-v1` profile constructs entry (row r, column c) as
`exp(2πi rc / d) / √d`, with the first bit of the checked basis
carrying weight one. It preserves full phase and compares all entries
in the same order as the permutation profile. The positive sign and
final output order are significant. No circuit generator supplies
reference entries. For d = 1, 2, 4 or 8 the exponent uses an integral
number of eighth turns. A dimension differing from the selected basis
is an invalid reference. Larger matching transforms require coefficients
outside this profile. Reference construction charges log₂(d) + 3d² units
before allocation, sharing the exact assertion limit with evaluation.

##### Closed-program simulation

`probabilities` evaluates a closed, explicitly prepared and measured
function. For example, GHZ+ measured in the X basis has even parity.

```text
use qli::main::ghz;
use qlt::sim::distribution;

#[test]
fn even_parity_in_x_basis() {
    let even = distribution([1, 0, 0, 1, 0, 1, 1, 0], 4);
    assert_close!(probabilities(ghz), even);
}
```

The list gives nonnegative integer numerators in
[basis ordinal order](type-model.md#bit-order-and-basis-indices).
The first returned bit has weight one, just as in `permutation`.
Flatten a nested result in written order. Bit `i` has weight `2^i`,
counting from zero. The `probabilities` array in JSON uses the same order.
Printed keys and the mismatch field `bits` put the first bit on the left,
as `qleisli run` does.

| Index | Two output bits | Three output bits |
| --- | --- | --- |
| 0 | `00` | `000` |
| 1 | `10` | `100` |
| 2 | `01` | `010` |
| 3 | `11` | `110` |
| 4 | | `001` |
| 5 | | `101` |
| 6 | | `011` |
| 7 | | `111` |

For example, a certain result `10` uses `distribution([0, 1, 0, 0], 1)`.
Under the same convention in CUDA-Q, the two-qubit basis state with
qubit 0 set and qubit 1 clear has its amplitude at index 1. The
corresponding measurement key is `10`.

For `(phase, parity, receiver)` with two uniform independent message bits
and a receiver fixed at zero, use `distribution([1, 1, 1, 1, 0, 0, 0, 0], 4)`.
The simulation settings report `probability_order` as `basis_ordinal`.
The first mismatch reports the lowest differing `index` and its written
key in `bits`.

To migrate a v1 reference, move each numerator from its old index to
the index obtained by reversing exactly the output width in bits,
including leading zeros. Keep the denominator and the source return
order. The profile and reference identifiers change even when the list
is symmetric. The distribution import is unchanged.

The sum must equal the positive denominator. The comparison accepts one
through eight classical bits. The selected compiler also enforces its
[carrier capacity](type-model.md#capacities) of six physical bits for a
single ordinary result type. The typed native compiler checks the closed
function before `sim::run_closed` evaluates that same accepted program.
The function can use a named `adjoint` or a `with_computed` phase
operation. When the computed predicate requires the original source-body
check, the compiler retains the entry's input description even for a
closed function. A failed cleanup check stops the assertion before
simulation.

Lowering the entry draws on the project-wide allowance of 1,000,000 units
of lowering work, which the entry shares with the checks of the other
declarations. The 100,000-unit producer ceiling of other selected entries
does not apply. A refusal for lowering work reports its category once and
names one declaration. The result width and the simulation profile limit a
program separately. For example, the [period lesson](https://github.com/MGYamada/Qleisli/blob/main/examples/shor15_lesson/main.qli)
returns an eight-bit word, which exceeds the carrier capacity.

`closed-probabilities-f64-v2` compares every joint probability with absolute
tolerance `1e-12`. Missing outcomes have weight zero. The analysis retains
small residues. Negative or nonfinite weights and totals differing from one
by more than `1e-10` are inconclusive. JSON carries round-trip decimal
strings, the evaluator, tolerance, ordered probabilities and first mismatch.
This is deterministic numerical evaluation. It supplies no exact equality
or sampling guarantee. The profile allows eight live qubits, 256 components
and 65,536 amplitude cells. Each call reserves 1,000,000 simulator steps from
a 10,000,000-step suite budget because the evaluator returns no measured
work total. At most ten `probabilities` assertions fit in one run across
all test files. Split larger sets across separate runs. The [protocol tests](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/analysis-v033/simulation/tests/protocols.qlt)
also check teleportation with classical feedback.

##### Recursive calls in QLT

A decreasing `Nat` argument proves termination for a checked self-call.
Each QLT profile also limits the expansion of the selected program before
any assertion work or simulation begins.

- `denote` allows call depth 16 and up to 64 combined traversal frames.
  Function bodies, blocks, expressions and static arguments can occupy
  several frames per call.
- `probabilities` checks a depth limit of 16 on function entry. Its counter
  includes enclosing expressions and calls made by library functions.
  For example, expanding `x` also requires calls to `h` and `z`.

Consider a function `flips` that returns its qubit at zero and otherwise
applies `x` to the recursive result at `n - 1`. For the
[depth example](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/qlt-depth-v033/attempt-01/recursive/main.qli),
`denote` accepts nine steps and reaches the traversal limit at ten.
With a closed wrapper that prepares zero and measures the result,
`probabilities` accepts two steps and reaches the entry limit at three.
These counts depend on the body and wrapper. A `work_limit` report
identifies the source call by file, line and column when available.
Ordinary project execution can [suspend a decreasing self-call](functional-boundary.md#recursion-and-finite-elaboration)
and uses separate expansion limits.

##### QCP metrics and QDB handoff

The logical profiler requests exact native checking in `R_3` by default.
Pass `--paradigm=R_infty` to select the wider coefficient domain for this
invocation. The alias `R_infinity` selects the same domain. A refused
coefficient produces `unsupported` with `coefficient_domain`. For a native
hierarchy refusal the location identifies the selected declaration. The
profiler does not retry the request. For example, the
[four-wire Fourier transform](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01/fourier/main.qli)
requires the wider domain. Its logical width is four. The profile supplies
no exact target decomposition or target T count.

With `--target=clifford-t`, QCP schedules H, X, Z, S, S†, T, T† and
positive CNOT on a fully connected target with at most four wires and
8,192 emitted gates. The schedule records S† as `Sdg` and T† as `Tdg`.
Each T or T† contributes one to the T count. S and S† contribute zero.
An explicit sequence of three T gates and a Z costs three T gates even
when it implements T†.

The identity layout reserves no ancillas. The earliest free layer on every
operand determines the unit-duration gate's layer. The JSON artifact records
the output permutation and schedule. Its digest covers the compact sorted
UTF-8 JSON plus one LF. The target binding includes the logical subject.
Unsupported mapping exits 1 and preserves the logical report. A null T count
is distinct from zero. No synthesis, approximation or target proof is implied.

For `--target=clifford-t-line` the sites form a bidirectional path numbered
from zero. A distant CNOT moves its control one edge at a time towards the
target. Each adjacent exchange applies CNOT in the forward, reverse and
forward directions and counts all three gates against the same 8,192 limit.
Subsequent operations use the resulting placement. `final_layout` maps input wires
to sites. `output_order` lists the final sites in the requested output order,
including logical rewires. Each gate records its physical operands, earliest
free layer and whether routing introduced it.

Both models reserve the input width throughout the circuit. Exchanges reuse
occupied sites. `logical_qubits` equals `peak_live`, and `synthesis_qubits`,
`routing_qubits` and `ancillas` are zero. In the example, `distant` uses one
two-qubit gate at depth three on the fully connected model. On the line the
exchange adds three two-qubit gates and increases the depth to six. Both schedules contain one T gate.

Counts refer to the selected implementation. The common source judgment
covers all loaded declarations. Concrete obligations follow the selected
implementation, its original dependencies and the evidence they require.
The profile needs no retained instance for an unrelated `ctrl`
declaration. Each applicable `ctrl` requires its own checked interval. Use `qleisli check <source-root>` to check every concrete root.

The default CLI command requires an exported pure unitary entry. Read the
`profile` field before comparing reports. QCP selects the representation
before native checking. A failed check ends the request. The profiler has
no `--ir-profile` option.

| Profile | When selected | Main count |
| --- | --- | --- |
| `hierarchy-logical-v1` | Default for compact implementations, including structural [zero-width basis conversions](coherent-basis.md#concrete-profiles-and-proof-boundary) | Expanded `primitive_operations` |
| `finite-logical-v1` | Default for a resolved call graph containing `with_computed` or a specialized `basis` table outside the hierarchy transport | Scheduled Raw `logical_actions` |
| `raw-workspace-v1` | Explicit `--lifetimes` | Scheduled Raw `logical_actions` |

Both finite profiles use the selected runtime compiler and bind the actual
Raw artifact and native request. The default honors the chosen coefficient
domain. The finite emitter requires phases in multiples of one eighth
of a turn even in `R_infty`. Explicit `--lifetimes` requires `R_3` and
measures a straight-line unitary Raw body even when the entry declares a
more general effect. A schedule grants no additional operation access. A
Clifford+T target request on `finite-logical-v1` preserves the logical
report, marks the mapping unsupported and exits 1 with a null target T count.

The hierarchy counts the checked implementation.
It summarizes each stored definition once in dependency order. Every child
reference contributes one definition call per invocation. A repeat scales
its entire child summary, including nested iterations. At count zero it
contributes one repeat and no child invocations. Structural nodes and rewires
cost zero primitive gates. Gate leaves and dyadic phases each count as one.
A control wrapper adds one control. Direct CNOT and Toffoli leaves carry one
and two controls respectively. An operation lowered into multiple primitives
is counted in its emitted form. The logical width is the input axis count.

JSON lists `stored_primitives` in definition order, with zero-based
definition and Raw operation indices. A dyadic phase carries `j` and `k`
directly on its definition. `stored_definition_counts` groups the compact
definitions by their implementation kind. Child calls and repetitions
increase expanded counts without duplicating the stored list.

For example, [one standard CNOT](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/qcp-profiles-v033/attempt-01/cnot/main.qli)
calls `std::gate::cnot`. The library controls `x`, which applies H, Z and H.
The library represents Z by a dyadic phase with `j = k = 1`. This gives
three stored primitives and one control. The two gate leaves, one phase,
one control, ten rewires and ten sequences form 24 definitions. In this
example each definition below the root is invoked once, for 23 definition
calls and one direct source call. QASM export can emit a single `cx`
for the same operation because it counts a different representation.

The report separates stored primitives, expanded counts and direct source
call sites in the selected entry. Without a target decomposition the target
T count is unavailable. The 8,192-unit analysis budget charges stored
definitions, child references, Raw leaf operations, input owners and wires,
and selected entry steps. Ordinary source, transport and checker work have
their own limits. Overflow of an expanded unsigned 64-bit count fails.
No branch, lifetime, timing or routing model is assumed.


The `straight-line-logical-v1` profile counts direct H, X, Z, T, CNOT and
Toffoli nodes in a checked Raw unitary with constant live width and at most
16 logical wires. Split, join and zero-width ownership transitions update
owner-to-wire associations at zero gate cost. A gate's layer is one plus the
latest layer on any participating wire. Width counts the input wires and
depth is the maximum layer, or zero for an empty circuit. Analysis charges
one unit per input owner, input wire and Raw operation, with a ceiling of
8,192 units. Other Raw operations receive an explicit unsupported outcome.
The target T count is unavailable without a target decomposition. The development CLI selects the hierarchy or finite profiles for `cost(f)`.

The two finite CLI profiles use the straight-line wire rules above. Both
report `data_width`, `logical_actions`, `dependency_depth`, `peak_live`,
`peak_workspace` and scratch intervals. For `finite-logical-v1`,
`logical_width` equals the input data width. The following rules count
actions on the checked implementation.

- A reversible `LiftBasis` table costs one action on all its input wires.
  The zero-width identity costs zero. For example, the two-bit map
  `(a, b) ↦ (a, a xor b)` takes one layer with two live wires and no scratch.
- For a flat `ApplyUnitary` circuit, each Hadamard or monomial step costs
  one action on its target axes and controls. A checked function call
  expands its implementation circuit in the given axis order. An adjoint
  reverses step order. Every enclosed action depends on the outer controls.
  Thus a call of the standard CNOT uses three layers for the controlled
  H, phase and H. Calls with internal workspace or branch operations
  receive no schedule because circuit extraction can hide their costs.
  This includes an adjoint, a power or a coherent arm whose extraction
  replaces a compute scope by its logical action. Profiling a direct
  call retains the explicit scope and its scratch intervals.
- The same 8,192-unit limit charges each visited circuit step, each target
  and control axis including inherited controls, and each Raw operation
  inspected in a called implementation. A table is charged as one operation,
  independently of its size. The source and native checks have separate
  limits for constructing and checking the table.

The hierarchy and finite profiles refuse a `global_phase_eighth` scalar
that has no wire schedule. The diagnostic names the operation and its
source location. A control makes a global phase relative to the other
arm. Never drop it when calculating a schedule.

Two kinds of computed scope have explicit workspace rules.

- For `ComputeUseUncompute`, each forward and inverse XOR table is one
  logical action on the entire source and its fresh scratch wires.
- For `StructuralCompute`, each literal XOR step in the forward and inverse
  circuits is one action on its listed source controls and the single
  scratch wire. Both circuits must be nonempty. The first forward step
  starts the lifetime and the last inverse step ends it.

Each interval identifies its `scope_form` as `xor_table` or
`structural_xor` in both text and JSON. The selected entry and bodies
that require original source checking can use structural predicate steps
when the predicate can be synthesized. Other eligible scopes use a table.
For example, selecting a wrapper that calls the same oracle can yield a
table in place of several XOR steps. Compare schedules using the reported
form and the selected entry. The cost counts the checked operations.

Each protected use takes one layer on its controls and target, or its
protected bit. The model charges no layer for allocation or clean release.

Data wires are live throughout. The ith ancilla of every scope uses
scratch slot i. The next use depends on the last layer of that slot
even after release. A lifetime records the zero-based operation, fresh wire
identity, zero-based slot and inclusive first and last layers starting at
one. Peak workspace is the maximum simultaneous scratch count. Peak live
adds data width. The limit is 16 live wires. Each scope additionally
charges one work unit per ancilla, target, protected use and individual
control against the same 8,192 units. Each structural XOR step adds one
unit for the step, one for its scratch target and one per control. Arithmetic overflow fails
the request.

Unsupported operations, wireless scalar actions, measurement, classical
feedback and Raw `QuantumIf` branches receive no schedule. A source `qif`
lowered to flat controlled steps uses the circuit rule above. The report leaves
expected depth unavailable without a branch probability model. Logical
action counts exclude synthesis, routing and device timing. For example,
two disjoint H gates have depth one. Two H gates on one wire have depth
two. Two consecutive one-bit compute, Z and uncompute scopes on that wire
occupy slot zero at layers 1–3 and 4–6, with peak live width two.

The QLT mismatch supplies exact row and column coordinates, basis labels, and
coefficients for the checked artifact. QDB can later start from that observation
and its assertion identity. A source location requires a map tied to the
same captured bytes and IR node. The [QPTL finite circuit model](https://github.com/MGYamada/Qleisli/blob/main/qptl/README.md#ordered-finite-circuit-equations)
has separate kernel-checked examples with exact phase and tensor axis order.
The [experimental debugger](https://github.com/MGYamada/Qleisli/blob/main/qdb/EXPERIMENT.md)
reconstructs a bounded operator claim from a native-checked hierarchy.
By default, inspection without `--qptl` exits 0 with an inconclusive proof status.
An explicitly selected proof run exits 0 on a checked proof or exact
counterexample. Only explicit `--thinking` can contact a model.

Use `--exact` for a deterministic ordered comparison. It accepts one or
two separate Bit ports and I, H, X and Z layers, including a final output
swap. The requested operator is I or, on one wire, Z. QDB reports the
first differing row and column in row-major order, with the first axis
as the low bit. `phase` means the complete operator is the negative of
the request. `axis_order` means undoing the output reordering restores
the entire requested matrix. Other mismatches have kind `entry`.

A completed comparison exits 0 for either `equal` or `counterexample`.
The assurance is `exact_comparison`. Add `--qptl=DIR` to check the equality
or the two values and their inequality in Lean. A successful proof has
`kernel_checked` assurance. The Lean claim covers the reconstructed QPTL
equation or differing entry. The proof excludes host translation and source links. A failed proof attempt reports `inconclusive` and exits 1.
See [ordered replay](https://github.com/MGYamada/Qleisli/blob/main/qdb/EXPERIMENT.md#ordered-replay)
for source locations, IR pointers and `--replay`.

For numerical mismatches, save the QLT JSON report. Run
`qleisli debug ROOT --qlt-report=FILE --case=ID` with the original source
and tests, repeating `--qrate` and `--doc` when used. QDB reruns the suite
and compares the complete case, including the written output order,
measurement weights and tolerance. QDB reports a reproduced difference as a
numerical observation.
The handoff retains the original artifact and request inline up to a combined
512 KiB. Larger inputs are identified by digest and reconstructed from source.

### Generated source

Some source is written by a program and not by a person. A generator may
produce `.qli` source or typed program structure.

Rules:

- Generated `.qli` and generated typed program structure must undergo
  ordinary checking.
- A meta expansion must not inspect live quantum state, inject trusted IR or
  escape the source, effect and evidence obligations of the original.

#### Experimental local uncomputation

The development build accepts `qleisli think uncompute ROOT --method=baseline --out=PATH`
for the [two finite qRAII examples](https://github.com/MGYamada/Qleisli/tree/main/experimental/raii).
The input uses ordinary local variables and one explicit
`apply_contract(F, V, q)`. The search proposes an inverse at the return
of F. The file records its source occurrence, ordered axes and replay
evidence. Use `qleisli think uncompute --help` for the optional live
Codex configuration.

`qleisli run ROOT --qraii=PATH` reconstructs and checks the physical
workspace circuit offline. Every invocation requires a fresh native
decision on the completed program. A proposal cannot authorize execution.
Regular checking and running retain the original linear ownership rules.

### Derived artifacts

Serialized Core or IR, caches and generated artifacts are derivative: a tool
produces each of them from source or from another artifact.

Rules:

- A supported artifact path must bind its source and its context where it
  makes a claim about source. It must obtain the applicable fresh independent
  check.
- Valid output IR alone does not prove that the source was preserved.
- An optimizer or a backend intrinsic implements a meaning that the source
  has already requested. Recognizing a pattern cannot decide what the source
  means.
- Output, phase, axis order, workspace, references and resources keep the
  obligations of [realization](realization.md) and of the
  [production boundary](production-boundary.md).

## Qrate, module and file

This section separates three units that are easy to confuse: the qrate, the
module and the file. A **module** is a namespace with a canonical name, and
it is the unit of visibility. A **file** stores source. A qrate may contain
ordinary source, documentation, tests or QLT, proofs, resource metadata and
explicitly permitted build artifacts.

Rules:

- Bundling an item in a qrate gives the item no extra authority.
- A qrate may depend on other qrates. It must not extend, weaken or bypass
  the language semantics or the required verifier gates.
- A qrate owns its package, its version and the boundary of its public API.
  The module rules and the declared visibility rules of the language
  determine access.
- A filesystem directory never grants an additional public, private,
  qrate-local or semantic permission.
- These definitions fix concepts. They add no visibility modifier.
- Work on module and import ergonomics must preserve this qrate contract and
  the identity distinctions below.
- A tool that manages, obtains, resolves, checks or records qrates must
  follow this contract. This requirement applies to qargo, a separate tool
  that this repository does not contain.
- The behavior of such a tool does not define what a qrate means.
- Six parts of a package system each require a supported package
  specification of their own. They are a registry, an installer, a solver, a
  lockfile syntax, a policy for duplicate versions and a policy for
  dependency cycles.

### Identities

Two things can share a name and differ in content. This section therefore
keeps four identities apart: a package, a declaration, a program instance and
a distribution have distinct identities. The table states what each identity
has to distinguish.

| Identity | Required distinction |
| --- | --- |
| Logical package | The qrate name and the package version, with the declared edition and toolchain compatibility. Equal names and versions alone do not identify the selected content. |
| Canonical declaration | The qrate identity, the canonical module path and the declaration identity. A resolved context selects the package instance. Absolute paths, line numbers and temporary generation names are coordinates for diagnostics and storage. |
| Resolved program instance | The selected source and dependency closure, the relevant configuration and static actuals, the requested edition, the pair of toolchain and [canonical std](#canonical-std-and-the-selected-toolchain), and the declared generation inputs. Required profiles and evidence additionally bind the artifact and the checker. |
| Distribution artifact | The exact bytes of the package or archive, and their provenance. Archive layout and content hashes identify a distribution. They do not define the mathematical meaning of a declaration. |

Rules:

- These identities are normative identity inputs. They are not source types,
  not a stabilized hash algorithm, and not a claim that an artifact schema
  carries all of them.
- Dependency selection must be explicit, or deterministically implied by the
  selected toolchain.
- A supported locked graph must record the immutable selected instances. It
  must reconstruct the same source and program selection.
- An ambiguous or unsupported dependency or version policy must not be
  inferred from Cargo conventions.

### Relocation

Source moves: a directory is renamed, a package is repacked, a generator
writes into a temporary directory. This section says which moves change a
name and which do not. A canonical identity and a storage location are
separate.

Rules:

- Suppose that unchanged source moves and that the move preserves its
  canonical qrate, module and declaration identity. The move does not rename
  the declaration. It does not change what the declaration denotes.
- A move of the packaging layout may change archive bytes and provenance
  without changing that canonical name.
- Moving a declaration from canonical `algebra::operation` to
  `transforms::operation` changes the namespace.
- The distinction also applies to generated files. A temporary directory is
  not a semantic identity of its own.
- Evidence and caches must distinguish canonical program identity from
  storage locations. They must bind the bytes of the source, of the
  dependencies and of the artifacts, and the exact interfaces.
- Stable names or equal widths do not authorize substituting one piece of
  evidence for another.
- A storage move alone supplies neither a proof nor permission to rebind an
  accepted handle.
- When a checked subject or a representation changes, the change requires
  its applicable fresh checks and its preservation or transport support.

### Module names and storage paths

```text
--module=NAME=PATH --entry=MODULE::FUNCTION
```

A module has a name, and its source has a place on disk. The filesystem
convention derives the name from the place. It maps `src/algebra.qli` to the
module `algebra` when `src` is the selected root. Nested relative components
form nested module names. This mapping is a convention of the frontend. The
explicit binding form above names a module and its storage path separately.

Rules:

- The module name participates in identity. The absolute source path is
  provenance.
- Each bound file belongs to a source tree. That tree must separately satisfy
  the explicit edition check of its manifest.

Both of these option forms are supported:

```text
--module=algebra=/first/storage.qli --entry=algebra::operation
--module=algebra=/second/location.qli --entry=algebra::operation
```

With the same checked source and context, both forms request the same module
name and the same declaration name. The paths locate different storage. The
forms are supported CLI options. They are not full commands, and they are no
evidence that the two compilations have been compared.

<a id="current-adapter-and-remaining-binding-gaps"></a>

## Source-tree manifest

```toml
schema-version = 2

[qrate]
name = "example"
version = "0.1.0"
edition = "2026"

[source]
root = "src"
```

A source tree states its edition in a manifest. The block shows the supported
spelling of a source-tree manifest. A source file uses the nearest
`Qlirgo.toml` in its directory or in an ancestor directory. The `qleisli` CLI
knows these keys:

| Key | Value | Use by the `qleisli` CLI |
| --- | --- | --- |
| `schema-version` | The integer `2` | Required |
| `[qrate].edition` | The string `"2026"` | Required. It selects the constitutional edition. |
| `[qrate].name`, `[qrate].version` | The name and the version of the qrate | Not validated in a user manifest |
| `[source].root` | A relative directory path | Read only with `--qrate` |
| `[tests].root` | A relative directory path | Read only by `test` with `--qrate` |
| `[docs].root` | A directory path | Not read |
| Any other key | Any value | Ignored, with a warning |

Rules:

- Every ordinary `.qli` and `.qlt` source tree must explicitly select a
  concrete constitutional edition in schema-2 `[qrate].edition`. There is no
  fallback to a default, to "current" or to "latest". The loader rejects a
  tree without a manifest with the code `project`.
- The edition selects the constitutional regime. The selection does not
  depend on the toolchain release or on the source grammar. Changing the
  selection requires an explicit edit to the manifest. Updating the toolchain
  preserves the declared edition.
- `schema-version` must be the integer `2`. `[qrate].edition` must be a
  string that names a supported edition, and `"2026"` is the only one. The
  loader rejects a manifest that breaks either requirement with the code
  `project`.
- A manifest that declares only the schema version and the edition is valid
  for an ordinary source tree. That tree is not thereby a full qrate.
- The check of the schema version and the edition does not validate every
  name, version or package contract of a qrate.
- The CLI ignores an unknown key and reports a warning for it. A known key
  implements no feature, no dependency selection and no build action.
- Dependency tables are unsupported. The CLI treats `[dependencies]` as an
  unknown key: it warns and ignores the table.
- A raw or foreign caller must select the edition explicitly. It must not
  derive the edition from the product version or from std.

The [QLV3 boundary](execution-view.md#native-envelope-cutover) carries the
selected edition through native acceptance.

The loader accepts the manifest above. It also accepts this manifest, which
declares only the edition:

```toml
schema-version = 2

[qrate]
edition = "2026"
```

The loader rejects each of these manifests with the code `project`:

| Manifest | The message contains |
| --- | --- |
| `schema-version = 1`, or no `schema-version` | `Qlirgo.toml requires schema-version = 2` |
| `edition = 2026`, an integer | `explicit string [qrate].edition` |
| `edition = "2027"` | `unsupported Qleisli edition` |

A manifest with the additional top-level key `unused = true` is accepted. On
`check`, `run`, `sample` and `emit-ir`, the CLI reports a warning with this
message:

```text
unused manifest key `unused`; this Qleisli command ignores it; check the schema-2 spelling (qlirgo may reject unsupported metadata)
```

> **Implementation note.** `parse_manifest` in
> `src/frontend/project/edition.rs` checks the schema version and the edition.
> Project discovery uses the same parsed table to find unknown keys in
> every captured manifest, including the manifest that selects a qrate's
> source root. The CLI prints the warnings to standard error. With
> `--format=json` it reports the warning as a diagnostic record with the code
> `project` and the severity `"warning"`.

## Qrate source selection

```text
qleisli check <qrate-directory> --qrate
```

Pass `--qrate` when the directory that you name is a qrate and its manifest
says where the sources are. `--qrate` opts into the explicit source root
beneath the selected qrate directory. The manifest of that directory names
the root in `[source].root`. `check`, `run`, `sample`, `emit-ir` and `test`
accept the option. `verify-ir`, `profile` and `doc` do not. Root selection
does not resolve dependencies or build packages.

Rules:

- The selected directory must itself contain `Qlirgo.toml` or `Qargo.toml`.
- That manifest must give `[source].root` as an explicit string.
- `[source].root` must be a nonempty relative path. It must not contain a
  parent traversal, and no component may be named `target`, in any ASCII
  case.
- Every component of the path must be a directory that is not a symbolic
  link.
- For `test --qrate`, the same manifest must give `[tests].root` under the
  same path rules. Neither selected directory may contain the other or
  name the same directory. Both inherit the captured edition. Nested
  manifests must pass the ordinary edition checks.
- The loader rejects a selection that breaks one of these rules with the code
  `project`.

The loader accepts the roots `src`, `./src` and `src/./`. It rejects `../x`,
`/abs`, the empty string, `.`, `target` and `src/TaRgEt`.

## Captured manifests

A **captured manifest** is the validated manifest text that selected the
edition of a source. A loader retains it with the project that it loads.
Later work on that project uses the retained text and does not read the
manifest file again.

Rules:

- A qrate selection retains the exact validated manifest bytes that selected
  its source root. Later loading from that selection inherits the captured
  request. It does not reread the selecting manifest.
- A fresh selection sees an explicit edit of the manifest.
- Discovery captures each nested manifest. It associates the manifest with
  the original paths of its `.qli` and `.qlt` files. A nondirectory entry
  with either extension must be a regular file. Otherwise the loader
  reports `project` at that path.
- Project preparation rejects a changed root or a changed module inventory
  that has no matching captured context.
- The in-memory constructor `Project::from_modules` requires an explicit
  `edition::Edition`. It claims no file manifest provenance, and it has no
  default selector.
- The checked methods of `Project` use the retained bytes without reloading
  configuration.
- `ParsedProgram::load` captures the manifest of each selected module.
- The manifest-free `ParsedProgram::parse(edition, modules)` requires an
  explicit `edition::Edition`.
- Every native kernel is bound to an explicit edition. It validates that
  edition against the fresh QLV3 response before it issues a handle.
- A capture is a requested context. It is not acceptance evidence.

> **Implementation note.** On Unix, `QrateSource` in
> `src/frontend/project/manifest.rs` retains the identity of the selected
> directory while it loads. Other targets rely on their documented filesystem
> trust assumption.

## Input limits

The bounded loader limits the bytes that it reads. It applies one limit to
each manifest, one to each source file and one to the project as a whole.

| Limit | Value | Scope |
| --- | --- | --- |
| Manifest | 65,536 bytes | Each manifest under either supported name |
| Manifest nesting | 64 levels | Each assignment, including unknown keys, under either supported name |
| Source file | 1,048,576 bytes, or the value of `--source-bytes=N` | Each source file |
| Project aggregate | 16,777,216 bytes, or the value of `--project-bytes=N` | The source text and the retained manifest text of one project |

Rules:

- Retained manifest text and source text share one budget, the aggregate
  input budget of the project.
- Each manifest that the loader reads counts once. The sources that inherit
  that manifest share its bytes.
- The limit for a source file and the limit for a manifest are separate.
- A tree whose source text alone is near the aggregate limit may need less
  input data, because its manifests count too.
- The explicit Legacy loader, which `--legacy-source-limits` selects, is
  outside the aggregate byte limit.
- Before parsing TOML, both loaders count one level for each component of
  the current table header, each implicit table formed by a dotted key and
  each enclosing array or inline table. Sibling entries have separate paths.
  Punctuation in quoted strings, quoted keys and comments adds no levels.
- The loader rejects a manifest over its limit with the code `project`. It
  rejects a source file over its limit, or a project over the aggregate
  limit, with the code `limit`.

## Configuration selects inputs, not language rules

A manifest configures the inputs of a program. It does not configure the
language. This section lists what a manifest can select and what it cannot
change.

Rules:

- A manifest may select supported source inputs and environment inputs.
- A manifest must not redefine typing, ownership, effects, primitive meaning,
  verifier rules or theorem statements.
- A field can purport to ignore phase, to allow dirty clean-release, to
  insert measurement or to trust external operations. Such a field grants no
  such permission.
- Unknown metadata does not become an executable feature by being present or
  hashed.
- Cargo-style additive features are not adopted implicitly.
- Supported configuration that changes the executable selection belongs in
  the resolved program identity. The selected dependencies and source
  components, the closed static actuals and the declared generation inputs
  must be reproducible.
- A choice of target, approximation or synthesis can affect implementation or
  evidence. Such a choice must be recorded in the corresponding realization,
  profile or evidence identity.
- Such a choice must not silently alter the logical denotation of the source
  or weaken an exact obligation. The
  [exactness rules](authority.md#exact-constitutional-obligations) apply.
- A mere diagnostic path, a documentation choice or an archive layout is not
  a semantic switch. Storage and provenance must be recorded separately from
  configuration that changes the program.
- A reproducibility record must expose the relevant closure. It must not rely
  on undeclared network, time, randomness, filesystem state or ambient
  environment.
- An unsupported ambient input must not silently participate in a
  reproducibility claim.
- Hashing a recorded configuration identifies inputs. It supplies no language
  semantics, no proof and no acceptance authority.

For example, the same logical `foo@1.2.0` can be selected with two different
operation providers or with two different static sizes. The two selections
are not interchangeable evidence for one resolved program. `foo@1.2.0` is
conceptual package notation here. It is not a dependency syntax.

## Captured local graphs

The Rust entry point `qrate_graph::check_graph` checks a closed collection
of local qrates. The caller selects the directories. It supplies a
`FrozenGraph` with a root, a run identifier, the host image digest, the
acquisition route, the linked product version, the bundled std content
identifier and the selected native image digest. Only the checker path
can refer to a live executable. The caller verifies the host and route.
Qleisli resolves the checker to a canonical path and verifies its target
and digest before and after the native calls. It reads every source
from the supplied bytes.

Each logical name selects one version and one instance. The instance
contains its selected manifest label, original schema-2 manifest labels
and bytes, relative file inventory, source root and resolved direct edges.
Manifest roots skip `.` components. They must be disjoint, nonempty
relative directories without parent traversal or any component named
`target` in any ASCII case. Captured labels use portable slash-separated
components without backslashes, colons or NUL. The source root supplied
by the caller must match the declared spelling or its normalized label.
Selected and nested manifests share the ordinary nesting limit of 64.
Grouped imports share one expansion allowance across the graph.

A separate 1,000,000-unit source expansion allowance covers finite
lowering for the entire graph. All reachable dependencies contribute,
even when a function is never called by the application. A successful
standalone check gives no reservation in the combined check. Moving
unused modules into a different qrate saves their work only if that
qrate becomes unreachable from the root.

`qrate_graph::check_graph_with_work` returns the usual result and an
optional `GraphWork` reading from that same run. The reading becomes
available once finite lowering charges the counter. It includes the
ceiling, charged units and any refused increment. The per-instance
declaration body subtotals include nested calls in each root. Bundled
roots and charges outside bodies are listed separately. The subtotals
sum to the charged units even for an interrupted root. A zero subtotal
can mean a root has not yet been visited. Source expansion refusals on
either graph API include the same breakdown.

The root may select a custom manifest filename. A dependency directory
uses its conventional manifest. The request records the selection even
when two files have identical contents. The following table
illustrates a declaration in the referring manifest.

```toml
[dependencies]
gates = { path = "../gates", version = "1.0.0" }
```

The alias is an identifier. An optional `package` field selects the logical
name when it differs from the alias. A version constraint is exact.
`FrozenGraph::bind` reads those declarations again, compares the selected
edges and checks reachability, acyclicity, explicit edition 2026 and the
paired std. It rejects a local replacement for std. A binding records
selection metadata and can exist for an ill-typed program.

The graph grammar uses `@alias::module::item` for external names in
imports, public re-exports, type paths and calls. For example, a library
can expose a type from its own direct dependency.

```text
pub use @algebra::api::State;
pub unitary fn run(q: Q<State>) -> Q<State> { @algebra::api::keep(q) }
```

An application with only the `gates` edge can use
`@gates::api::State` and `@gates::api::run`. It must declare its own
edge to use `@algebra::api::keep`. A bare `gates::local` names an item
in the application's local `gates` module. Syntax tools retain the
external marker and the original byte offsets. Single-project and
selected-entry checks report the alias that needs a qrate graph.
An external path cannot fall back to a local module or the dependencies
of a sibling.

Grouped imports resolve each expanded path separately. For example,
`use @gates::{api::run, api::State};` selects two items in the direct
dependency. In a constructor or match label the final two segments
denote a type and its variant. A module with the same name as the type
does not change that interpretation.

The graph adapter assigns a distinct internal key to each pair of
instance and module. The root's `main` module retains the ordinary entry
role. The lexer locates each qualified path in its own original source.
The adapter resolves its module key in the referring instance and keeps
a map of replaced intervals to half-open UTF-8 byte ranges. The ordinary
project checker then resolves declarations and re-exports and checks
visibility, nominal types, ownership, contracts and all bodies, including
unused dependencies. It issues the usual native requests for concrete
obligations. A graph with no source modules omits native selection.
A graph failure rejects the entire request.

The profile accepts up to 128 instances and 1024 source modules, at most
1 MiB per source and 16 MiB of source text in total. The ordinary checker
limits also apply. Each instance identity binds the name, version,
edition, profile, linked frontend and std, named module bodies and
the instance identities of its direct targets in alias order. The
request also binds the run, host, route, protocol, selected checker,
raw manifests and all captured files. Relocating a directory preserves
identity for identical relative paths and bytes.

A successful `GraphReport` exposes the binding, declaration origins and
the ordinary decision report. The host compares them with the actual
capture. The module map and reports supply diagnostic provenance.
They confer no execution authority or proof that the original external
spelling and the checked program have the same meaning.

## There is no trusted build script

A build can run code of its own, such as a generator or a script. This
section says what such code can produce and what it cannot. Build-time
execution may produce ordinary inputs or artifacts.

Rules:

- Build-time execution must not create a primitive, a verifier rule, a
  Meaning receipt, accepted IR, a clean ancilla claim, a hidden observation
  or a package-local semantic extension.
- An external Rust, Python or shell generator is untrusted. Its outputs
  receive the same applicable ordinary source checks and independent native
  checks.
- A compromised generator may change source. Its provenance cannot make
  invalid output accepted.
- Obtaining or resolving a qrate does not grant permission to execute
  arbitrary code on the host.
- An external build action must be explicit, inspectable and scoped to its
  declared inputs and capabilities.
- The preferred generation defaults exclude undeclared ambient inputs.
- Build success is organizational evidence. It is not Soundness, exact
  equivalence, cleanup, Physical Realizability or quantitative Resource
  Safety.
- A build generator and a runtime foreign provider are different boundaries.
  Native code, callbacks, plugins and opaque operation implementations need
  an explicit contract, evidence, capabilities and resource obligations, or
  genuine primitive admission.
- Packaging such code or running a build step grants no runtime semantic
  entry.

The forbidden escalations include these:

| An artifact or event | Does not establish |
| --- | --- |
| A QLT pass | Meaning evidence |
| A docstring | A verified contract |
| Generated IR | Acceptance, merely because a compiler emitted it |
| Build success | A clean workspace |
| A package install | A trusted primitive |
| Backend recognition | A source equation |

Each claimed artifact needs its own applicable checking and correspondence.

## Input files for artifact commands

Artifact and request paths name regular files. The CLI refuses a symlink,
directory or special entry at the final path component. This rule covers
`verify-ir`, engineering comparison inputs and requests, `interop` files,
and request files for selected-entry commands. `interop` also accepts
`-` to read a QASM or QIRF stream from standard input.

> **Implementation note.** On Unix the CLI opens these files with
> `O_NOFOLLOW` and `O_NONBLOCK` and verifies each descriptor's file type
> before reading. On Windows it opens the final entry directly and refuses
> reparse points.

## Canonical std and the selected toolchain

The **canonical std** is the standard-library qrate that an official Qleisli
product selects and bundles. Std comes with the toolchain: a user does not
select it separately.

Rules:

- The official Qleisli product `X.Y.Z` selects and bundles the canonical std
  qrate `X.Y.Z`.
- The complete version string must match, including any prerelease and build
  suffixes. Qleisli `0.3.1` pairs with `std` `0.3.1`.
- An official mixed pair is not supported.
- To select an older or a newer canonical std, a user must select the
  matching Qleisli toolchain. Std is not a standard-library dependency that a
  user upgrades independently.
- A normal user manifest does not independently choose std.
- A user qrate keeps an independent version.
- The pairing is a privilege of distribution and compatibility only. The
  ordinary `.qli` of std follows the same checking as user source and
  third-party source: source, public-effect, evidence and native checking.
- The std namespace cannot hide an observation or introduce a primitive.
- Resolution records, reproducibility records and official release records
  must make the effective pairing of toolchain and std unambiguous. They must
  reject a stale or mismatched supported pair.
- Source version synchronization and release assertions are necessary. They
  do not implement qargo resolution, and they do not turn matching version
  strings into a semantic proof.

The [stdlib contracts](stdlib.md) and the
[primitive boundary](primitive-boundary.md) govern the meanings of std.

### The embedded std manifest

The compiler embeds one fixed ordinary std source set and the manifest of
that set. The **embedded-manifest gate** is the check that the loader applies
to that manifest before it loads the set.

Rules:

- The embedded manifest must declare the string `[qrate].name = "std"`.
- The embedded manifest must declare a string `[qrate].version` exactly equal
  to the compile-time product version of the compiler. The equality includes
  prerelease and build identifiers.
- The gate rejects an embedded manifest that breaks either rule with the
  code `project`.
- A user manifest keeps its normal schema and edition checks and its
  independent package version.
- Release synchronization includes `stdlib/Qlirgo.toml`.

> **Implementation note.** The private function `check_bundled` in
> `src/frontend/project/edition.rs` is the gate. It parses the immutable
> embedded bytes once. Its cached result applies only to the embedded
> manifest. The gate caches no source judgment and no native acceptance
> judgment.

### The bundled std descriptor

A Rust caller can ask which std the linked library carries. The read-only
Rust API `frontend::project::bundled_std()` answers after the
embedded-manifest gate. It returns a privately constructed descriptor.

| Accessor | Value |
| --- | --- |
| `product_version()` | The complete product version of the linked library |
| `name()`, `version()`, `edition()` | The name, the version and the edition of std |
| `manifest()` | The exact embedded manifest |
| `modules()` | The complete inventory: the canonical name and the source of every embedded module |

Rules:

- The descriptor describes the embedded bytes of the linked library.
- The call performs no toolchain selection, no source check, no native
  check, no serialization and no digest computation.
- The descriptor issues no accepted handle, no semantic evidence, no
  authenticated release identity and no native binary attestation.

### Records of the qargo tool

qargo is a separate tool. Its
[linked-Qleisli contract](https://github.com/MGYamada/qargo/blob/bbce16aed2830eb52cc78ac4b8873e1817663736/docs/linked-qleisli-030.md)
specifies how qargo records the linked pair. This repository does not
produce these records.

| Record or field | Content that the qargo contract specifies |
| --- | --- |
| `qargo.result` and `qargo.build-record`, version 2 | The linked pair of Qleisli and std |
| `effective_std` | The complete Qleisli and std versions, the std edition, the exact manifest digest, the canonical module and source digests, and a content identity |
| `source_configuration_id` | A separate binding of the captured source configuration |

The qargo contract also specifies these points:

- Nonempty checking retains one `Project` and its explicit edition. Build
  metadata uses that same retained `Project`.
- Empty inputs retain no native acceptance claim.
- Reusing an artifact with changed versions, std contents, module inventory
  or configuration fails without overwriting the artifact.
- The diagnostic for a dependency table belongs to qargo. It explains that
  canonical std comes with the linked Qleisli toolchain, and that another std
  version requires its matching toolchain. The `qleisli` CLI does not produce
  this diagnostic.

Rules:

- These records describe observed inputs and checking. A hash is not
  publisher authentication and not mathematical evidence.

## Release identity and compatibility

The ecosystem has three products, and each has a version of its own. This
section says how an installation identifies a release of each and checks
that the releases fit together. Select one complete release of each product.

| Product | Components with the product's exact release version | Version authority |
| --- | --- | --- |
| Qleisli | Compiler, native checker and canonical std. QLT, QDB and QCP join the same release when shipped. | Qleisli root Cargo `[package].version` |
| qlirgo | `qlirgo`, `qlilint`, `qlifmt` and `qlidoc` | qlirgo root Cargo `[package].version` |
| qleisliup | The installer and selector use their own release | qleisliup root Cargo `[package].version` |

The linter uses the name `qlilint` starting with v0.3.1. Earlier companion
bundles used `qlinties` or `qlippy` for the linter and `qargo` for the project
tool. The current Qleisli release inventory comprises the compiler, the
checker and std. The [development commands](#development-commands) are
available in source builds. QDB proof checking requires a separately provisioned development environment.

A supported official install, update or rollback selects a complete snapshot
of a product. Verify the inventory of that snapshot before switching the
active selection to it. Each bundled component inherits the full version of
the product, including the prerelease identifier. Reject a snapshot that is
incomplete or that mixes versions. The exact
[canonical std pairing](#canonical-std-and-the-selected-toolchain) is one
application of this rule.

### Aligned product versions

Official pairings of Qleisli and qlirgo use the same product version from
v0.3.1 through v0.4.4, for example Qleisli 0.3.1 with qlirgo 0.3.1. A pairing
that departs from this rule must carry an explicit, reviewed exception
record. The rule coordinates two release trains. It does not merge their
repositories, artifacts, release approvals or internal protocol versions,
and a shared version creates no simultaneous or circular publication
dependency. qleisliup keeps its own version schedule.

Equal version strings are not evidence that two releases work together. The
reviewed compatibility declaration of qlirgo states which Qleisli releases it
supports, and checks of the actual artifacts qualify each official pairing.
A tool must not silently select an unverified pairing or a prerelease; a
prerelease must be selected explicitly and be supported. From v0.4.5,
Qleisli and qlirgo may version and release independently. Reviewed
compatibility metadata then determines their supported pairings, and
independent versions do not imply that arbitrary versions work together.

### Declared pairing and exact identity

One release may support a separately versioned release of the other product.
Resolve that pairing from the machine-readable metadata that the
distributions supply. Require an explicit declaration for the requested pair
of Qleisli and qlirgo. Reject an unknown pairing. When a capability is
declared unavailable, treat it as unavailable and keep the selected
toolchain.

The minimum contract uses the following fields. A format may store them
in a signed index, a distribution manifest or its referenced receipts.

| Identity | Contents |
| --- | --- |
| Product and release | The product name, the complete version, and the component inventory with the exact version of each component |
| Exact build | The source revision, the host or target, the SHA-256 and the size of each artifact, and the identities of the emitted compiler/checker build and of the bundled std |
| Interfaces | The supported constitutional edition, the analysis protocol, the artifact schemas and the target/cost-model identities, recorded separately |
| Compatibility | The other product and release that are explicitly supported, the applicable protocol/schema versions or supported ranges, the `R_infty` coefficient wire format with the profiles that each side reads and writes, and the availability of capabilities |
| Required environment | The checker, proof/kernel environment and evidence identities for the validation the release claims |

Exact `R_infty` coefficients cross the boundary between the compiler and the
checker in the canonical `rinfty-sparse-v1` wire format. Its two profiles
differ only in the range of the phase numerator. The word profile admits
phase numerators that fit in 64 bits. The wide profile also admits larger
phase numerators. Both profiles share the limits of 262,144 wire bytes,
4,096 terms and exponents of at most 1,000,000.

Rules:

- A pairing record must name the wire format and the read and write
  profiles of each side. The product version alone does not identify them.
- A wide-profile reader must decode each word-profile message to the same
  exact value, and re-encoding must reproduce the same bytes.
- A qualified pairing whose checker reads the wide profile must accept a wide
  message within the limits.
- A reader without the wide profile must refuse a wide message. No component
  may narrow or approximate that message, accept it unchecked or fall back to
  another checker.
- A refusal for an unsupported version or profile must stay distinct from a
  typed capacity refusal by a reader that supports the profile.

> **Implementation note.** `scripts/check_v032_wide_package.py` checks a
> packaged 0.3.2 pair against the published 0.3.1 checker. Both checkers
> accept the retained canonical wires in `tests/fixtures/rinf_scalar` and
> refuse an `R_3` membership request outside that domain. The 0.3.1 reader
> predates the wide profile and refuses the 65-bit reflected phase with
> `limit`; the 0.3.2 checker accepts it. Each checker answers `version` to a
> request that names the other product version. A 0.3.2 installation that
> carries the 0.3.1 checker refuses before it sends a native request.

Use the artifact identities to check the selected bytes before use. Where a
result promises reproducibility, retain the exact identities of the source,
the checker and the artifacts that produced it. A human-facing version
identifies the release. The manifest and its associated receipts identify
the exact build.

qleisliup consumes the declared metadata to select an immutable snapshot.
The bound std descriptor and native-result identities provide current
Qleisli coordinates. A linked qlirgo build binds an exact Qleisli package
version and verifies its actual std and checker. A distribution with both
standalone and linked checking records the two Qleisli identities separately.
For v0.3.1, the registry artifact and host checks controlled which linked
pair could be described as an official distribution. After v0.3.1, an
official linked pair requires the published `qleisli-tooling` crate and the
published qlirgo release, checked on each supported host against the public
Qleisli package on GitHub Releases.

> **Implementation note.** The qleisliup toolchain manifest records
> `qleisli`, `std`, `qargo` and `qargo_checker_qleisli` separately. Its
> release manifest binds a host archive by SHA-256 and size. The Qleisli
> distribution report binds the checked commit and tree to the crate digest,
> complete source archive and installation checks. A qleisliup development
> link selects a local directory under its own inspection contract.

### Version-drift checks

A product repeats its version in several files, and the copies can drift
apart. Derive or check repeated manifests and runtime version fields from
the root version of their product. The shared documentation and edition
checks of Qleisli reject drift in the native, Python and Lean version fields
and in the bundled std. The packaged source and installed binaries run
separate distribution checks. The source verifier and the package verifier
of qlirgo check the component manifests and all four executables against the
root version of qlirgo. The complete supported-host distribution retains the
exact build and installation evidence.

## Status and limits

Scope:

- This chapter introduces no registry, no dependency solver, no feature
  system, no build hook, no API for foreign execution and no format for
  accepted handles.
- These rules admit no constitutional interpretation.

Limits of the implementation:

- QLT and QCP support the bounded development profiles above. QDB checks a
  restricted one- or two-wire exact fragment and replays numerical mismatches.
- The preferred in-language generator is a typed static and meta layer. The
  [bounded static fragment](static-language.md) does not implement that
  general system.
- The [captured graph API](#captured-local-graphs) checks a given local
  selection. The host owns directory selection and lockfile policy.
- Two tasks are separate work: general resolution across qrates, and reuse
  of evidence that does not depend on storage.
- This chapter implements no external build action.
- A qrate selection holds the identity of its directory on Unix only. Other
  targets rely on their documented filesystem trust assumption.
- A capture of a manifest is not a snapshot of filesystem contents. The
  contents of a source file may change concurrently during loading.
- A capture is not a complete resolved dependency or configuration identity.
  Immutable retained program snapshots and evidence snapshots are separate
  from the directory selection.
- The embedded-manifest gate does not resolve external qrates.
- A source-root path, a module-import graph, a private source snapshot or a
  successful check does not establish a complete resolved qrate graph.
- The embedded-manifest gate and the qargo records bind the linked pair of
  toolchain and std. For v0.3.1, a prerelease candidate could exercise this
  pairing with the exact checked Qleisli crate and the four locally built
  companion tools, and the official linked distribution required the
  registry package and supported-host installation evidence. After v0.3.1,
  the ordinary audit exercises the pairing with the same-run
  `qleisli-tooling` archive built from the candidate. That run is
  pre-publication evidence and does not qualify an official pair.
- The finite source and QLV3 paths bind the declared edition. The
  companion qargo manifest gate uses the same explicit edition rule.
  The final release verification binds these checks to one candidate.
- Product-version checks, source hashes and this chapter do not replace
  native checking. QLT observations require a fresh native check.
- No resolver selects a Qleisli and qlirgo pairing. Version-topology
  resolution is required before the first independently versioned pairing.
- Qleisli distributions declare no machine-readable `R_infty` read or write
  profile. In a packaged installation, the packaged checker identity
  separates a word checker from a wide checker. A source or developer route
  has only the product version, which does not distinguish a word checker
  from a wide checker of the same version.
- The `lean-kernel` checker contains the wide reader. `R_infty` membership
  uses it directly, and the coefficient check also
  checks the `phase-computation` obligation. The packaged checker and a
  source-built checker are the same `lean-kernel` program. The paired
  rehearsals build it with `lake` from a copy of the Lean toolchain whose GMP
  archive is the pinned one, and link the CLI against the same archive.

Tests:

- `tests/editions.rs` checks edition selection, captured manifests, the
  manifest limit, the aggregate budget and the bundled std descriptor.
- `tests/review_v027.rs` checks the warning for an unknown manifest key.
  `tests/review_v026.rs` and `tests/review_v024.rs` check the rules for
  `[source].root`.
- The unit tests of `src/frontend/project/edition.rs` check the embedded std
  manifest.
- `tests/analysis_cli.rs` checks the qrate layout, names, limits and
  independent source and test discovery.

Proof status:

- The source checks and the native checks implement parts of this boundary.
  They are not a proof of every pipeline.
- This chapter proves no general relocation theorem and no general
  source-preservation theorem.
- The two admitted scoped QLV1 guarantees are protected.
- These rules discharge none of the broader QS, PR, RS and EXACT
  obligations. Those obligations are pending under their recorded premises.
  So are the resource theorems and the general theorems of source, target
  and runtime preservation.
- The six boundary Issues have their individual acceptance duties and
  regression duties. This chapter does not close their umbrella, and it does
  not complete a qrate ecosystem.

## History

- This chapter applies the decisions of six boundary Issues:
  [#169](https://github.com/MGYamada/Qleisli/issues/169),
  [#170](https://github.com/MGYamada/Qleisli/issues/170),
  [#172](https://github.com/MGYamada/Qleisli/issues/172),
  [#173](https://github.com/MGYamada/Qleisli/issues/173),
  [#174](https://github.com/MGYamada/Qleisli/issues/174) and
  [#171](https://github.com/MGYamada/Qleisli/issues/171). It was written for
  the product version 0.3.0-beta.
- [#170](https://github.com/MGYamada/Qleisli/issues/170) holds the qrate
  contract, and [#172](https://github.com/MGYamada/Qleisli/issues/172) holds
  the canonical-identity distinctions. Module and import ergonomics are the
  subject of [#65](https://github.com/MGYamada/Qleisli/issues/65).
- The typed static and meta layer is the subject of
  [#60](https://github.com/MGYamada/Qleisli/issues/60) and
  [#61](https://github.com/MGYamada/Qleisli/issues/61).
- [#164](https://github.com/MGYamada/Qleisli/issues/164) holds the explicit
  contract, evidence, capabilities and resource obligations of a runtime
  foreign provider.
- [#171](https://github.com/MGYamada/Qleisli/issues/171) tracks the official
  registry, package and native installation checks and the supported-host
  extraction checks.
- [#255](https://github.com/MGYamada/Qleisli/issues/255) tracks the edition
  binding of native acceptance, alongside
  [#137](https://github.com/MGYamada/Qleisli/issues/137). The QLV3 and helper
  migration and the authorized qargo minimum landed under it.
- [#230](https://github.com/MGYamada/Qleisli/issues/230) defines the three
  release domains. [#231](https://github.com/MGYamada/Qleisli/issues/231)
  defines the release and compatibility metadata. The analysis protocol work
  in [#106](https://github.com/MGYamada/Qleisli/issues/106) and tool integration
  in [#107](https://github.com/MGYamada/Qleisli/issues/107) have their own
  interface versions. [#615](https://github.com/MGYamada/Qleisli/issues/615)
  records the linter naming decision.
- The qargo contract that this chapter links is the beta development contract
  of that tool, pinned to one commit.
- [#700](https://github.com/MGYamada/Qleisli/issues/700) adopts the aligned
  product versions from v0.3.1 through v0.4.4, independent versions from
  v0.4.5, and the recorded `R_infty` wire profiles of a pairing.
  [#1040](https://github.com/MGYamada/Qleisli/issues/1040) governs the
  transition to independent versions. The phase-numerator widening and its
  compatibility refusals come from
  [#823](https://github.com/MGYamada/Qleisli/issues/823).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
