<a id="qleisli-ロードマップ"></a>

# Qleisli roadmap

The goal is to write a quantum algorithm once, explain what it should do
independently of the implementation, and check that the program, its
realizations and its resource bounds meet their respective contracts.
The **Qleisli Dependent Type System (QDTS)** connects the interfaces,
semantics and resources of a family as its parameters change.

For what works today, start with the [Book](docs/src/SUMMARY.md),
[standard library](STDLIB.md), [executable corpus](corpus/README.md)
and [installation guide](docs/src/learn/install.md). The [changelog](CHANGELOG.md)
distinguishes development work from releases. The linked issues own the
design decisions, open questions and acceptance criteria. A target version
here conveys no publication date, release approval, new language rule or
proof admission.

## Development by version

| Target | What changes | Principal decisions |
| --- | --- | --- |
| v0.3.x | Exercise bounded programs and their native evidence. Prepare analysis tools and qualify the paired distribution. | [#276](https://github.com/MGYamada/Qleisli/issues/276), [#497](https://github.com/MGYamada/Qleisli/issues/497), [#858](https://github.com/MGYamada/Qleisli/issues/858) |
| v0.4.0 | Use ordinary functions for checked generation, introduce Nat-indexed QIRF and ship `requires { P }` and `ensures { Q }` together. | [#61](https://github.com/MGYamada/Qleisli/issues/61), [#669](https://github.com/MGYamada/Qleisli/issues/669), [#1125](https://github.com/MGYamada/Qleisli/issues/1125), [#744](https://github.com/MGYamada/Qleisli/issues/744), [#884](https://github.com/MGYamada/Qleisli/issues/884) |
| v0.4.1–v0.4.9 | Build one Lean 4 DSL for classical computation and proofs. Qualify Lean interoperability on a parallel schedule. | [#1094](https://github.com/MGYamada/Qleisli/issues/1094), [#1017](https://github.com/MGYamada/Qleisli/issues/1017) |
| v0.5.0 | Extend QDTS to every classical index type, check dependent specifications and establish supported-profile Core Soundness and symbolic verification. | [#1124](https://github.com/MGYamada/Qleisli/issues/1124), [#1113](https://github.com/MGYamada/Qleisli/issues/1113), [#1060](https://github.com/MGYamada/Qleisli/issues/1060), [#202](https://github.com/MGYamada/Qleisli/issues/202), [#624](https://github.com/MGYamada/Qleisli/issues/624) |
| v0.6.0–v0.9.x | Develop dependent interfaces, semantic proofs and resource proofs toward a reviewed general calculus. | [#783](https://github.com/MGYamada/Qleisli/issues/783), [#356](https://github.com/MGYamada/Qleisli/issues/356) |
| v1.0.0 | Rebuild the compiler from the normative design. Demonstrate constructive QDTS, six algorithms, proof-carrying linking and late specialization. | [#286](https://github.com/MGYamada/Qleisli/issues/286), [#908](https://github.com/MGYamada/Qleisli/issues/908), [#1134](https://github.com/MGYamada/Qleisli/issues/1134), [#1133](https://github.com/MGYamada/Qleisli/issues/1133), [#1146](https://github.com/MGYamada/Qleisli/issues/1146) |
| v1+ | Investigate wider scalar and realization profiles, adaptive applications and quantum systems software. | [#310](https://github.com/MGYamada/Qleisli/issues/310), [#313](https://github.com/MGYamada/Qleisli/issues/313), [#1135](https://github.com/MGYamada/Qleisli/issues/1135), [#1138](https://github.com/MGYamada/Qleisli/issues/1138) |

## The v0.3.x starting point

<a id="3-qli-フロントエンド"></a>
<a id="4-参照実行系"></a>

Rust prepares source, candidate IR and evidence. A **single native Lean
verifier** decides production acceptance for the supported profiles.
Missing, failed or incompatible verification stops the request. The same
boundary applies to bundled, user-written and generated programs. Small
ideal simulations and independent reference calculations can expose bugs.
For example, the [Bernstein–Vazirani family](corpus/sized/katas_bernstein_vazirani/README.md)
tests a coherent query and ordered readout across register sizes. A
successful run only exercises its selected instance.

The [v0.3.0 manifest migration](https://github.com/MGYamada/Qleisli/issues/349)
established `Qlirgo.toml`. v0.3.1 is the final crates.io release of the
`qleisli` CLI. Keep the [v0.3.2 candidate review](release/v0.3.2-requirements-review.md)
and its evidence specific to that candidate. For v0.3.3, [#858](https://github.com/MGYamada/Qleisli/issues/858) and [#497](https://github.com/MGYamada/Qleisli/issues/497)
require full validation on the exact candidate, a paired CLI and matching
native checker, and qualification of the signed, notarized and stapled
macOS installer on both Apple Silicon and Intel. After separate authorization to expose the
qualified GitHub Releases assets, verify public downloads, offline first
use and the actual published companion pair before promotion. The support
library, qlirgo and qleisliup retain their distinct crates.io routes.

### Analysis and debugging

The [analysis suite](docs/src/reference/packages-and-artifacts.md#observation-tools)
uses shared subject identities and explicit profiles ([#105](https://github.com/MGYamada/Qleisli/issues/105), [#106](https://github.com/MGYamada/Qleisli/issues/106)).
[QLT](qlt/PLAN.md) tests behavior ([#50](https://github.com/MGYamada/Qleisli/issues/50)), [QDB](qdb/PLAN.md) investigates
mathematical obligations and counterexamples ([#51](https://github.com/MGYamada/Qleisli/issues/51)), and [QCP](qcp/PLAN.md)
reports circuit resources ([#103](https://github.com/MGYamada/Qleisli/issues/103)). [QPTL](qptl/README.md) supplies reusable
Lean mathematics and tactics. None of these tools can grant admission.

The v0.3.2 prototypes use a selected finite source subject. Plans extend
from bounded CLI work in v0.3.3 to a QDB proof obligation and QLT's
closed-program numerical bridge in v0.3.5 ([#442](https://github.com/MGYamada/Qleisli/issues/442)), then an
[exact QFT2 exercise](qlt/PLAN.md#exact-qft2-cross-tool-qualification)
across all three tools in v0.3.9. v0.4.0 targets public analysis contracts,
qlirgo integration ([#107](https://github.com/MGYamada/Qleisli/issues/107)) and requalification against the canonical Core.

**QDB-5 is a v0.4.0 release gate** ([#51](https://github.com/MGYamada/Qleisli/issues/51), [#61](https://github.com/MGYamada/Qleisli/issues/61)). Start from an independently
established failure of a specification, law or access requirement. Freeze
the requirement and context, propose bounded changes to the implementation,
and independently recheck the repaired program against all original
obligations. Qualify deterministic offline search and replay on pinned
positive and negative cases with the candidate tools. An inconclusive proof
attempt cannot trigger a claim that a law is false. Optional model
suggestions carry no authority.

## What the theorems must establish

<a id="採用したリリース到達条件2026-09-27"></a>

The [Constitution](CONSTITUTION.md) fixes three permanent obligations.
[Governance](GOVERNANCE.md) reserves binding interpretation and adequacy
decisions to the human Constitution Guardian Office. The
[adoption records](governance/README.md), [guarantee ledger](governance/guarantees.json)
and [authority hierarchy](docs/src/reference/authority.md) govern their
scope. The [two admitted QS guarantees](docs/src/design/initial-guarantees.md)
cover ownership and classical scope of the original selected root under
ordinary QLV1 validity checking, with or without an optional request. The
[broader obligations](docs/src/design/initial-interpretations.md) remain
pending. EXACT-2026-01 applies across all three. It preserves exact
contracts, including phase, throughout the claimed scope.

* **Qleisli Soundness (QS-2026-01).** The internal type-level theorem
  relates a checked Core to its independently defined typing, ownership,
  effect and semantic obligations. The implementation proof must show that
  the actual Core checker establishes those premises. An external
  functional claim also needs the independently supplied specification
  bound to that same implementation ([#202](https://github.com/MGYamada/Qleisli/issues/202)).
* **Physical Realizability (PR-2026-01).** The internal theorem goes
  forward from a checked, admitted typed realization witness to a proof
  that it realizes the **identical accepted Core** under its mathematical
  target profile. Preserve ordered ports, outcomes, phase, gates, clean
  and dirty workspace and the stated premises ([#281](https://github.com/MGYamada/Qleisli/issues/281), [#306](https://github.com/MGYamada/Qleisli/issues/306), [#1079](https://github.com/MGYamada/Qleisli/issues/1079)).
  Certification of an emitted or executable artifact additionally requires
  a checked bridge from the exact circuit or bytes to that realization.
  Transport and execution on an actual device need their own evidence.
  Constructing a dilation or proving synthesis completeness for a gate set
  is a separate, profile-specific mathematical problem.
* **Resource Safety (RS-2026-01).** Establish quantitative bounds under
  explicit measures and target assumptions for every permitted path.
  Count live workspace even if restored. Composition, lowering, optimization
  and emission must preserve or independently justify replacement bounds
  for the resulting artifact. Families need justified bound functions.
  Ownership checks, checker timeouts and sampled costs prove no such bound
  ([#280](https://github.com/MGYamada/Qleisli/issues/280)).

The [trust boundary](TRUSTBOUNDARY.md) and [constitutional CI](CONSTITUTIONALCI.md)
apply throughout. v0.4.0 prepares the independent Lean 4 constitutional
environment ([#677](https://github.com/MGYamada/Qleisli/issues/677)). The planned statement capsule ([#306](https://github.com/MGYamada/Qleisli/issues/306)) keeps the
mathematical judgments meaningful independently of compiler, checker and
proof code. Under [#1079](https://github.com/MGYamada/Qleisli/issues/1079), the implementation and refinement proofs for all
three theorems in `lean-constitutional/` depend directly on the minimal
authoritative production `lean-core` among Qleisli implementation packages.
The Source Evidence Checker (SEC), interop and user proof authoring stay
outside that trusted core. Correctness of SEC and interop is outside the
premises and conclusions of internal QS and PR. Mandatory source evidence
still applies ([#627](https://github.com/MGYamada/Qleisli/issues/627), [#636](https://github.com/MGYamada/Qleisli/issues/636)). A failed source check cannot fall back to a
Core-only claim.

The type-level formulations are design targets subject to Guardian review.
Keep the v0.5.0 supported QS milestone and the separate v1 realization and
quantitative resource obligations. A theorem about an abstract model
alone cannot discharge the actual implementation obligations.

## v0.4.0 · One language for programs and generation

<a id="1-言語仕様"></a>
<a id="2-型付き-ir"></a>

### First implementation priority

Start [M3](https://github.com/MGYamada/Qleisli/issues/382) with the
[mixed register and phase case](docs/src/design/qleisli-v0.4.md#one-program-across-commands).
Fix its expected result before changing the compiler. After the necessary
IR and transport work, use one source-to-Core producer for the existing
language across commands ([#625](https://github.com/MGYamada/Qleisli/issues/625)).
Keep every previously working case and require the combined operation
to work in `R_infty`. Then retire the public `--ir-profile` selector while
preserving `--paradigm` ([#1435](https://github.com/MGYamada/Qleisli/issues/1435)).

Land this shared path before switching the default ownership rules
([#1374](https://github.com/MGYamada/Qleisli/issues/1374)) or migrating
public names ([#405](https://github.com/MGYamada/Qleisli/issues/405)).
Rerun the same checks on the migrated sources. Full M3 also covers the
new language features and their independent evidence.

For M3, replace fixed register cutoffs with
[work and memory budgets](docs/src/design/qleisli-v0.4.md#work-and-memory-budgets)
([#1439](https://github.com/MGYamada/Qleisli/issues/1439)). Check wide
transfers structurally and version the Raw port encoding. Compare full
readouts across commands under equal budgets. Count a capacity refusal
against a successful peer at the same stage as a mismatch. Keep
simulator memory settings independent of source checking.

Apply one rule across v0.4.0. A program's finite size alone cannot
justify refusal. Assess the work and memory needed for construction,
verification and execution at each stage
([#94](https://github.com/MGYamada/Qleisli/issues/94)).
Share [source checks](docs/src/design/qleisli-v0.4.md#source-structure-and-specialization)
across commands ([#1442](https://github.com/MGYamada/Qleisli/issues/1442)).
Keep bounded CLI defaults. In v0.4.0 the explicit `--legacy-source-limits`
flag and compatibility APIs omit only the old byte ceilings. Apply
finite work and memory budgets from loading through verification on
every route ([#273](https://github.com/MGYamada/Qleisli/issues/273)).
Keep a checked repetition compact until expansion is required
([#749](https://github.com/MGYamada/Qleisli/issues/749)).
Test recursive preparation with clean uncomputation
([#358](https://github.com/MGYamada/Qleisli/issues/358)).

Charge [QLT suites](docs/src/design/qleisli-v0.4.md#qlt-suite-accounting)
for measured work across files, including failed and interrupted calls
([#442](https://github.com/MGYamada/Qleisli/issues/442), [#1443](https://github.com/MGYamada/Qleisli/issues/1443)).
Enforce the smaller of the call limit and the suite balance. Release
unused reservations on every exit and stop on unknown usage. Compare
the same refusal in text, JSON and `--work`.

### One definition, three uses

[#669](https://github.com/MGYamada/Qleisli/issues/669) and [#1125](https://github.com/MGYamada/Qleisli/issues/1125) precede the joint proof and computation work. Retire
`classical fn` in favor of ordinary `fn`. Use one inventory of permitted
operations, one set of typing and evaluation rules, and check eligibility
for each use on the actual resolved definition and its dependencies.
For example, the same parity function can compute a static value, run on
ordinary inputs or specify a finite basis map.

| Use | What must be checked |
| --- | --- |
| Type computation and generation | Static inputs, authorized reduction, purity and constructive totality, including cleanup. |
| Runtime | Executable representation, declared effects, ownership, loans and cleanup on each exit. |
| Basis synthesis | A pure total map on an ordered finite interface, checked synthesis correspondence, and any required reversibility, access, phase and workspace evidence. |

Ordinary classical functions construct program descriptions. Quantum
functions define executable algorithms. Staging uses the same language ([#60](https://github.com/MGYamada/Qleisli/issues/60), [#61](https://github.com/MGYamada/Qleisli/issues/61)).
Higher-order functions and checked access replace public `Op`, dedicated
`Meaning`, `impl` and `qimpl` ([#328](https://github.com/MGYamada/Qleisli/issues/328), [#338](https://github.com/MGYamada/Qleisli/issues/338), [#838](https://github.com/MGYamada/Qleisli/issues/838)). A mathematical law
about a provider does not supply an executable inverse or controlled
implementation. The qrate's `Qlirgo.toml` names one hand-written public
interface file versioned with that qrate ([#671](https://github.com/MGYamada/Qleisli/issues/671), [#672](https://github.com/MGYamada/Qleisli/issues/672)). Check declared
effects and capabilities against the selected providers.

Reuse a [static callable](docs/src/design/qleisli-v0.4.md#callables)
by value when it resolves statically, captures nothing, makes no oracle
queries even through callees and erases before first-order Core. Evaluate
its producer once. Check ownership, access and resource costs at every
use. Only the eleven unrestricted primitives have runtime `Copy`.

[Integer comparisons](docs/src/design/qleisli-v0.4.md#integer-comparisons)
on two values of the same resolved integer type return a reusable `Bool`
in all three uses ([#604](https://github.com/MGYamada/Qleisli/issues/604), [#1431](https://github.com/MGYamada/Qleisli/issues/1431)).
For `x > 0`, range-check `0` at the type of `x`. The comparison copies
`x: U32` and moves `x: U<32>`. Equality on two `Bit<1>` values still
returns `Bit<1>`. In a contract the integer relation forms a QDTS
proposition about the tested values without consuming them.

Migrate the [phase estimation examples](examples/operation_algorithms/estimation.qli)
by passing the same function to `controlled` and `power`. When a public
function needs control of a supplied operation, write
[`requires { IsControllable(f) }`](docs/src/design/qleisli-v0.4.md#control-and-repetition).
This is the only v0.4.0 capability premise. At specialization check
the selected executable control, ordered ports, identity arm and
relative phase. Derive controlled powers only through checked rules.

Use explicit const generics such as `<const N: Nat, const m: Nat>` in the
proposed source notation ([#396](https://github.com/MGYamada/Qleisli/issues/396)). Each member of a Nat-indexed
QIRF family is a typed program over the canonical first-order Core IR
([#382](https://github.com/MGYamada/Qleisli/issues/382), [#884](https://github.com/MGYamada/Qleisli/issues/884), [#888](https://github.com/MGYamada/Qleisli/issues/888)). The legacy Raw and QIRF compatibility formats stay
behind untrusted adapters ([#625](https://github.com/MGYamada/Qleisli/issues/625)). Building the structure for a large
width, admitting one closed instance and proving a family theorem
answer three different questions ([#751](https://github.com/MGYamada/Qleisli/issues/751)). Checked structural induction
can establish a supported family claim. General production symbolic
acceptance has a later milestone.

For [exact dyadic phases](docs/src/design/qleisli-v0.4.md#phase-precision-and-budgets),
replace fixed exponent cutoffs with explicit work and storage budgets
([#836](https://github.com/MGYamada/Qleisli/issues/836)). Require a
sixteenth-turn `apply_contract` check with sparse R∞ coefficients.
Keep the R₃ rule that the reduced denominator divides eight.

The adopted v0.4.0 runtime forms are classical `loop` and `while`, quantum
`qloop` and classically guarded `qwhile`. Only the two quantum loops admit
`qbreak`, which transfers the complete ordered carry to the result ([#885](https://github.com/MGYamada/Qleisli/issues/885),
[#980](https://github.com/MGYamada/Qleisli/issues/980)). A partial channel can lose probability mass to nontermination.
Trace preservation needs a termination argument ([#344](https://github.com/MGYamada/Qleisli/issues/344)). A coherent guard
and runtime `qfor` lie outside v0.4.0.

Keep `qfor static` for finite generation, including the required
`carry mut` binding for mutable carry ([#870](https://github.com/MGYamada/Qleisli/issues/870)). The `oracle fn` decision
([#1208](https://github.com/MGYamada/Qleisli/issues/1208)) marks a checked classical body for type-level query counting.
For [static iteration](docs/src/design/qleisli-v0.4.md#oracle-calls-and-exact-query-counts),
sum per-oracle counts across iterations using the selected static arms.
Multiply by the trip count only when every iteration has the same count
vector. A closed sum `0 + 1 + 2 = 3` fits. A general `N(N−1)/2` falls
outside the admitted natural polynomials built with `+` and `*`.
The four runtime loops reject oracle uses, including through calls.
After static specialization, a classical call needs `P(a)` at the
actual input. Both [standard lifts](docs/src/design/qleisli-v0.4.md#preconditions-for-a-coherent-lift),
`bit_oracle` and `phase_oracle`, need `∀ a : A, P(a)` over the full
declared basis, including initial borrowed values. A promise about a
particular prepared state cannot restrict that domain.

For the v0.4.0 terminology in [#341](https://github.com/MGYamada/Qleisli/issues/341), a `contract` can describe a
classical result. A `qontract` can require an exact relation on the
quantum program. For example, `Z` and `−Z` induce the same channel, but
they differ as operators. An equality of instruments cannot supply the
phase-sensitive equality needed to substitute one controlled operation
for another.

Keep the [cross-qrate checks](docs/src/design/qleisli-v0.4.md#required-checks)
separate. Without an exact identity promise, `I` and `−I` pass the same
channel check. Reject stale control evidence and distinguish fresh
controls by X-basis readout. An exact identity promise rules out `−I`
even without control ([#728](https://github.com/MGYamada/Qleisli/issues/728)).
For the explicit bit flip, test application, adjoint and public control
access independently, including a controlled square with the correct
exported evidence ([#745](https://github.com/MGYamada/Qleisli/issues/745)).

The [v0.4.0 cleanup experiment](docs/src/design/qleisli-v0.4.md#qlt-qdb-and-qcp)
offers verified edits only on explicit `qleisli think uncompute` requests
([#746](https://github.com/MGYamada/Qleisli/issues/746), [#496](https://github.com/MGYamada/Qleisli/issues/496)).
Recheck the edited source normally. Ordinary compilation inserts no
cleanup and makes no model call. Model availability is independent of
QDB-5 and release qualification.

### Function contracts

v0.4.0 introduces both [braced clauses](docs/src/design/qleisli-v0.4.md#function-contracts).
Callers establish each `requires { P }`. The implementation must prove
each `ensures { Q }` under those premises. Retire the proposed `spec`
declaration without an alias.

Form each clause as a [typed QDTS proposition](docs/src/design/qleisli-v0.4.md#clauses-as-qdts-propositions).
Keep the statement, its scope and the selected subject through
specialization and Core lowering. Preserve these examples in
[#1103](https://github.com/MGYamada/Qleisli/issues/1103) for comparison
with direct elaboration in v0.5.0.

v0.4.0 allows input-dependent assertions such as `ensures { result == x }`.
Use [static `Nat` comparisons and finite classical terms](docs/src/design/qleisli-v0.4.md#which-propositions-can-be-written).
Admit equality and disequality where supported, ordering on ordered types
and supported total, pure `std` operations with the program's arithmetic.
Repeated clauses express conjunction. A property of `result` holds on each
normal return. By itself it gives no guarantee that the computation terminates.

Use the initial ordered [static premise prefix](docs/src/design/qleisli-v0.4.md#static-premises-and-signature-formation)
to form dependent signature types under their domain assumptions
([#604](https://github.com/MGYamada/Qleisli/issues/604),
[#61](https://github.com/MGYamada/Qleisli/issues/61)).
Check that domain at specialization before forming the concrete
interface. Then form and discharge value premises with typed parameters.
Runtime values and later premises cannot repair an ill-formed static
type. Preserve the same source syntax and checked context through Core.

Use [classical branch facts](docs/src/design/qleisli-v0.4.md#using-facts-from-a-classical-branch)
to prove call premises and return predicates. Track the tested value on
each arm. A write needs a proof about the updated value. At a join keep
only facts justified on every continuing path. Coherent branches grant
no classical assumption and both oracle lifts keep the full basis.

Connect [inductive loop obligations](docs/src/design/qleisli-v0.4.md#using-loop-invariants-to-prove-contracts)
to the v0.4.0 external Lean bridge ([#885](https://github.com/MGYamada/Qleisli/issues/885),
[#980](https://github.com/MGYamada/Qleisli/issues/980),
[#332](https://github.com/MGYamada/Qleisli/issues/332)).
Bind initialization, each continuing edge, call premises and every exit
to the actual resolved loop and its live frame. Add no invariant syntax
or extra trust rule. Keep finite-prefix safety, partial correctness,
termination, normalized law and resource/target claims separate.

Check [generic guarantees](docs/src/design/qleisli-v0.4.md#checking-a-generic-guarantee)
at each requested closed specialization for all inputs satisfying the
premises. Only a checked family theorem supports a universal guarantee.
Check each artifact separately. The verifier may inspect the whole
resolved Core, including callees. Importers rely only on checked public
guarantees. Track proof dependencies and reject cyclic justifications.

In [contracts on classical borrows](docs/src/design/qleisli-v0.4.md#values-in-a-contract),
use `x` for a by-value input at entry and `x.now` for a shared referent.
An exclusive parameter needs `x.old` at entry or `x.new` at loan end.
Reject bare `x` for `&mut` and allow `x.new` only in postconditions.
A returned reference can delay the final write-back past the call
([#705](https://github.com/MGYamada/Qleisli/issues/705), [#706](https://github.com/MGYamada/Qleisli/issues/706)).

### What a distribution specification promises

`ensures { law == ... }` requires almost-sure termination of the
declared experiment on each admitted input. Its terminal outcomes,
including failures, must have total mass one before conditioning.
Divergence leaves missing mass. Never renormalize it away. This
guarantee alone implies neither certain success nor finite expected
cost.

Fix the actual quantum provider, its classical experiment and the full
finite outcome interface. In [#744](https://github.com/MGYamada/Qleisli/issues/744) and [#332](https://github.com/MGYamada/Qleisli/issues/332), the independent classical
reference `fn` in `ensures { law == reference::<N, precision>(x) }`
gives a total, uniformly computable family
`S(N,m) : A_N → Distribution<m, B_N>`. At each precision, check that
weights in R∞ are real and nonnegative and sum to exactly one. This
nonnegative cone includes more than rational or dyadic probabilities.
Embed each finite distribution into the real probability simplex of the
mathematical completion `CC = completion(R∞)` ([#886](https://github.com/MGYamada/Qleisli/issues/886)).

The reference needs an independently certified effective Cauchy limit.
For each admitted size, one threshold must work for **every input
satisfying the premises** and every higher precision.
With total variation measured over the entire outcome
law, the required statement is

```text
∀ N, ∃ M(N), ∀ m ≥ M(N), ∀ a : A_N,
  dTV(Obs(f_N, a), embed_m(S(N,m)(a))) ≤ 2^(-m).
```

Omit `N` for a fixed interface. This implies exact agreement with the
limit. Retain a constructive threshold or equivalent modulus wherever
computation uses it. The default exact finite reference is constant in
`m`. Checked constancy and exact pointwise equality give zero error with
`M = 0`. Nonconstant families cover limits beyond R∞. A sample or a single
precision cannot establish the eventual bound. Conditional probabilities
involving division and partial or unbounded computations need their own
hypotheses.

Precision is independent of register width, problem size, algorithmic
failure, synthesis tolerance and device noise. Even identical measurement
distributions can hide a relative phase. Exact coherent denotation,
provider identity, access and workspace obligations remain independent.

### Programs and proof evidence

In the initial qrate layout, `src/*.qli` contains programs and requirements,
and `proofs/*.lean` supplies external Lean evidence. Reconstruct the
proposition from the actual QIRF, provider, dependencies and context.
For v0.4.0 pin `leanprover/lean4:v4.36.0` across Qleisli and QPTL,
with one qualified Lean 4.36.0 build per supported host
([#1423](https://github.com/MGYamada/Qleisli/issues/1423)).
**Official** rechecks the proof with that build. For **Fast** requalify
the matching exporter and `nanoda_bin` against Official in CI on supported
exports ([#332](https://github.com/MGYamada/Qleisli/issues/332), [#470](https://github.com/MGYamada/Qleisli/issues/470)).
Check the same obligation, proof, assumptions and transitive dependencies
on both routes, including executable witnesses. Reject mismatches.
Preserve historical replays. Shared distribution starts in v0.4.1
([#1422](https://github.com/MGYamada/Qleisli/issues/1422)).
Final quantum admission stays with the single production checker.

[#1000](https://github.com/MGYamada/Qleisli/issues/1000) allows approved proof-only classical reasoning, including indirect
`Classical.choice` through mathlib. Reject unauthorized axioms, `sorryAx`,
checker bypasses and noncomputable choices feeding executable data such as
a provider, precision modulus or result. The executable checker stays
mathlib-free. Constitutional proofs retain their own assumptions and
audit policy.

## v0.4.1–v0.4.9 · Two independent workstreams

<a id="long-term-goal-backend-implementation-in-lean-4"></a>
<a id="5-外部バックエンド"></a>

QLP and LLVCM (Low-Level Virtual Classical Machine) are the proof and
computation views of **one Lean 4 DSL** ([#1094](https://github.com/MGYamada/Qleisli/issues/1094)). Programs remain in
`.qli`. The `proofs/*.qlp` frontend elaborates proofs in Lean alongside
reusable `proofs/*.lean` developments. The native `.qli` proof language,
its proof compiler and inline tactics were withdrawn ([#935](https://github.com/MGYamada/Qleisli/issues/935), [#937](https://github.com/MGYamada/Qleisli/issues/937), [#945](https://github.com/MGYamada/Qleisli/issues/945),
[#946](https://github.com/MGYamada/Qleisli/issues/946)). Dependent programming and executable witnesses remain.

The parallel interop plan ([#1017](https://github.com/MGYamada/Qleisli/issues/1017)) scopes a specific migration following
the retirement of the v0.3.x general backend schedule ([#350](https://github.com/MGYamada/Qleisli/issues/350)). A blanket
migration of all producers to Lean has no selected release. Each
translation must bind its proof to its actual inputs and outputs.

| Version | Shared QLP and LLVCM definitions | Independent Lean interop |
| --- | --- | --- |
| v0.4.1 | Pair a classical definition with its proof goal through separate entry points ([#1095](https://github.com/MGYamada/Qleisli/issues/1095)). | Fix profiles, indexed interfaces and reference denotations ([#1018](https://github.com/MGYamada/Qleisli/issues/1018)). |
| v0.4.2 | Generate definitions and bind goals to the actual QIRF family ([#1096](https://github.com/MGYamada/Qleisli/issues/1096)). | Model OpenQASM 3 and check text transport ([#1019](https://github.com/MGYamada/Qleisli/issues/1019)). |
| v0.4.3 | Elaborate terms and tactic proofs together ([#1097](https://github.com/MGYamada/Qleisli/issues/1097)). | Model QIR and check LLVM transport ([#1020](https://github.com/MGYamada/Qleisli/issues/1020)). |
| v0.4.4 | Replay the shared dependency closure and audit executable projections ([#1098](https://github.com/MGYamada/Qleisli/issues/1098)). | Check QIRF ↔ OpenQASM 3 ([#1021](https://github.com/MGYamada/Qleisli/issues/1021)). |
| v0.4.5 | Transfer supported properties to the original source ([#1099](https://github.com/MGYamada/Qleisli/issues/1099)). | Check QIRF ↔ QIR ([#1022](https://github.com/MGYamada/Qleisli/issues/1022)). |
| v0.4.6 | Construct the selected adjoint and prove its laws ([#1100](https://github.com/MGYamada/Qleisli/issues/1100)). | Check standalone OpenQASM 3 ↔ QIR ([#1023](https://github.com/MGYamada/Qleisli/issues/1023)). |
| v0.4.7 | Generate a QFT family and prove its Fourier law ([#1101](https://github.com/MGYamada/Qleisli/issues/1101)). | Lift all six directions to Nat-indexed families ([#1024](https://github.com/MGYamada/Qleisli/issues/1024)). |
| v0.4.8 | Exercise joint builds, invalidation and source diagnostics ([#1102](https://github.com/MGYamada/Qleisli/issues/1102)). | Prove family preservation and three-format coherence with PathSum ([#1025](https://github.com/MGYamada/Qleisli/issues/1025)). |
| v0.4.9 | Qualify both views for QDTS integration ([#1103](https://github.com/MGYamada/Qleisli/issues/1103)). | Qualify the replacement, cut over and retire the covered legacy converters ([#1026](https://github.com/MGYamada/Qleisli/issues/1026)). |

### Following a generator into a theorem

Under Curry–Howard, the computation supplies a definition `f : A` and
the proof supplies `p : P f` about **that definition**. A parity lemma
can refer directly to the classical function above. For a generator of
Fourier circuits, more links are needed. The following notation describes
the proof obligations, independently of source spelling.

1. Check the pure classical generator `G`, its termination and its cost.
   Given an admissible width `n` with proof `h : C n`, evaluate
   `out n h = denote G ⟨n, h⟩ ()`. The proof restricts the index. All
   executable choices stay in data.
2. Establish `bind : ∀ n h, out n h = Φ n h` for the actual lowered QIRF
   family `Φ`, or prove a checked transport between representations.
3. Independently establish `ok : ∀ n h, Accepted (Γ n) (Φ n h)`. The
   context fixes the dependency root, providers, ordered interface,
   ownership, effects, phase, coefficients and workspace. Package
   `F n h = ⟨Φ n h, ok n h⟩` as the verified subject, `VerifiedQIRF`.
4. Prove the Fourier law about `F n h`. A concrete acceptance proof only
   supports its own instance. A source claim additionally needs checked
   correspondence to the original program and a proof that this property
   transfers. Without those links, report only the verified IR theorem.

## v0.5.0 · Dependent programs and supported production verification

### Classical indices and source requirements

[#1124](https://github.com/MGYamada/Qleisli/issues/1124) integrates the definitions qualified by [#1103](https://github.com/MGYamada/Qleisli/issues/1103). LLVCM covers every
classical function, including explicit runtime effects. Every well-formed
classical type `T` can index a family, including abstract types, records
and functions. Both `T` and a value `x : T` can occur in later types.
Formation requires neither enumeration nor decidable equality. Binding
an effectful function does not execute it during conversion. Check predicative
universe levels, substitution, static totality and safe erasure while
preserving linear quantum ownership ([#938](https://github.com/MGYamada/Qleisli/issues/938), [#939](https://github.com/MGYamada/Qleisli/issues/939), [#940](https://github.com/MGYamada/Qleisli/issues/940), [#943](https://github.com/MGYamada/Qleisli/issues/943), [#944](https://github.com/MGYamada/Qleisli/issues/944)).

For a non-Nat example, index a generator by a classical record containing
an ordered register shape and a selected provider. Restrict the domain by
a compatibility condition on the two fields. At each admissible record,
check the generated interface, its link to the actual output and its
independent acceptance. Changing the provider changes the subject even
when the width stays fixed. Replacing only the proof of compatibility
must leave the generated program unchanged.

[#1113](https://github.com/MGYamada/Qleisli/issues/1113) extends both clauses to dependent obligations. The one-way Curry–Howard
interpretation maps a supported requirement to a Lean proposition.
To discharge `requires { IsAdjointable(f) }`, resolve the actual verified reverse
program and access path, then prove the adjoint laws for that pair.
Retain the implementation for execution. An existence proof cannot choose
the reverse program ([#1066](https://github.com/MGYamada/Qleisli/issues/1066)). The shared declaration design ([#1127](https://github.com/MGYamada/Qleisli/issues/1127), [#1132](https://github.com/MGYamada/Qleisli/issues/1132))
uses the same QDTS rules for classical and quantum predicates
([`contract`](https://github.com/MGYamada/Qleisli/issues/1067) and
[`qontract`](https://github.com/MGYamada/Qleisli/issues/1065)).
[`capability`](https://github.com/MGYamada/Qleisli/issues/1068) and
`qapability` declare data fields with trailing `ensures` clauses.
Check each law for the selected data. Express availability as a
proposition about the checked record. Keep the operations needed
for execution. Treat `cost` and `qost` as separate resource models.

Generalize the v0.4.0 control premise without changing its spelling
or meaning. `IsControllable(f)` names the proposition and
`ControlProvider(f)` the selected data ([#1129](https://github.com/MGYamada/Qleisli/issues/1129)).
General source `Prop` syntax remains unscheduled.

[#1060](https://github.com/MGYamada/Qleisli/issues/1060) generalizes the v0.4.0 fragment to dependent QDTS predicates
such as `ensures { R(x, result) }`. It supports quantified properties
in contract contexts, named classical and quantum laws and requirements
on higher-order arguments. Preserve the v0.4.0 rules for static reuse,
branch facts, visibility across qrates and the scope of instance and
family proofs as these obligations grow.
For example, when factorization succeeds, the **actual decoded
list** must contain only primes and multiply back to the input, including
multiplicities. This relation leaves the algorithm and the probabilities
of valid answers open. Success probability, failure behavior and
termination need separate claims. A distribution specification retains
the entire v0.4.x guarantee, including its effective limit and uniform
error bound.

### Required profiles and experiments

The integrated milestones ([#779](https://github.com/MGYamada/Qleisli/issues/779), [#781](https://github.com/MGYamada/Qleisli/issues/781)) distinguish what the compiler
infers, what it can build, and what the independent verifier can prove.

* **Inference.** Both P0 and bounded P1 are required ([#667](https://github.com/MGYamada/Qleisli/issues/667), [#964](https://github.com/MGYamada/Qleisli/issues/964), [#965](https://github.com/MGYamada/Qleisli/issues/965),
  [#966](https://github.com/MGYamada/Qleisli/issues/966)). P0 handles scoped structural unification and direct symbolic
  arguments. P1 adds dependent context, expected results and exact affine
  Nat constraints. Review and check [#943](https://github.com/MGYamada/Qleisli/issues/943)'s conversion profile for total
  static expressions built from literals, scoped variables, successor,
  addition and multiplication by numerals. Compare normalized affine
  forms. Preserve ordered shapes and reject unresolved ambiguity.
* **Cleanup.** The v0.5.0 opt-in experimental qRAII profile constructs
  certified cleanup deterministically. Both P0 and
  bounded P1 are required ([#747](https://github.com/MGYamada/Qleisli/issues/747), [#969](https://github.com/MGYamada/Qleisli/issues/969), [#970](https://github.com/MGYamada/Qleisli/issues/970), [#971](https://github.com/MGYamada/Qleisli/issues/971)). Generate the structural
  adjoint of the compute region. Establish that the actual intervening
  block preserves the clean image and implements the specified live
  action, including phase. Proof-Carrying Quantum Resource Management
  ([#778](https://github.com/MGYamada/Qleisli/issues/778)) tracks ownership, effects, reference-sensitive restoration and
  resource obligations. Modular quantum Hoare logic for all six algorithms
  remains a separate v1 goal ([#975](https://github.com/MGYamada/Qleisli/issues/975)).
* **Iteration.** Runtime `qfor` over classical iterators is a v0.5.0-beta
  design ([#988](https://github.com/MGYamada/Qleisli/issues/988)). Verify `qmap`, `qpartition` and `qfold` ([#415](https://github.com/MGYamada/Qleisli/issues/415)). With
  zero-based even indices, a partition of length `N` returns ordered
  lengths `⌈N/2⌉` and `⌊N/2⌋` symbolically. Check the index maps and
  reassembly, retaining both owners even at zero length.
* **Mathematical notation.** Review the Unicode candidates in [#953](https://github.com/MGYamada/Qleisli/issues/953),
  including [#954](https://github.com/MGYamada/Qleisli/issues/954)–[#963](https://github.com/MGYamada/Qleisli/issues/963) and [#866](https://github.com/MGYamada/Qleisli/issues/866)–[#869](https://github.com/MGYamada/Qleisli/issues/869). A glyph for a binder, sum, type,
  tensor or adjoint needs a defined underlying operation and the same
  checks as its ordinary spelling. Notation review adds no primitive,
  implementation or new proof rule to the minimal calculus.

**The assurance target** is full Core Soundness for the declared supported
production profile, with actual checker refinement and production
symbolic verification ([#202](https://github.com/MGYamada/Qleisli/issues/202), [#624](https://github.com/MGYamada/Qleisli/issues/624)). Check the whole resolved dependency
root first, including ordered uses, providers, specializations and proof
dependencies ([#672](https://github.com/MGYamada/Qleisli/issues/672)). Keep family editing authority separate from access
or ownership of live quantum values. [#1142](https://github.com/MGYamada/Qleisli/issues/1142) targets reproducible assembly
of sealed function families across qrates. Compositional linking and
broader source-to-Core or optimizer correspondence have their own work
([#1134](https://github.com/MGYamada/Qleisli/issues/1134), [#356](https://github.com/MGYamada/Qleisli/issues/356)).

### The external backend

The internal classical VM can manipulate descriptions of quantum
instruments as classical data ([#1064](https://github.com/MGYamada/Qleisli/issues/1064)). **LLVQM** is the independent,
external interop project. [#1116](https://github.com/MGYamada/Qleisli/issues/1116) takes the qualified [#1026](https://github.com/MGYamada/Qleisli/issues/1026) implementation as its
compatibility and preservation baseline. Qleisli assembles accepted IR
into an actual `.llq` artifact and checks the correspondence. The planned
one-command compilation route then asks LLVQM to generate OpenQASM 3 for
a qualified target. LLVQM owns subsequent translation, lowering and
hardware assurance within its explicit profiles. It sits outside the
constitutional trusted core. Check actual artifact identities at the
adapter, and independently admit every imported candidate in Qleisli.
Neither the backend cutover nor typed QS or PR establishes device safety.

## Packages, distribution and participation

* **Through v0.4.4**, align the official Qleisli and qlirgo pair by default
  and qualify the actual combination ([#700](https://github.com/MGYamada/Qleisli/issues/700)).
* **At v0.4.5**, [#1040](https://github.com/MGYamada/Qleisli/issues/1040) and the [#1041](https://github.com/MGYamada/Qleisli/issues/1041) release gate separate qlirgo and
  individually versioned companion qrates from the Qleisli version.
  Keep compiler, matching native checker, bundled standard library, QLT,
  QDB and QCP together. Qualify protocol compatibility, immutable locked
  inputs, offline use and explicit updates. Independently managed qrates
  use GitHub repositories with native Git SHA-256 object format.
* **From v0.5.0**, stabilize packaging ([#53](https://github.com/MGYamada/Qleisli/issues/53)) and develop integrated
  resolution, builds and verified publication in stages ([#1043](https://github.com/MGYamada/Qleisli/issues/1043)). Generate
  the classical effect entries of the public interface from `!{...}`
  clauses ([#1059](https://github.com/MGYamada/Qleisli/issues/1059)). The official x86-64 Windows route is a v0.5.0 release
  gate ([#688](https://github.com/MGYamada/Qleisli/issues/688)). Broader participation requires maintainer governance,
  protected standard-library review and ecosystem validation ([#97](https://github.com/MGYamada/Qleisli/issues/97), [#148](https://github.com/MGYamada/Qleisli/issues/148),
  [#150](https://github.com/MGYamada/Qleisli/issues/150), [#151](https://github.com/MGYamada/Qleisli/issues/151)). Ordinary project maintenance remains separate from
  constitutional authority.

## v0.6.0–v0.9.x · Toward a general constructive calculus

These are directions in [#783](https://github.com/MGYamada/Qleisli/issues/783). The exact calculus and its adequacy still
need review. Each builds on the v0.5.0 index rule.

| Stage | Question for the design |
| --- | --- |
| v0.6.0 · Interfaces | How do dependent data, shapes and checked transport preserve ordered interfaces? |
| v0.7.0 · Semantics | How do specifications compose over provider choices, phase lists and rectangular interfaces? |
| v0.8.0 · Resources | How do recurrences, ownership and cleanup justify bounds that depend on the actual provider? |
| v0.9.x · Specification candidate | Which constructive type formers, eliminators, conversion rules, recursion principles and effects have sufficient metatheory and implementation evidence? |

Broader correspondence for source translation and optimization ([#356](https://github.com/MGYamada/Qleisli/issues/356))
remains separately scoped. The producer's implementation language can
never establish this correspondence by itself.

## v1.0.0 · A compiler rebuilt from the reviewed specification

[#783](https://github.com/MGYamada/Qleisli/issues/783) targets a general-purpose constructive dependent type theory with
linear quantum interfaces. Establish checked formation, substitution,
positivity, termination, conversion, preservation, staging and evidence
binding. Induction is useful where an eliminator exists. A family need
not have an inductive index. The [clean compiler rebuild](https://github.com/MGYamada/Qleisli/issues/286)
must establish actual implementation correspondence. Lean 4 proof
authoring continues in `proofs/*.qlp` and `proofs/*.lean`.

The [six algorithm families](docs/src/imaginary-v1/index.md) exercise
the calculus. They cover prime factorization ([#318](https://github.com/MGYamada/Qleisli/issues/318)), phase estimation
([#319](https://github.com/MGYamada/Qleisli/issues/319)), marked search ([#320](https://github.com/MGYamada/Qleisli/issues/320)), Markov quantization ([#321](https://github.com/MGYamada/Qleisli/issues/321)), quantum singular
value transformation or QSVT ([#322](https://github.com/MGYamada/Qleisli/issues/322)), and amplitude estimation ([#323](https://github.com/MGYamada/Qleisli/issues/323)).
Use certified QIRF transformers, provider-bound evidence and modular
proofs ([#901](https://github.com/MGYamada/Qleisli/issues/901), [#906](https://github.com/MGYamada/Qleisli/issues/906), [#908](https://github.com/MGYamada/Qleisli/issues/908), [#975](https://github.com/MGYamada/Qleisli/issues/975)). Quantum Algorithm Mine ([#929](https://github.com/MGYamada/Qleisli/issues/929)) investigates
discovery by searching for an inhabitant of a requested QIRF type.
Independently check any proposed witness. Generality of the programming
language leaves the executable quantum profiles explicitly bounded.

Three related objectives govern reuse across builds and jobs.

* **qlink** ([#1134](https://github.com/MGYamada/Qleisli/issues/1134)) composes separately built, proof-carrying families
  in Lean while parameters remain open. Check substitutions and interfaces
  and export the linked result with its transitive dependencies.
* **qJIT** ([#1133](https://github.com/MGYamada/Qleisli/issues/1133)) takes a classical runtime result as a static parameter
  of the **next** compilation stage. Specialize the previously proved
  family and check the concrete instance before execution.
* **Quantum ABI stability** ([#1146](https://github.com/MGYamada/Qleisli/issues/1146)) is an independent v1.0.0 release gate.
  With the Lean backend fixed, prove in Lean that compatible compiler
  versions can use earlier supported libraries without rebuilding from
  source, and that compatible library upgrades preserve compiled client
  contracts. Bind the proof to the actual codec, compatibility checker,
  importer and link path. This gate adds no constitutional theorem.

## v1+ · Separate research and architecture

<a id="その先の個別仕様"></a>

**Scalars and realizations.** The v1 QSVT design admits phase tables
written exactly in R∞, including dyadic tables. Exact non-cyclotomic phases such as a
one-third turn belong to the later `CC ≃ ℂ` paradigm ([#310](https://github.com/MGYamada/Qleisli/issues/310), [#313](https://github.com/MGYamada/Qleisli/issues/313)).
Build on the proof-level completion in [#886](https://github.com/MGYamada/Qleisli/issues/886) with constructive precision-indexed
families of exact scalars or QIRFs, ε–δ evidence and uniform precision and
resource bounds ([#1047](https://github.com/MGYamada/Qleisli/issues/1047)). A mathematical limit needs a constructive
witness for computation. `FastFloat32`, `FastFloat64`, `FastComplex32`
and `FastComplex64` require separate finite-precision checks. Certified
approximation cannot satisfy an exact constitutional contract. Review
individual realization profiles and hidden measurement with their own
semantic, workspace and resource evidence ([#159](https://github.com/MGYamada/Qleisli/issues/159), [#283](https://github.com/MGYamada/Qleisli/issues/283)).

**Applications and systems.** Recursive QAOA ([#1135](https://github.com/MGYamada/Qleisli/issues/1135)) would use the
measured correlations from one completed job to specialize the next,
building on qlink and qJIT. The reusable library and systems goals
([#1138](https://github.com/MGYamada/Qleisli/issues/1138), [#1139](https://github.com/MGYamada/Qleisli/issues/1139)) cover quantum memory management, resource scheduling,
runtime feedback and distributed execution. Building quantum operating
systems and fault-tolerant quantum computing infrastructure from scratch
([#1140](https://github.com/MGYamada/Qleisli/issues/1140)) is a longer-term research objective. These projects add no
v1.0.0 release gates.
