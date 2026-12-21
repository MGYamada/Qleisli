# Qleisli Proof & Tactic Library

QPTL is a standalone Lean 4 library for categorical quantum mechanics. The
v0.3.0 preview provides a dagger-category interface, composition and tensor
laws for isometries and unitaries, and a finite complex matrix model. Its only
direct package dependency is mathlib. [QPTL scope and milestones](https://github.com/MGYamada/Qleisli/issues/347)

## Build and test

With elan installed, run these commands in `qptl/`. The toolchain and Lake
manifest pin Lean and mathlib to 4.35.0.

```sh
python3 ../scripts/fetch_mathlib.py QPTL QPTL.lean QPTLTests QPTLTests.lean
lake build
lake test
lake env python3 test_audit.py
```

The helper retrieves official prebuilt Mathlib artifacts for the imports
of the library and tests. It checks their Lake targets without rebuilding
them before compiling QPTL.

## API documentation

The separate `docbuild/` workspace pins doc-gen4 to its Lean 4.35.0 release
and uses this checkout of QPTL. Its own lockfile keeps the documentation tools
out of QPTL's library dependencies and the production verifier. Install elan
and a C compiler, then run from `qptl/`:

```sh
bash ../scripts/build_qptl_docs.sh
cd docbuild
python3 -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/doc
```

Open <http://127.0.0.1:8000/QPTL.html>. Serve the generated files over HTTP;
opening them with `file://` prevents some browser features from working.
A fresh docbuild reuses the library's locked packages and prebuilt Mathlib
artifacts. Existing package directories are left in place. The first HTML
generation indexes transitive imports and Lean core. Retain `docbuild/.lake/`
for incremental documentation builds. Set `LEAN_NUM_THREADS` to override the
default of two workers.
Source links preserve the repository's `qptl/` prefix and use the checkout's
Git revision; commit and push source changes before sharing those links.
This local documentation build does not publish a website or run in the
ordinary library/proof CI.

When deliberately updating doc-gen4, keep its release aligned with QPTL's
Lean toolchain, update its pinned revision, and regenerate only this workspace's
lockfile with `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4` from
`docbuild/`. Review the lockfile and leave the parent package pins unchanged.
See the [doc-gen4 setup guide](https://github.com/leanprover/doc-gen4/blob/v4.35.0/README.md).

## Prove a composition

```lean
import QPTL

open CategoryTheory QPTL

example {C : Type*} [Category C] [DaggerCategory C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (hf : IsIsometry f) (hg : IsUnitary g) :
    IsIsometry (f ≫ g) := by
  qptl
```

Here `f ≫ g` applies `f` first. In the column-matrix model its value is
`G * F`, and taking the dagger gives the conjugate transpose. Isometry requires
the Gram equation on the input. Unitarity also requires the equation on the
output. The `qptl` tactic uses local hypotheses and structural rules for these
properties. Lean checks the resulting proof.

## Ordered finite circuit equations

The [initial circuit model](QPTL/OrderedCircuit.lean) denotes identity, H, X and
Z, sequential composition, and tensor as exact complex matrices. Rows are
outputs and columns are inputs. A tensor coordinate is the pair of written
low and high coordinates. Its proof model retains Unit and both axes.
Composition is associative, and tensor respects componentwise composition.
The theorem `hadamard_squared` proves exact equality with identity.
The [regressions](QPTLTests/OrderedCircuit.lean) also prove that X; Z; X; Z
differs from identity and that applying X on different axes gives different
operators.

The [`unitary_equiv` tactic](QPTL/UnitaryEquiv.lean) normalizes an equation
of two `denote` terms on the same ordered basis. It uses checked rewrite
lemmas for composition, parallel factors, identity and the exact H/X/Z
relations. In particular, interchanging Z and X introduces a minus sign.
Two signs can cancel across a tensor. A single global sign remains visible.

```lean
import QPTL.UnitaryEquiv
open QPTL.OrderedCircuit

example : denote (.seq (.seq .h .x) .h) = denote .z := by
  unitary_equiv
```

`unitary_equiv (128)` lowers the default 4,096 simplifier steps to 128.
A larger limit than 4,096 is rejected. The bound counts simplifier steps,
independently of Lean's other resource limits. An unrelated goal fails at
the equation rule. A residual goal or simplifier limit leaves the equation
unproved. [Regressions](QPTLTests/UnitaryEquiv.lean) exercise reversed axes,
opposite phase, unsupported goals and exhausted work. A proof of this Lean
equation does not connect a source artifact to the proposition.

### Natural families and fixed QDB replay

For one fixed ordered block on basis `b`, supply `U` of type
`Nat → Matrix b.Label b.Label ℂ`, then `base : U 0 = 1` and
`step : ∀ n, U (n + 1) = denote block * U n`. On the goal
`∀ n, U n = 1`, run `unitary_equiv_family base step`. The theorem
`repeat_identity` uses natural induction. Its successor proof substitutes
the inductive hypothesis. The tactic must still prove the block denotes
identity, with the same 4,096-step bound independent of `n`.
`hadamard_family` exposes the one-bit specialization with the explicit
product `(denote .h * denote .h) * U n`. A changed base or goal fails
unification. A noncancelling block leaves an unproved equation.

[The replay tool](replay.py) fixes two ordered one-bit examples in
`qptl.ordered-examples.v1`. The first compares H followed by H with
identity without assumptions. The second proves the family above for
`.seq .h .h`, with parameters in the displayed order. Only the two
specified tactic invocations are used. This is a Lean model handoff to
[QDB](../qdb/QPTL-PLAN.md), without source-to-artifact correspondence
or a production acceptance claim.

In the reviewed checkout, run the build and audit above. Set `REV` to
the full reviewed source commit and choose a new external file for
`RECEIPT`. Run these commands from `qptl/` in the producer checkout and
a second clean checkout of the same revision, respectively.

```sh
python3 replay.py --commit "$REV" --record "$RECEIPT"
# In the second checkout, resolve the pinned dependencies before replay.
python3 ../scripts/fetch_mathlib.py QPTL QPTL.lean QPTLTests QPTLTests.lean
lake build QPTL.UnitaryEquiv
python3 replay.py --commit "$REV" --replay "$RECEIPT"
```

Use the same platform and Lean build. The compatibility record binds the
pinned Lean toolchain, actual Lean version and build, locked Mathlib revision,
manifest digest, source commit, proof sources and compiled module digests.
Both modes run `lake build QPTL` before hashing the compiled modules.
Each reconstructed theorem must report only `propext`, `Classical.choice`
or `Quot.sound` as axioms. This still assumes trusted tools and dependency
caches. The tool checks the
dependency revisions, compares the canonical record byte for byte and tests
eleven substitutions. A mismatch refuses replay even for a provable
alternative. Only locally reconstructed goals and proofs go to Lean.
A matching record alone cannot establish a result.

## Symmetric monoidal coherence

Import `QPTL.Coherence` or the full `QPTL` umbrella. In `QPTL.Coherence`,
`Word L` is a parenthesized tree of labels and units. An `Expr X Y` is a
typed structural isomorphism built from `id`, `comp` (first argument first),
`tensor`, `assoc`, `left`, `right`, `swap` and `inv`. For an assignment
`F : L → C`, `f.eval F` uses the structural isomorphisms of the chosen
Mathlib symmetric monoidal category.

These recursive definitions are marked `noncomputable` to keep Lean's
generated partial runtime helpers out of the audited library. The kernel
still reduces the equations, as the `rfl` computations below illustrate.
This API is intended for proofs and does not provide a native permutation
evaluator.

`X.Pos a` is the type of occurrences of label `a` in `X`. The wiring
`f.perm a` maps input occurrences bijectively to output occurrences of the
same label. Left and right injections track which copy is which, even if
the two subtrees are identical. For example, `swap_ne_id a` distinguishes
the swap of two copies of `a` from their identity.

```lean
import QPTL.Coherence

open CategoryTheory QPTL.Coherence
open QPTL.Coherence.Expr

example {L C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (F : L → C) (X Y : Word L) :
    (swap X Y).inv.eval F = (swap Y X).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro (_ | _) <;> rfl
```

- [`coherence`](QPTL/Coherence/Soundness.lean) proves equality of evaluations
  from equality of wirings for arbitrary target universes. The proof extracts
  one occurrence, moves it to the front on both sides, and recurses on the
  remaining wires. [The extraction square](QPTL/Coherence/Factor.lean) tracks
  both the evaluated map and the residual permutation. Unit-only trees
  contract canonically.
- [`separates` and `universal_iff`](QPTL/Coherence/Separation.lean) give the
  converse for universal equality. The cartesian category of small types
  suffices, with each label interpreted by its source occurrences. A single
  arbitrary target or assignment can identify different wirings.
- [`realize`](QPTL/Coherence/Realization.lean) proves existence of an expression
  for every `Wiring X Y`, without a decidable equality assumption on labels.
  [`FreeHom.wiringEquiv`](QPTL/Coherence/Free.lean) identifies the quotient
  by universal equality with these wirings. The inverse uses classical choice.

The [examples](QPTLTests/Coherence.lean) include the triangle and the
three-wire braid relation. The result concerns structural isomorphisms only.
It makes no claim about arbitrary gates, source lowering or resource semantics.

## Working with encodings and coherent sums

- Use `QPTL.RInfScalar.ofTerms` to supply a canonical sparse exact coefficient.
  For example, this coefficient represents the positive eighth root.

  ```lean
  import QPTL

  def eighthTurn : QPTL.RInfScalar.Scalar :=
    QPTL.RInfScalar.ofTerms [⟨⟨1, 3⟩, ⟨1, 0⟩⟩] (by decide) (by simp)
  ```

  `QPTL.DyadicCyclotomic.scalarAtLevel` interprets a coefficient in the exact
  quotient ring at a common level. `scalarEvaluation_atLevel` identifies its
  image with direct sparse complex evaluation. The coordinate definitions
  mirror the marked block in the production Lean scalar and the repository
  audit compares both copies.

  For matrices whose coefficients may come from different levels,
  `DyadicCyclotomic.scalarInRInfinity` interprets sparse coefficients in the
  unbounded exact ring. Its basis consists of the reduced phases in the
  half-turn interval. Equality in the complex embedding reflects equality
  of the finitely supported dyadic coordinate maps. For canonical scalars,
  it also reflects equality of the stored term lists. The repository audit
  checks the latter result against the production Lean scalar.

- `QPTL.isometry_of_square` transfers isometry from a physical map to its
  logical map along two isometric encodings. Its premise is mathlib's
  `CommSq logical encodeIn encodeOut physical`, an exact equality
  `logical ≫ encodeOut = encodeIn ≫ physical`. The encodings may be rectangular.
- `QPTL.uncompute_square` transports an exact computed-image equation through
  an explicit inverse; `conjugate_square` specializes it to a unitary and its
  dagger. The original clean encodings and complete phase remain in the equation.
  These mathematical laws grant no inverse/control capability or acceptance.
- `CommSq.horiz_comp` pastes successive squares. `QPTL.tensor_square` tensors
  two squares in the stated factor order. Tensoring with the identity transports
  the equality to an untouched reference, including on joint inputs.
- `QPTL.FiniteMatrix.isometry_iff` and `unitary_iff` express the categorical
  conditions as complex matrix equations. `directSum_isometry` proves isometry
  for a finite coherent sum whose summands can have different dimensions.
  `directSum_unitary` composes both unitary equations from the same labels.
- `directSum_intertwines` assembles exact logical-to-physical encoding
  equations for each label. `directSum_action` evaluates one output coordinate
  from the corresponding sector of an arbitrary joint input and retains that
  sector's complex phase.
- `fixedScratch_iff` characterizes exact separation of a designated scratch
  basis state for finite Kraus families. Vanishing unwanted diagonal populations
  on live basis inputs is equivalent to separation for every joint input with
  a reference. The live output basis can include the complete classical outcome
  register. For a trace-preserving family on normalized inputs, the retained
  scratch population is one.
- `scratchMarginal_eq_iff` states the same exact contract using partial traces.
  It equates return of the clean projector for every positive semidefinite
  unit-trace live input with factorization for arbitrary joint inputs. Its
  live factor retains both reference coordinates and all classical outcome
  probabilities.

- `QPTL.FiniteMatrix.det_embedded` and `exact_same_wire_obstruction`
  give a necessary determinant condition for exact same-wire gate products
  on an explicitly reindexed finite basis.

The tests include a rectangular state preparation, a coherent sign change
through a rectangular encoding, and an arbitrary joint input with a reference. [Proof examples](QPTLTests.lean)

The hosted `lean` check runs the build, tests and declaration audit once.
Generating API HTML is a separate local operation.
