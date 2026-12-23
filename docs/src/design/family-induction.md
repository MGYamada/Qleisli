# Induction for size-indexed programs

A check of `flip_all[3]` concerns three wires. A proof of
`∀ n, FlipMeaning s n (flipAll n)` covers every natural width, including
zero. The [Lean experiment](https://github.com/MGYamada/Qleisli/tree/main/experimental/family-induction)
checks that theorem on Lean's existing Raw representation. It also asks
whether a particular emitted Raw program is exactly the claimed instance.

## What the proof needs

| Property | Evidence |
| --- | --- |
| Structure | Derive types, ownership transitions, ordered widths and effects from the program. Preserve the owner and its type at width zero. No family annotation is needed. |
| Isometry or unitarity | Derive the applicable law from the primitive actions and composition, without a family annotation. A unitary law alone grants no inverse or controlled access. |
| Exact meaning | State an independent meaning for the family, including phase and coordinate order. Supply a fold invariant as well. For observation, keep the unnormalized outcome maps, hidden histories and action on external references. |

The spelling of family meanings and invariants is future design work.
Rust or search may propose a base, a step and rewrites. Lean checks the
evidence. An old success receipt has no role in either proof rule.

## Two rules from source control flow

[FamilyInduction.lean](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/FamilyInduction.lean)
uses the following statement shapes. Here `P` and `I` are predicates on
natural numbers, and `Post` is the requested conclusion.

```text
recursion
  P 0
  ∀ n, P n → P (n + 1)
  ─────────────────────
  ∀ n, P n

fold
  a ≤ b
  I a
  ∀ k, a ≤ k → k < b → I k → I (k + 1)
  I b → Post
  ─────────────────────────────────────
  Post
```

For a static zero test with a recursive call at the predecessor, use the
zero arm once. Check the successor body with a symbolic predecessor and
only the property of its result. The step must work for every child
satisfying that property. It cannot inspect a precomputed answer for
one size.

For `qfor static k in a..b carry c = initial`, the invariant concerns
the carry before iteration `k`. The initializer establishes `I a`.
Each checked body application advances the index by one. At `a = b`
the initial carry is returned unchanged, with no body application. Static
checks on the written body apply. At `b < a`, this rule cannot
produce `I b`. Its executable model returns `none` for inapplicability.
Any separate case must follow the
[existing range rules](../reference/static-language.md#static-branches-folds-and-termination).

An operation parameter is interpreted relative to its supplied meaning
`U`. For `power(U, 2^e)`, the base is `U`. The successor composes the
predecessor with itself. The lemma `squarePower_meaning` proves this
equation for every exponent. It makes no change to production unrolling.

## Two exact Raw families

The [source](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/programs/main.qli)
uses ordinary recursion and a quantum fold. The proofs interpret the
original operations with `RawTrace.run`, including the final permutation.
Their amplitude equations use a commutative ring, a Hadamard factor
`h` with `2 h² = 1`, and an eighth root `t` with `t⁴ = −1`. The intended
values are `1/√2` and `exp(iπ/4)`. The proof needs only those equations.
It compares amplitudes before any phase quotient.

* `init_zero[n]` starts with `empty()`. The two base instructions
  create an owner and lift it to `Bits<0>`. The concrete zero-width
  effect is Unitary under the declared Isometry bound. Each step
  prepares one zero and inserts it at position zero, so the output wire
  list reverses allocation order. The sole input coefficient survives
  exactly at the all-zero label. Every other coefficient vanishes.
* `flip_all[n]` extracts bit `k`, applies `std::gate::x` and puts the
  result back at `k`. After `k` steps the same ordered register contains
  the complement of the low `k` input bits, with all higher bits and
  amplitudes preserved. The local proof evaluates the emitted
  `H T T T T H` sequence, obtaining X with coefficient +1. The final
  permutation on basis labels is an involution. The amplitude argument
  is arbitrary, so the equation applies at each reference label without
  a product-state premise.

## Check a concrete substitution

For a family `F : Nat → A` with decidable artifact equality,
`IsInstance artifact F n` means `artifact = F n`. The transfer lemma
applies the checked property at that index. Here the test reads the
single pure root, rejects extra programs, evidence, source rows or
classical data and compares the full Raw program and root interface.
For example, replacing `Bits<1>` with `Bit` preserves the width but
breaks the binding.

Run `bash experimental/family-induction/run.sh target/debug/qleisli` with
the matching CLI and built Lean kernel. The test checks the ordinary
source and verifies freshly emitted proposals at widths 0 through 3.
It also calls `Raw.inspect` with independently specified exact matrices.
CI checks the same bytes in two jobs. The CLI job compares each fresh
proposal byte for byte with its versioned input. The proof job reads
that input and checks the substitution and matrix.

For width two the complement sends labels 0, 1, 2, 3 to 3, 2, 1, 0.
Changing a put position can permute those outputs. On the all-zero
state a wrong position can leave the matrix unchanged, so the experiment
also rejects that mutation by literal binding. Replacing T by −T preserves
all probabilities while failing the exact matrix test. Other controls
remove the base, assert a false invariant, change metadata and exhaust
the bounded checker after a successful instance comparison.

## Status and limits

The family theorems cover the Raw programs at every width under the
scalar equations above. The closed examples test the source and decoded
data at four widths. They prove no parser, source-to-Raw or native-runtime
correspondence. Checking an instance in time linear in artifact size is a
design target. The experiment gives no performance bound.

The [single production verifier](../reference/production-boundary.md)
checks each closed request. Neither a proof in this experiment nor a positive
instance comparison issues an accepted handle, waives a limit or replaces a
fresh check. The experiment introduces no source syntax.

## History

[Issue #750](https://github.com/MGYamada/Qleisli/issues/750) fixes this
proof style for the v0.3.x representation.

[Generic symbolic rewrites](https://github.com/MGYamada/Qleisli/issues/282)
will need checked steps against independent meanings.
[Core IR](https://github.com/MGYamada/Qleisli/issues/382) owns the
canonical typed subject. [Production symbolic verification](https://github.com/MGYamada/Qleisli/issues/624)
must connect its handler to that subject and the resolved dependency root,
through [the single entry](https://github.com/MGYamada/Qleisli/issues/622).
The experiment leaves these obligations and
[Soundness](https://github.com/MGYamada/Qleisli/issues/202) open.
Induction is one technique for an appropriate index.
[Constructive QDTS](https://github.com/MGYamada/Qleisli/issues/783) does
not require all indices to be inductive or every proof to use induction.
