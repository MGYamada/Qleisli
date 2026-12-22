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

## Repeated distance-3 syndrome extraction

The round count `r` indexes this family. The observing example
`surface_code_d3[r]` carries nine data qubits, eight bits for the latest
syndrome and one consistency bit. Each check prepares, measures and
consumes a fresh ancilla. The proof allows the
data to be entangled with an arbitrary external reference `E`. It assumes
ideal gates without intervening noise or feedback. It covers neither
decoding nor fault tolerance.

Number the data axes in row-major order from `q0` to `q8`. Read each
positive Pauli string left to right in that order. A zero outcome
denotes eigenvalue +1. The
[reference fixture](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfaceFixture.lean)
lists the operators independently of the gate schedule.

| Syndrome bit | Generator | Syndrome bit | Generator |
| --- | --- | --- | --- |
| 0 | `XXIXXIIII` | 4 | `IZZIZZIII` |
| 1 | `IIIIXXIXX` | 5 | `IIIZZIZZI` |
| 2 | `IXXIIIIII` | 6 | `ZIIZIIIII` |
| 3 | `IIIIIIXXI` | 7 | `IIIIIZIIZ` |

### One round

For an X check, prepare the ancilla in zero, apply H, use the ancilla
as control for a CNOT to each listed data axis, apply H again and read
in Z. For a Z check, each data axis controls a CNOT targeting the
fresh zero ancilla. Read it directly in Z. Thus each local circuit
has two or four data qubits and one ancilla. Each leaves the rest of
the joint system untouched.

[The local proof](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfaceCircuit.lean)
interprets the ordered Raw gates on coefficients of the form
`u + w/√2`. Multiplication by `1/√2` sends `(u,w)` to `(w/2,u)`.
Both coordinates survive until the proof that `w = 0` at readout.
The Kraus operator for bit `b` is `Q(i,b) = (I + (−1)^b Sᵢ)/2`.
The proof works over any field of characteristic zero. Its normalized
amplitude equation uses the Hadamard coefficient with square `1/2`.

[Composition](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfaceSpace.lean)
uses those same nine data axes for all eight checks. The generators
square to identity and commute by their even X/Z overlap. Their
projectors are real and symmetric. For syndrome `s`, the product
`Pₛ = Q(7,s[7]) ⋯ Q(0,s[0])` satisfies `Pₛ² = Pₛ` and `PₛPₜ = 0`
for `s ≠ t`. Summing all 256 projectors gives identity.
The unnormalized map is `Φₛ(ρ) = (Pₛ ⊗ I_E) ρ (Pₛ ⊗ I_E)`.

### Repeated rounds and public outcomes

[The invariant](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfaceTime.lean)
indexes each branch by its whole history. At zero rounds, the unchanged
carry is `(input, 00000000, 1)`. The first measurement replaces that
placeholder without comparing it. Applying Z to `q0` of encoded zero gives
`10000000`, with the flag set. Each later iteration compares all
eight bits with the previous word before replacing it. Repetition
preserves the first projected matrix. A changed bit clears the flag
permanently and gives the zero matrix.

[The public instrument](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfacePublic.lean)
sums every private history with the same returned result, keeping
its original weight. At every positive round count, branch `(s, 1)`
has map `Φₛ` and branch `(s, 0)` is zero. On the code space the
result is always `(00000000, 1)` and the joint state is unchanged.

Logical X is `XIIXIIXII` and logical Z is `ZZZIIIIII`.
All three [mutations](https://github.com/MGYamada/Qleisli/blob/main/experimental/family-induction/SurfaceMutations.lean)
preserve the syndrome statistics. Logical X on encoded zero reverses
the logical Z expectation. Logical Z on encoded plus reverses the
logical X expectation. Measuring logical Z on a logical–reference Bell
pair and forgetting the outcome keeps the logical marginal maximally
mixed, yet lowers the expectation of `X̄ ⊗ X_E` from one to zero.

The proof command checks a literal substitution of the Raw gate
schedule, output labels, observing effect and round count under the
fixed carry rule. The checked subject is a loop with a list of
`Raw.UnitaryStep` gates for each ancilla. Changing the result label or
leaving a lone H on the ancilla fails binding even when the gates can
be decoded.

For the separate
[executable trials](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/surface-d3-v035),
run `python3 scripts/run_kernel_tests.py -- cargo test --locked --lib --test qfor surface_d3`.
This exercise caps each local native comparison at six live qubits.
The ten-qubit runs test concrete instances without reconstructing a
dense instrument for the whole patch.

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
