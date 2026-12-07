# QPTL plan for v0.3.2 through v0.3.4

The Qleisli Proof & Tactic Library will give `qleisli debug` a Lean-checked
method for proving exact unitary equivalence. Finish the first
`unitary_equiv` implementation and its proof regressions by v0.3.4. QDB
uses that foundation from v0.3.5.

## Scope and mathematical contract

QPTL is a standalone Lean 4 library with mathlib as its direct dependency.
Start from the existing dagger, tensor and finite matrix laws. Reuse those
laws to prove the circuit identities and compositional rules that the tactic
needs. Use the repository's pinned Lean and mathlib 4.35.0 toolchain.
Use the exact coefficient representations and equality laws justified for
the selected profile. Track broader R∞ bindings with the scalar work.

The tactic proves equality of exact operators on the same ordered basis.
Rules retain complex phase, tensor order and any reference identity in the goal.
For example, prove `H * H = I` on the declared basis and test that a change in
global phase blocks the same proof. For symbolic families, prove
`∀ N : Nat, U N = I` from `U 0 = I` and `U (N + 1) = (H * H) * U N` using
Lean induction and the inductive hypothesis. QDB owns the later mapping from
source `const N: Nat` to the Lean parameter.

## Release sequence

The [ordered finite circuit model](../qptl/README.md#ordered-finite-circuit-equations)
supplies the v0.3.2 equality and counterexample proofs.

| Release | Deliverable | Evidence to record |
| --- | --- | --- |
| v0.3.2 | Select the first finite circuit profile and define its Lean denotation, basis order and coefficient operations. Prove the gate, composition and tensor lemmas for the first examples. | Compile independently stated operator equations on the pinned toolchain. Replay a rectangular or reordered case at the stated type boundary and show an exact phase-mismatch counterexample. |
| v0.3.3 | Implement `unitary_equiv` for the chosen fragment. Construct proofs with audited rewrite rules and exact coefficient normalization. Specify work limits and diagnostics for unsupported goals. | Kernel-check positive identity, composition and tensor examples. Exercise reversed axes, changed phase, unsupported coefficients and exhausted tactic work. |
| v0.3.4 | Finish symbolic natural-number induction and the QDB handoff. Document the supported terms, exact proposition and dependencies, proof diagnostics and replay procedure. | Kernel-check the arbitrary-`N` Hadamard family and reject a mutated recurrence or goal. Run `lake build`, `lake test` and the QPTL audit. Replay one fixed obligation from a fresh pinned proof environment. |

## Handoff to QDB

Supply a small versioned set of example propositions, the permitted tactic
entry points and a compatibility record for the proof environment. QDB binds
the QPTL result to its original proposition, assumptions and subject identity.
The Lean kernel checks each claimed proof. Core checks any evidence offered
for production acceptance through its independent Mathlib-free boundary.

The first tactic and symbolic induction precede scalable compositional
certificates and QFT formalization. QLT's independently computed finite
QFT comparisons can proceed in parallel.

See the [QPTL source baseline](../qptl/README.md),
[prover targets #347](https://github.com/MGYamada/Qleisli/issues/347),
[scalar foundations #339](https://github.com/MGYamada/Qleisli/issues/339)
and [coefficient support #309](https://github.com/MGYamada/Qleisli/issues/309).
The [QDB plan](PLAN.md) starts integration in v0.3.5.
