import SurfaceMutations

/-! Literal instance binding, public instrument and fold controls.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

/-- Exactly the carry update in the source, comparing one pair of bits at
a time and preserving the previously accumulated flag. -/
def compareBits (n : Nat) : Bool → Word n → Word n → Bool :=
  Nat.rec (motive := fun k => Bool → Word k → Word k → Bool)
    (fun ok _ _ => ok) (fun _ tail ok s t => tail (ok && !(s.1 ^^ t.1)) s.2 t.2) n

theorem compare_agrees (n : Nat) (ok : Bool) (s t : Word n) :
    compareBits n ok s t = (ok && decide (s = t)) := by
  induction n generalizing ok with
  | zero => cases s; cases t; cases ok <;> rfl
  | succ n ih =>
    rcases s with ⟨a,s⟩
    rcases t with ⟨b,t⟩
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, decide_eq_true_eq]
    change compareBits n (ok && !(a ^^ b)) s t = true ↔
      ok = true ∧ @Eq (Word (n+1)) (a,s) (b,t)
    rw [ih, word_eq]
    cases a <;> cases b <;> simp

theorem step_flag {E K : Type} [Field K] (checks : List (List Pulse))
    (h : History) (k : Nat) (c : Carry E K) :
    (step checks h k c).consistent =
      if k = 0 then c.consistent else compareBits 8 c.consistent c.last (h k) := by
  rw [compare_agrees]
  rfl

theorem complete_instrument {E K : Type} [Field K] [IsCharP K 0]
    (v : Ket E K) (x : Joint E) :
    sumWords 8 (fun s => P s (P s v) x) = v x := by
  simp only [P_mul, ↓reduceIte]
  exact P_complete v x

namespace Tests

/-- The closed program has no calls to the family generator. Its checks
are primitive gates with explicit controls, targets and output positions. -/
def single : Artifact :=
  ⟨.observe, 1, [
    ⟨[.gate .h 9, .cnot 9 0, .cnot 9 1, .cnot 9 3, .cnot 9 4, .gate .h 9], 0⟩,
    ⟨[.gate .h 9, .cnot 9 4, .cnot 9 5, .cnot 9 7, .cnot 9 8, .gate .h 9], 1⟩,
    ⟨[.gate .h 9, .cnot 9 1, .cnot 9 2, .gate .h 9], 2⟩,
    ⟨[.gate .h 9, .cnot 9 6, .cnot 9 7, .gate .h 9], 3⟩,
    ⟨[.cnot 1 9, .cnot 2 9, .cnot 4 9, .cnot 5 9], 4⟩,
    ⟨[.cnot 3 9, .cnot 4 9, .cnot 6 9, .cnot 7 9], 5⟩,
    ⟨[.cnot 0 9, .cnot 3 9], 6⟩,
    ⟨[.cnot 5 9, .cnot 8 9], 7⟩]⟩

theorem single_bound : IsInstance single surface_code_d3 1 := by decide

example {E K : Type} [Field K] [IsCharP K 0] (ρ : Matrix E K) :
    interpret single ρ = some (fun s flag => if flag then Phi s ρ else zeroMatrix) :=
  instance_instrument ρ single_bound

example : IsInstance {single with rounds := 0} surface_code_d3 0 := by decide
example : IsInstance {single with rounds := 2} surface_code_d3 2 := by decide
example : ¬ IsInstance single surface_code_d3 3 := by decide
example : ¬ IsInstance {single with effect := .unitary} surface_code_d3 1 := by decide

def replaceLast (c : Check) := {single with checks := single.checks.set 7 c}

-- Wrong coupling, sign convention, output label and missing check.
example : ¬ IsInstance (replaceLast ⟨[.cnot 5 9, .cnot 7 9], 7⟩) surface_code_d3 1 := by decide
example : ¬ IsInstance (replaceLast ⟨[.cnot 5 9, .cnot 8 9, .gate .x 9], 7⟩)
    surface_code_d3 1 := by decide
example : ¬ IsInstance (replaceLast ⟨[.cnot 5 9, .cnot 8 9], 6⟩) surface_code_d3 1 := by decide
example : ¬ IsInstance {single with checks := single.checks.dropLast}
    surface_code_d3 1 := by decide
example : decode (replaceLast ⟨[.cnot 5 9, .cnot 8 9], 6⟩).checks = none := by decide
example : decode (replaceLast ⟨[.cnot 5 9, .cnot 8 9, .gate .x 9], 7⟩).checks = none := by decide

-- A single H is decodable but can leave the radical coefficient nonzero.
-- It is outside the exact substitution and must never reach projection.
def oddH := replaceLast ⟨[.gate .h 9], 7⟩

example : (decode oddH.checks).isSome = true := by decide
example {E K : Type} [Field K] (ρ : Matrix E K) : interpret oddH ρ = none :=
  unbound ρ (by decide)

def changed : History := fun k => if k = 0 then syndromeX0 else zeros 8

theorem changed_branch {E K : Type} [Field K] [IsCharP K 0] (ρ : Matrix E K) :
    run (order.map localGates) ρ changed 2 = ⟨zeroMatrix, zeros 8, false⟩ := by
  rw [run_next, first_round]
  have diff : zeros 8 ≠ syndromeX0 := by decide
  simp [step, one_round, changed, Phi_mul, diff, Ne.symm diff]

end Tests
end FamilyInduction.Surface
