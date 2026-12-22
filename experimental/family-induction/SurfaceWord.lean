import Init

/-! Finite outcome sums. Enumerate all words in the order in which
the ancillas are measured. There is one empty outcome.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

def Word : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

abbrev Syndrome := Word 8

instance wordDecidableEq : (n : Nat) → DecidableEq (Word n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    letI := wordDecidableEq n
    inferInstanceAs (DecidableEq (Bool × Word n))

def zeros : (n : Nat) → Word n
  | 0 => ()
  | n + 1 => (false, zeros n)

def bits : (n : Nat) → Word n → List Bool
  | 0, _ => []
  | n + 1, s => s.1 :: bits n s.2

theorem bits_length (n : Nat) (s : Word n) : (bits n s).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih]

theorem word_eq {n : Nat} {b c : Bool} {s t : Word n} :
    @Eq (Word (n+1)) (b,s) (c,t) ↔ b = c ∧ s = t := by
  constructor
  · exact fun h => Prod.mk.inj h
  · rintro ⟨rfl, rfl⟩
    rfl

variable {K : Type} [Field K]

def sumWords : (n : Nat) → (Word n → K) → K
  | 0, f => f ()
  | n + 1, f =>
    sumWords n (fun s => f (false, s)) + sumWords n (fun s => f (true, s))

theorem sumWords_zero (n : Nat) : sumWords n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumWords, ih, AddCommMonoid.zero_add]

theorem sumWords_one (n : Nat) (s : Word n) (a : K) :
    sumWords n (fun t => if t = s then a else 0) = a := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    rcases s with ⟨b, s⟩
    cases b <;> simp [sumWords, word_eq, sumWords_zero, ih,
      AddCommMonoid.zero_add, AddCommMonoid.add_zero]

end FamilyInduction.Surface
