import Init

/-! Finite outcome sums. Enumerate all words in the order in which
the ancillas are measured. There is one empty outcome.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

abbrev Word (n : Nat) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ tail => Bool × tail) n

abbrev Syndrome := Word 8

instance wordDecidableEq (n : Nat) : DecidableEq (Word n) :=
  Nat.rec (motive := fun k => DecidableEq (Word k)) (inferInstanceAs (DecidableEq Unit))
    (fun k previous =>
      letI : DecidableEq (Word k) := previous
      inferInstanceAs (DecidableEq (Bool × Word k))) n

def zeros (n : Nat) : Word n :=
  Nat.rec (motive := Word) () (fun _ tail => (false, tail)) n

def bits (n : Nat) : Word n → List Bool :=
  Nat.rec (motive := fun k => Word k → List Bool) (fun _ => [])
    (fun _ tail s => s.1 :: tail s.2) n

theorem bits_length (n : Nat) (s : Word n) : (bits n s).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (s.1 :: bits n s.2).length = n+1
    rw [List.length_cons, ih]

theorem word_eq {n : Nat} {b c : Bool} {s t : Word n} :
    @Eq (Word (n+1)) (b,s) (c,t) ↔ b = c ∧ s = t := by
  constructor
  · exact fun h => Prod.mk.inj h
  · rintro ⟨rfl, rfl⟩
    rfl

variable {K : Type} [Field K]

def sumWords (n : Nat) : (Word n → K) → K :=
  Nat.rec (motive := fun k => (Word k → K) → K) (fun f => f ())
    (fun _ tail f => tail (fun s => f (false, s)) + tail (fun s => f (true, s))) n

theorem sumWords_succ (n : Nat) (f : Word (n+1) → K) :
    sumWords (n+1) f =
      sumWords n (fun s => f (false, s)) + sumWords n (fun s => f (true, s)) := rfl

theorem sumWords_zero (n : Nat) : sumWords n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumWords_succ, ih, AddCommMonoid.zero_add]

theorem sumWords_one (n : Nat) (s : Word n) (a : K) :
    sumWords n (fun t => if t = s then a else 0) = a := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    rcases s with ⟨b, s⟩
    cases b <;> simp [sumWords_succ, sumWords_zero, ih,
      AddCommMonoid.zero_add, AddCommMonoid.add_zero]

end FamilyInduction.Surface
