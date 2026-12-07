/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Init

/-! Proof-only induction and instance binding. No circuit or algorithm vocabulary. -/
namespace QDTS

abbrev Family (IR : Nat → Type) := (n : Nat) → IR n

structure Recipe (IR : Nat → Type) where
  base : IR 0
  step : (n : Nat) → IR n → IR (n + 1)

variable {IR : Nat → Type} {D S : Type}

def Recipe.instantiate (r : Recipe IR) : Family IR
  | 0 => r.base
  | n + 1 => r.step n (r.instantiate n)

/-- The step gets precisely one abstract predecessor of the right type.
The invariant can be stronger than the requested contract. -/
structure Cases (r : Recipe IR) (Verify : (n : Nat) → IR n → Prop) where
  inv : (n : Nat) → IR n → Prop
  init : inv 0 r.base
  step : ∀ n c, inv n c → inv (n+1) (r.step n c)
  exit : ∀ n c, inv n c → Verify n c

theorem Cases.sound {r : Recipe IR} {V : (n : Nat) → IR n → Prop}
    (e : Cases r V) (n : Nat) : V n (r.instantiate n) := by
  apply e.exit
  induction n with
  | zero => exact e.init
  | succ n ih => exact e.step n _ ih

/-- A library supplies constructor proofs for a particular finite description
and contract. No producer-provided truth value can inhabit this type. -/
structure Evidence (decode : D → Recipe IR) (spec : S → (n : Nat) → IR n → Prop) where
  description : D
  contract : S
  cases : Cases (decode description) (spec contract)

variable {decode : D → Recipe IR} {spec : S → (n : Nat) → IR n → Prop}
  [DecidableEq D] [DecidableEq S]

def checkFamily (d : D) (s : S) (e : Evidence decode spec) : Bool :=
  decide (d = e.description ∧ s = e.contract)

theorem checkFamily_sound (d : D) (s : S) (e : Evidence decode spec)
    (ok : checkFamily d s e = true) (n : Nat) :
    spec s n ((decode d).instantiate n) := by
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true ok
  exact e.cases.sound n

/-- Binding is relative to the indicated projection. It says nothing about
discarded fields or the provenance of the projected bytes. -/
def checkAt {A : Type} [DecidableEq A] (project : (n : Nat) → IR n → A)
    (d : D) (s : S) (e : Evidence decode spec) (n : Nat) (a : A) : Bool :=
  checkFamily d s e && decide (a = project n ((decode d).instantiate n))

theorem checkAt_sound {A : Type} [DecidableEq A] (project : (n : Nat) → IR n → A)
    (d : D) (s : S) (e : Evidence decode spec) (n : Nat) (a : A)
    (ok : checkAt project d s e n a = true) :
    a = project n ((decode d).instantiate n) ∧ spec s n ((decode d).instantiate n) := by
  obtain ⟨family, instanceEq⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true instanceEq, checkFamily_sound d s e family n⟩

end QDTS
