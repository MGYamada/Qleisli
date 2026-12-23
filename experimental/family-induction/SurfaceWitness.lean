import SurfaceCode

/-! A nonzero first syndrome on the encoded state of the ten-qubit
regression. The reference amplitudes come from the four X orbits.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

/-- The four independent free bits are q3, q8, q2 and q6. -/
def word0 (a b c d : Bool) : Data :=
  (if a then mask [0,1,3,4] else 0) ^^^
  (if b then mask [4,5,7,8] else 0) ^^^
  (if c then mask [1,2] else 0) ^^^
  (if d then mask [6,7] else 0)

theorem recover : ∀ a b c d : Bool,
    let x := word0 a b c d
    (x.getLsbD 3, x.getLsbD 8, x.getLsbD 2, x.getLsbD 6) = (a,b,c,d) := by
  decide

def InOrbit (x : Data) : Prop := ∃ a b c d, x = word0 a b c d

instance (x : Data) : Decidable (InOrbit x) := by
  unfold InOrbit
  infer_instance

private theorem move : ∀ (i : Index) (a b c d : Bool),
    word0 a b c d ^^^ (generator i).flips =
      word0 (a ^^ decide (i = 0)) (b ^^ decide (i = 1))
        (c ^^ decide (i = 2)) (d ^^ decide (i = 3)) := by
  decide

private theorem remains (i : Index) (x : Data) (hx : InOrbit x) :
    InOrbit (x ^^^ (generator i).flips) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  exact ⟨_,_,_,_,move i a b c d⟩

theorem orbit_flip (i : Index) (x : Data) :
    InOrbit (x ^^^ (generator i).flips) ↔ InOrbit x := by
  refine ⟨?_, remains i x⟩
  intro h
  simpa [BitVec.xor_assoc] using remains i _ h

theorem orbit_sign (i : Index) (x : Data) (hx : InOrbit x) :
    parity (generator i).signs x = false := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  exact (by decide : ∀ (j : Index) (u v w z : Bool),
    parity (generator j).signs (word0 u v w z) = false) i a b c d

/-- Z on the top-left axis anticommutes with S0 alone. -/
def errorWord (is : List Index) : Word is.length :=
  Nat.rec (motive := fun n => (Fin n → Index) → Word n) (fun _ => ())
    (fun _ tail atIndex =>
      ((generator (atIndex 0)).flips.getLsbD 0, tail (fun j => atIndex j.succ)))
    is.length is.get

def syndromeX0 : Syndrome := (true, zeros 7)

theorem error_word : errorWord order = syndromeX0 := by rfl

variable {K : Type} [Field K]

/-- Z0 applied to the encoded zero with a common input coefficient a. -/
def errorKet (a : K) : Ket Unit K :=
  fun x => if InOrbit x.1 then sign (x.1.getLsbD 0) a else 0

/-- Each of the sixteen distinct orbit terms has amplitude ±1/4.
This is their outer product, with diagonal weight 1/16. -/
def errorState : Matrix Unit K :=
  fun x => errorKet (errorKet (1/16) x)

variable [IsCharP K 0]

private theorem averages (b c : Bool) (a : K) :
    (sign c a + sign b (sign (c ^^ b) a))/2 = sign c a := by
  cases b <;> cases c <;> simp [sign] <;> grind

private theorem error_Q (i : Index) (a : K) :
    Q i ((generator i).flips.getLsbD 0) (errorKet a) = errorKet a := by
  funext x
  have positive : (generator i).negative = false := rfl
  simp only [Q, projector, Pauli.act, flip, errorKet, orbit_flip, BitVec.getLsbD_xor,
    positive, Bool.false_xor]
  by_cases support : InOrbit x.1
  · simp only [support, ↓reduceIte, orbit_sign i _ support]
    exact averages _ _ _
  · simp only [support, ↓reduceIte]
    cases parity (generator i).signs x.1 <;>
      cases (generator i).flips.getLsbD 0 <;> simp [sign] <;> grind

theorem first_error (a : K) : P syndromeX0 (errorKet a) = errorKet a := by
  have good (is : List Index) : patch is (errorWord is) (errorKet a) = errorKet a := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change patch is (errorWord is)
        (Q i ((generator i).flips.getLsbD 0) (errorKet a)) = _
      rw [error_Q, ih]
  rw [P, ← error_word]
  exact good order

theorem error_preserved : Phi syndromeX0 (errorState : Matrix Unit K) = errorState := by
  have columns : right (P syndromeX0) (errorState : Matrix Unit K) = errorState := by
    funext x
    exact first_error _
  have symmetric (y : Joint Unit) :
      (fun z => errorState z y) = (errorKet (errorKet (1/16 : K) y)) := by
    funext x
    by_cases hx : InOrbit x.1 <;> by_cases hy : InOrbit y.1 <;>
      cases x.1.getLsbD 0 <;> cases y.1.getLsbD 0 <;>
      simp [errorState, errorKet, hx, hy, sign] <;> grind
  unfold Phi sandwich
  rw [columns]
  funext x y
  change P syndromeX0 (fun z => errorState z y) x = _
  rw [symmetric, first_error, ← symmetric]

/-- This is a real nonzero branch at every positive size. In particular,
the placeholder word must never be compared with the first measurement. -/
theorem nonzero_first (k : Nat) :
    syndromeX0 ≠ zeros 8 ∧
    (errorState : Matrix Unit Rat) ≠ zeroMatrix ∧
    instrument (order.map localGates) (k+1) (errorState : Matrix Unit Rat)
      syndromeX0 true = errorState := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have atZero := congrFun (congrFun h (0,())) (0,())
    have origin : InOrbit 0 := ⟨false,false,false,false,rfl⟩
    have zero_amp (z : Rat) : errorKet z (0,()) = z := by
      unfold errorKet
      exact ite_eq_left origin
    simp only [errorState, zero_amp, zeroMatrix] at atZero
    grind
  · rw [positive_rounds, ite_eq_left rfl, error_preserved]

end FamilyInduction.Surface
