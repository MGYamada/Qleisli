import SurfaceProjector
import SurfaceWord

/-! Compose the eight measurements on the same data. The order below is
the physical order, with the first check acting on the input first.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

variable {E K : Type} [Field K]

def patch (is : List Index) : Word is.length → Operator E K :=
  Nat.rec (motive := fun n => (Fin n → Index) → Word n → Operator E K)
    (fun _ _ => id)
    (fun _ tail atIndex s v =>
      tail (fun j => atIndex j.succ) s.2 (Q (atIndex 0) s.1 v))
    is.length is.get

theorem patch_cons (i : Index) (is : List Index) (s : Word (i::is).length) (v : Ket E K) :
    patch (i::is) s v = patch is s.2 (Q i s.1 v) := rfl

def P (s : Syndrome) : Operator E K := patch order s

def Phi (s : Syndrome) (ρ : Matrix E K) := sandwich (P s) ρ

theorem patch_zero (is : List Index) (s : Word is.length) :
    patch is s (zeroKet : Ket E K) = zeroKet := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [patch_cons, Q_zero, ih]

theorem patch_commute (is : List Index) (s : Word is.length)
    (j : Index) (b : Bool) (v : Ket E K) :
    Q j b (patch is s v) = patch is s (Q j b v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    change Q j b (patch is s.2 (Q i s.1 v)) = patch is s.2 (Q i s.1 (Q j b v))
    rw [ih, Q_commute]

/-- A single column action commutes with a product on the row index. -/
theorem patch_left_Q (is : List Index) (s : Word is.length)
    (j : Index) (b : Bool) (ρ : Matrix E K) :
    left (patch is s) (right (Q j b) ρ) = right (Q j b) (left (patch is s) ρ) := by
  induction is generalizing ρ with
  | nil => rfl
  | cons i is ih =>
    change left (patch is s.2) (left (Q i s.1) (right (Q j b) ρ)) =
      right (Q j b) (left (patch is s.2) (left (Q i s.1) ρ))
    rw [Q_left_right, ih]

theorem patch_left_right (is : List Index) (s : Word is.length)
    (js : List Index) (t : Word js.length) (ρ : Matrix E K) :
    left (patch is s) (right (patch js t) ρ) = right (patch js t) (left (patch is s) ρ) := by
  induction js generalizing ρ with
  | nil => rfl
  | cons j js ih =>
    change left (patch is s) (right (patch js t.2) (right (Q j t.1) ρ)) =
      right (patch js t.2) (right (Q j t.1) (left (patch is s) ρ))
    rw [ih, patch_left_Q]

/-- Symmetry follows by moving each real projector across the identity,
then commuting it through the remaining checks. -/
theorem patch_symmetric [DecidableEq E] (is : List Index) (s : Word is.length) :
    left (patch is s) (identityMatrix : Matrix E K) =
    right (patch is s) identityMatrix := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change left (patch is s.2) (left (Q i s.1) identityMatrix) =
      right (patch is s.2) (right (Q i s.1) identityMatrix)
    rw [Q_symmetric, patch_left_Q, ih]
    funext x y
    exact congrFun (patch_commute is s.2 i s.1 (identityMatrix x)) y

theorem P_symmetric [DecidableEq E] (s : Syndrome) :
    left (P s) (identityMatrix : Matrix E K) = right (P s) identityMatrix :=
  patch_symmetric order s

theorem Phi_zero (s : Syndrome) : Phi s (zeroMatrix : Matrix E K) = zeroMatrix := by
  have rightZero : right (P s) (zeroMatrix : Matrix E K) = zeroMatrix := by
    funext x
    exact patch_zero order s
  unfold Phi sandwich
  rw [rightZero]
  funext x y
  exact congrFun (patch_zero order s) x

variable [IsCharP K 0]

theorem patch_mul (is : List Index) (s t : Word is.length) (v : Ket E K) :
    patch is s (patch is t v) = if s = t then patch is t v else zeroKet := by
  induction is generalizing v with
  | nil => cases s; cases t; rfl
  | cons i is ih =>
    rcases s with ⟨b,s⟩
    rcases t with ⟨c,t⟩
    simp only [patch_cons, patch_commute, Q_mul, ih, List.length_cons]
    by_cases same : b = c
    · subst b
      simp
    · simp [same, patch_zero]

theorem P_mul (s t : Syndrome) (v : Ket E K) :
    P s (P t v) = if s = t then P t v else zeroKet :=
  patch_mul order s t v

theorem patch_complete (is : List Index) (v : Ket E K) (x : Joint E) :
    sumWords is.length (fun s => patch is s v x) = v x := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    change sumWords (is.length + 1) (fun s => patch is s.2 (Q i s.1 v) x) = _
    rw [sumWords_succ]
    change sumWords is.length (fun t => patch is t (Q i false v) x) +
      sumWords is.length (fun t => patch is t (Q i true v) x) = v x
    rw [ih, ih, Q_complete]

theorem P_complete (v : Ket E K) (x : Joint E) :
    sumWords 8 (fun s => P s v x) = v x :=
  patch_complete order v x

theorem Phi_mul (s t : Syndrome) (ρ : Matrix E K) :
    Phi s (Phi t ρ) = if s = t then Phi t ρ else zeroMatrix := by
  unfold Phi sandwich P
  rw [← patch_left_right order t order s]
  by_cases same : s = t
  · subst s
    have two : right (patch order t) (right (patch order t) ρ) =
        right (patch order t) ρ := by
      funext x
      exact (patch_mul order t t (ρ x)).trans (ite_eq_left rfl)
    rw [two, ite_eq_left rfl]
    funext x y
    exact congrFun ((patch_mul order t t _).trans (ite_eq_left rfl)) x
  · rw [ite_eq_right same]
    funext x y
    exact congrFun ((patch_mul order s t _).trans (ite_eq_right same)) x

/-- The caller passes exactly eight gate lists and eight measured bits.
Every local Kraus application prepares and consumes its own ancilla. -/
def measured (checks : List (List Pulse)) (bs : List Bool) (ρ : Matrix E K) : Matrix E K :=
  (checks.zip bs).foldl (fun state p => sandwich (kraus p.1 p.2) state) ρ

theorem compose (is : List Index) (s : Word is.length) (ρ : Matrix E K) :
    measured (is.map localGates) (bits is.length s) ρ = sandwich (patch is s) ρ := by
  induction is generalizing ρ with
  | nil => rfl
  | cons i is ih =>
    change measured (is.map localGates) (bits is.length s.2)
      (sandwich (kraus (localGates i) s.1) ρ) =
      left (patch is s.2) (left (Q i s.1) (right (patch is s.2) (right (Q i s.1) ρ)))
    rw [local_instrument, ih, sandwich, sandwich]
    exact congrArg (left (patch is s.2))
      (patch_left_right [i] (s.1, ()) is s.2 (right (Q i s.1) ρ)).symm

theorem one_round (s : Syndrome) (ρ : Matrix E K) :
    measured (order.map localGates) (bits 8 s) ρ = Phi s ρ :=
  compose order s ρ

end FamilyInduction.Surface
