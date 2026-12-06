/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Basic

/-! Extract one selected occurrence to the left, leaving a unit in its place. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

open Word Expr

noncomputable def Word.count : Word L → ℕ
  | unit => 0
  | atom _ => 1
  | pair X Y => count X + count Y

variable {a : L}

/-- Keep the original tree shape, replacing just the selected atom by a unit. -/
noncomputable def rest (X : Word L) : X.Pos a → Word L :=
  match X with
  | unit => fun p => nomatch p
  | atom _ => fun _ => unit
  | pair X Y => fun
    | .inl p => pair (rest X p) Y
    | .inr p => pair X (rest Y p)

theorem count_rest (X : Word L) (p : X.Pos a) : (rest X p).count < X.count := by
  induction X with
  | unit => cases p
  | atom => exact Nat.zero_lt_one
  | pair X Y h k =>
    cases p with
    | inl p => exact Nat.add_lt_add_right (h p) _
    | inr p => exact Nat.add_lt_add_left (k p) _

/-- Bring the middle factor of a right-associated triple to the front. -/
def move (X A Y : Word L) : Expr (pair X (pair A Y)) (pair A (pair X Y)) :=
  comp (inv (assoc X A Y)) (comp (tensor (swap X A) (id Y)) (assoc A X Y))

/-- A structural expression separating the selected leaf from all the others. -/
noncomputable def pull (X : Word L) (p : X.Pos a) : Expr X (pair (atom a) (rest X p)) :=
  match X with
  | unit => nomatch p
  | atom b => by
    obtain ⟨rfl⟩ := (show PLift (b = a) from p)
    exact inv (right _)
  | pair X Y => match p with
    | .inl q => comp (tensor (pull X q) (id Y)) (assoc _ _ _)
    | .inr q => comp (tensor (id X) (pull Y q)) (move _ _ _)

theorem pull_selected (X : Word L) (p : X.Pos a) :
    (pull X p).perm a p = Sum.inl (PLift.up rfl) := by
  induction X with
  | unit => cases p
  | atom b =>
    obtain ⟨rfl⟩ := (show PLift (b = a) from p)
    rfl
  | pair X Y h k =>
    cases p with
    | inl p =>
      change (Equiv.sumAssoc _ _ _) (Sum.inl ((pull X p).perm a p)) = _
      rw [h]
      rfl
    | inr p =>
      change (move X (atom a) (rest Y p)).perm a (Sum.inr ((pull Y p).perm a p)) = _
      rw [k]
      rfl

end QPTL.Coherence
