/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL

/-! Regression examples for occurrence-sensitive symmetric coherence. -/

open CategoryTheory MonoidalCategory QPTL.Coherence
open QPTL.Coherence.Word QPTL.Coherence.Expr

namespace QPTLTests.Coherence

variable {L : Type*} {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : L → C) (X Y Z : Word L)

example : ((assoc X Y Z).comp (assoc X Y Z).inv).eval F = (Expr.id _).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro ((_ | _) | _) <;> rfl

-- Both routes remove the middle unit.
example : ((assoc X unit Y).comp (tensor (Expr.id X) (left Y))).eval F =
    (tensor (right X) (Expr.id Y)).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro ((_ | e) | _) <;> first | rfl | cases e

example : ((left X).inv.comp (swap unit X)).eval F = (right X).inv.eval F :=
  coherence F _ _ (by funext b; exact Equiv.ext fun _ => rfl)

example : (swap X Y).inv.eval F = (swap Y X).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro (_ | _) <;> rfl

private def cross12 : Expr (pair X (pair Y Z)) (pair Y (pair X Z)) :=
  comp (assoc X Y Z).inv (comp (tensor (swap X Y) (Expr.id Z)) (assoc Y X Z))

private def cross23 : Expr (pair X (pair Y Z)) (pair X (pair Z Y)) :=
  tensor (Expr.id X) (swap Y Z)

-- The two reduced words for reversal, including when all three labels coincide.
example : (comp (cross12 X Y Z) (comp (cross23 Y X Z) (cross12 Y Z X))).eval F =
    (comp (cross23 X Y Z) (comp (cross12 X Z Y) (cross23 Z X Y))).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro (_ | _ | _) <;> rfl

example (a : L) : (swap (atom a) (atom a)).perm a (Sum.inl ⟨rfl⟩) =
    Sum.inr (PLift.up rfl) := rfl

example (a : L) :
    (swap (atom a) (atom a)).eval (pair (atom a) (atom a)).Pos ≠
      (Expr.id _).eval (pair (atom a) (atom a)).Pos :=
  fun h => swap_ne_id a (separates _ _ h)

example (a : L) : FreeHom.mk (swap (atom a) (atom a)) ≠ FreeHom.mk (Expr.id _) :=
  fun h => swap_ne_id a ((FreeHom.mk_eq_iff _ _).mp h)

example : (swap unit unit).eval F = (Expr.id _).eval F := by
  apply coherence
  funext b
  apply Equiv.ext
  rintro (e | e) <;> cases e

example (e : Wiring X Y) : ∃ f : Expr X Y, f.perm = e := realize e

end QPTLTests.Coherence
