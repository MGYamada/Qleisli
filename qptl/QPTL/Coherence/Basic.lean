/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! Typed structural syntax with two independent interpretations. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

/-- Parenthesized tensor words, including the empty word at any node. -/
inductive Word (L : Type u) where
  | unit
  | atom (a : L)
  | pair (X Y : Word L)

open Word

/-- Occurrences in the fibre over a label. The two injections distinguish copies. -/
noncomputable def Word.Pos : Word L → L → Type
  | unit, _ => Empty
  | atom a, b => PLift (a = b)
  | pair X Y, b => X.Pos b ⊕ Y.Pos b

/-- A formal structural isomorphism. Inversion is available for every expression. -/
inductive Expr : Word L → Word L → Type u where
  | id (X) : Expr X X
  | comp {X Y Z} : Expr X Y → Expr Y Z → Expr X Z
  | tensor {X Y Z W} : Expr X Y → Expr Z W → Expr (pair X Z) (pair Y W)
  | assoc (X Y Z) : Expr (pair (pair X Y) Z) (pair X (pair Y Z))
  | left (X) : Expr (pair unit X) X
  | right (X) : Expr (pair X unit) X
  | swap (X Y) : Expr (pair X Y) (pair Y X)
  | inv {X Y} : Expr X Y → Expr Y X

variable {X Y : Word L}

/-- A type-preserving bijection, directed from input occurrences to outputs. -/
abbrev Wiring (X Y : Word L) := ∀ b, X.Pos b ≃ Y.Pos b

/-- The permutation of individual leaves, computed directly on syntax. -/
noncomputable def Expr.perm {X Y : Word L} : Expr X Y → Wiring X Y
  | .id _, _ => Equiv.refl _
  | .comp f g, b => (f.perm b).trans (g.perm b)
  | .tensor f g, b => Equiv.sumCongr (f.perm b) (g.perm b)
  | .assoc _ _ _, _ => Equiv.sumAssoc _ _ _
  | .left _, _ => Equiv.emptySum Empty _
  | .right _, _ => Equiv.sumEmpty _ Empty
  | .swap _ _, _ => Equiv.sumComm _ _
  | .inv f, b => (f.perm b).symm

theorem swap_ne_id (a : L) :
    (Expr.swap (atom a) (atom a)).perm ≠ (Expr.id (pair (atom a) (atom a))).perm := by
  intro h
  have e := DFunLike.congr_fun (congrFun h a) (Sum.inl ⟨rfl⟩)
  change Sum.inr (PLift.up (rfl : a = a)) =
    (Sum.inl (PLift.up (rfl : a = a)) : PLift (a = a) ⊕ PLift (a = a)) at e
  cases e

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] (F : L → C)

/-- Interpret each leaf by its assigned object, retaining all parentheses and units. -/
noncomputable def Word.obj : Word L → C
  | unit => 𝟙_ C
  | atom a => F a
  | pair X Y => obj X ⊗ obj Y

variable [SymmetricCategory C]

/-- Evaluation uses exactly the structural isomorphisms supplied by the target. -/
noncomputable def Expr.eval {X Y : Word L} : Expr X Y → (X.obj F ≅ Y.obj F)
  | .id _ => Iso.refl _
  | .comp f g => f.eval ≪≫ g.eval
  | .tensor f g => f.eval ⊗ᵢ g.eval
  | .assoc _ _ _ => α_ _ _ _
  | .left _ => λ_ _
  | .right _ => ρ_ _
  | .swap _ _ => β_ _ _
  | .inv f => (f.eval).symm

end QPTL.Coherence
