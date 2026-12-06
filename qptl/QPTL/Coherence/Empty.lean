/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Basic

/-! A tree containing only units has a canonical contraction. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

open Word Expr

variable {X Y : Word L}

def Vacant (X : Word L) := ∀ a, X.Pos a → False

theorem Vacant.fst {X Y : Word L} (h : Vacant (pair X Y)) : Vacant X :=
  fun a p => h a (.inl p)

theorem Vacant.snd {X Y : Word L} (h : Vacant (pair X Y)) : Vacant Y :=
  fun a p => h a (.inr p)

theorem Vacant.transport (h : Vacant X) (e : Wiring X Y) : Vacant Y :=
  fun a p => h a ((e a).symm p)

/-- Remove all unit factors from a tree with no wires. -/
noncomputable def collapse (X : Word L) (h : Vacant X) : Expr X unit :=
  match X with
  | unit => Expr.id _
  | atom a => False.elim (h a ⟨rfl⟩)
  | pair X Y => comp (tensor (collapse X h.fst) (collapse Y h.snd)) (left _)

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

private def joinUnit {U V : C} (f : U ⟶ 𝟙_ C) (g : V ⟶ 𝟙_ C) : U ⊗ V ⟶ 𝟙_ C :=
  (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom

private theorem join_assoc {U V W : C} (f : U ⟶ 𝟙_ C) (g : V ⟶ 𝟙_ C) (k : W ⟶ 𝟙_ C) :
    (α_ U V W).hom ≫ joinUnit f (joinUnit g k) = joinUnit (joinUnit f g) k := by
  simp only [joinUnit, tensorHom_def]
  monoidal

private theorem join_left {U : C} (f : U ⟶ 𝟙_ C) :
    (λ_ U).hom ≫ f = joinUnit (𝟙 _) f := by
  simp only [joinUnit, tensorHom_def]
  monoidal

private theorem join_right {U : C} (f : U ⟶ 𝟙_ C) :
    (ρ_ U).hom ≫ f = joinUnit f (𝟙 _) := by
  simp only [joinUnit, tensorHom_def]
  monoidal

variable [SymmetricCategory C] (F : L → C)

private theorem join_swap {U V : C} (f : U ⟶ 𝟙_ C) (g : V ⟶ 𝟙_ C) :
    (β_ U V).hom ≫ joinUnit g f = joinUnit f g := by
  unfold joinUnit
  rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
  monoidal

theorem collapse_natural (f : Expr X Y) (h : Vacant X) (k : Vacant Y) :
    (f.eval F).hom ≫ ((collapse Y k).eval F).hom = ((collapse X h).eval F).hom := by
  induction f with
  | id => exact Category.id_comp _
  | comp f g hf hg =>
    rw [eval, Iso.trans_hom, Category.assoc, hg (h.transport f.perm), hf]
  | tensor f g hf hg =>
    simp only [obj] at hf hg
    simp only [collapse, eval, obj]
    rw (config := { transparency := .default })
      [Iso.trans_hom, Iso.trans_hom, tensorIso_hom, tensorIso_hom,
        tensorHom_comp_tensorHom_assoc, hf h.fst k.fst, hg h.snd k.snd, tensorIso_hom]
  | assoc => exact join_assoc _ _ _
  | left => exact join_left _
  | right => exact join_right _
  | swap => exact join_swap _ _
  | inv f hf =>
    rw [eval, Iso.symm_hom, Iso.inv_comp_eq, hf k h]

end QPTL.Coherence
