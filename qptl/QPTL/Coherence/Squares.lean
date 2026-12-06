/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! Local categorical calculations for extracting one wire. Only ordinary
monoidal coherence is automated. Crossings use naturality, hexagons and symmetry. -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v w

namespace QPTL.Coherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A X X' Y Y' Z R S : C}

namespace Extraction

def first (p : X ⟶ A ⊗ R) (Y : C) : X ⊗ Y ⟶ A ⊗ R ⊗ Y :=
  p ▷ Y ≫ (α_ A R Y).hom

def second (X : C) (q : Y ⟶ A ⊗ R) : X ⊗ Y ⟶ A ⊗ X ⊗ R :=
  X ◁ q ≫ (α_ X A R).inv ≫ (β_ X A).hom ▷ R ≫ (α_ A X R).hom

omit [SymmetricCategory C] in
theorem first_tensor (f : X ⟶ X') (g : Y ⟶ Y') (r : R ⟶ S)
    (p : X ⟶ A ⊗ R) (q : X' ⟶ A ⊗ S) (h : f ≫ q = p ≫ A ◁ r) :
    (f ⊗ₘ g) ≫ first q Y' = first p Y ≫ A ◁ (r ⊗ₘ g) := by
  unfold first
  rw [tensorHom_comp_whiskerRight_assoc, h, Category.assoc, ← id_tensorHom A r,
    ← id_tensorHom A (r ⊗ₘ g), ← associator_naturality, whiskerRight_comp_tensorHom_assoc]

theorem second_tensor (f : X ⟶ X') (g : Y ⟶ Y') (r : R ⟶ S)
    (p : Y ⟶ A ⊗ R) (q : Y' ⟶ A ⊗ S) (h : g ≫ q = p ≫ A ◁ r) :
    (f ⊗ₘ g) ≫ second X' q = second X p ≫ A ◁ (f ⊗ₘ r) := by
  unfold second
  rw [tensorHom_comp_whiskerLeft_assoc, h, ← id_tensorHom A r,
    ← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, braiding_naturality, ← whiskerRight_comp_tensorHom,
    Category.assoc, associator_naturality, id_tensorHom, Category.assoc, Category.assoc,
    Category.assoc]

omit [SymmetricCategory C] in
theorem assoc₁ (p : X ⟶ A ⊗ R) (Y Z : C) :
    (α_ X Y Z).hom ≫ first p (Y ⊗ Z) =
      first (first p Y) Z ≫ A ◁ (α_ R Y Z).hom := by
  unfold first
  monoidal

theorem assoc₂ (X : C) (p : Y ⟶ A ⊗ R) (Z : C) :
    (α_ X Y Z).hom ≫ second X (first p Z) =
      first (second X p) Z ≫ A ◁ (α_ X R Z).hom := by
  unfold first second
  monoidal

theorem assoc₃ (X Y : C) (p : Z ⟶ A ⊗ R) :
    (α_ X Y Z).hom ≫ second X (second Y p) =
      second (X ⊗ Y) p ≫ A ◁ (α_ X Y R).hom := by
  unfold second
  rw [braiding_tensor_left_hom]
  monoidal

theorem unit₁ (p : X ⟶ A ⊗ R) :
    (λ_ X).hom ≫ p = second (𝟙_ C) p ≫ A ◁ (λ_ R).hom := by
  unfold second
  rw [braiding_tensorUnit_left]
  monoidal

omit [SymmetricCategory C] in
theorem unit₂ (p : X ⟶ A ⊗ R) :
    (ρ_ X).hom ≫ p = first p (𝟙_ C) ≫ A ◁ (ρ_ R).hom := by
  unfold first
  monoidal

theorem swap₁ (p : X ⟶ A ⊗ R) (Y : C) :
    (β_ X Y).hom ≫ second Y p = first p Y ≫ A ◁ (β_ R Y).hom := by
  unfold first second
  rw [← braiding_naturality_left_assoc, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

theorem swap₂ (X : C) (p : Y ⟶ A ⊗ R) :
    (β_ X Y).hom ≫ first p X = second X p ≫ A ◁ (β_ X R).hom := by
  unfold first second
  rw [← braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp

end Extraction
end QPTL.Coherence
