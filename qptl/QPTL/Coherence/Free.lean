/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Realization
import QPTL.Coherence.Separation

/-! Free structural hom-sets presented by expressions modulo universal equality.
The quotient relation is stated solely in terms of categorical evaluation. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

variable {X Y : Word L}

/-- Agreement in a range of universes containing the separating model. -/
def agreement (X Y : Word L) : Setoid (Expr X Y) where
  r f g := ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : L → C), f.eval F = g.eval F
  iseqv := ⟨fun _ _ _ _ _ _ => rfl, fun h _ _ _ _ F => (h _ F).symm,
    fun h k _ _ _ _ F => (h _ F).trans (k _ F)⟩

/-- Structural maps up to universal equality. -/
abbrev FreeHom (X Y : Word L) := Quotient (agreement X Y)

namespace FreeHom

def mk (f : Expr X Y) : FreeHom X Y := Quotient.mk _ f

theorem mk_eq_iff (f g : Expr X Y) : mk f = mk g ↔ f.perm = g.perm :=
  ⟨fun h => (universal_iff f g).mp (Quotient.exact h),
    fun h => Quotient.sound ((universal_iff f g).mpr h)⟩

/-- Evaluation descends to the quotient in arbitrary target universes. -/
noncomputable def eval {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : L → C) : FreeHom X Y → (X.obj F ≅ Y.obj F) :=
  Quotient.lift (Expr.eval F) fun f g h => coherence F f g ((universal_iff f g).mp h)

/-- The hom-set classification, including surjectivity for every admissible wiring. -/
noncomputable def wiringEquiv (X Y : Word L) : FreeHom X Y ≃ Wiring X Y :=
  Equiv.ofBijective
    (Quotient.lift Expr.perm (fun f g h => (universal_iff f g).mp h) : FreeHom X Y → Wiring X Y)
    (by
      constructor
      · intro f g
        induction f using Quotient.inductionOn with
        | _ f =>
          induction g using Quotient.inductionOn with
          | _ g => exact (mk_eq_iff f g).mpr
      · intro e
        obtain ⟨f, h⟩ := realize e
        exact ⟨mk f, h⟩)

@[simp] theorem wiringEquiv_mk (f : Expr X Y) :
    wiringEquiv X Y (mk f) = f.perm := rfl

end FreeHom

#print axioms FreeHom.wiringEquiv

end QPTL.Coherence
