/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Extract
import QPTL.Coherence.Squares

/-! Removing a wire yields a smaller expression. The same witness makes the
extraction square commute both on occurrences and in the chosen category. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

open Word Expr Extraction

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : L → C) {a : L} {X Y Z : Word L}

def Factors (f : Expr X Y) (p : X.Pos a) (q : Y.Pos a) : Prop :=
  ∃ r : Expr (rest X p) (rest Y q),
    (∀ b x, (pull Y q).perm b (f.perm b x) =
      Sum.map _root_.id (r.perm b) ((pull X p).perm b x)) ∧
    (f.eval F).hom ≫ ((pull Y q).eval F).hom =
      ((pull X p).eval F).hom ≫ F a ◁ (r.eval F).hom

variable {F} {p : X.Pos a} {q : Y.Pos a} {s : Z.Pos a}

theorem Factors.comp {f : Expr X Y} {g : Expr Y Z}
    (hf : Factors F f p q) (hg : Factors F g q s) : Factors F (f.comp g) p s := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨r.comp t, ?_, ?_⟩
  · intro b x
    rw [perm, Equiv.trans_apply, ht, hr]
    cases (pull X p).perm b x <;> rfl
  · simp only [eval, Iso.trans_hom, Category.assoc, et, whiskerLeft_comp]
    simp only [obj] at er ⊢
    rw [← Category.assoc, er, Category.assoc]

theorem Factors.inv {f : Expr X Y} (hf : Factors F f p q) : Factors F f.inv q p := by
  obtain ⟨r, hr, er⟩ := hf
  refine ⟨r.inv, ?_, ?_⟩
  · intro b y
    obtain ⟨x, rfl⟩ := (f.perm b).surjective y
    rw [hr, perm, Equiv.symm_apply_apply, perm]
    cases (pull X p).perm b x <;> simp <;> rfl
  · simp only [eval, Iso.symm_hom, obj]
    simp only [obj] at er
    rw [Iso.inv_comp_eq]
    rw [← Category.assoc, er, Category.assoc, ← whiskerLeft_comp]
    simp

variable (F)

-- Rewriting nested pairs must unfold the indexed occurrence types.
private theorem pull_inl (Y : Word L) (p : X.Pos a) :
    ((pull (pair X Y) (Sum.inl p)).eval F).hom =
      Extraction.first ((pull X p).eval F).hom (Y.obj F) := by
  simp only [pull, eval, obj]
  rw (config := { transparency := .default })
    [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]
  rfl

private theorem pull_inr (X : Word L) (q : Y.Pos a) :
    ((pull (pair X Y) (Sum.inr q)).eval F).hom =
      second (X.obj F) ((pull Y q).eval F).hom := by
  simp only [pull, move, eval, obj]
  rw (config := { transparency := .default })
    [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, tensorIso_hom, tensorIso_hom,
    Iso.refl_hom, Iso.refl_hom, id_tensorHom, tensorHom_id, Iso.symm_hom]
  rfl

/-- The two injections extended over a common distinguished summand. -/
private def putL {U V W : Type} : U ⊕ V → U ⊕ V ⊕ W := Sum.map _root_.id Sum.inl
private def putR {U V W : Type} : U ⊕ W → U ⊕ V ⊕ W := Sum.map _root_.id Sum.inr

private theorem perm_inl (Y : Word L) (p : X.Pos a) (b : L) (x : X.Pos b) :
    (pull (pair X Y) (Sum.inl p)).perm b (Sum.inl x) =
      putL ((pull X p).perm b x) := by
  change (Equiv.sumAssoc _ _ _) (Sum.inl ((pull X p).perm b x)) = _
  cases (pull X p).perm b x <;> rfl

private theorem perm_inr (X : Word L) (q : Y.Pos a) (b : L) (y : Y.Pos b) :
    (pull (pair X Y) (Sum.inr q)).perm b (Sum.inr y) =
      putR ((pull Y q).perm b y) := by
  change (move X (atom a) (rest Y q)).perm b (Sum.inr ((pull Y q).perm b y)) = _
  cases (pull Y q).perm b y <;> rfl

theorem factor (f : Expr X Y) (p : X.Pos a) : Factors F f p (f.perm a p) := by
  induction f with
  | id X =>
    refine ⟨Expr.id _, ?_, ?_⟩
    · intro b x
      change (pull X p).perm b x = Sum.map _root_.id (Equiv.refl _) ((pull X p).perm b x)
      cases (pull X p).perm b x <;> rfl
    · change 𝟙 _ ≫ _ = _ ≫ _ ◁ 𝟙 _
      simp only [perm, Equiv.refl_apply, whiskerLeft_id, obj]
      rw [Category.id_comp, Category.comp_id]
  | comp f g h k => exact (h p).comp (k _)
  | inv f h =>
    obtain ⟨q, rfl⟩ := (f.perm a).surjective p
    rw [perm, Equiv.symm_apply_apply]
    exact (h q).inv
  | @tensor X Y Z W f g h k =>
    cases p with
    | inl p =>
      obtain ⟨r, hr, er⟩ := h p
      refine ⟨r.tensor g, ?_, ?_⟩
      · intro b x
        cases x with
        | inr => rfl
        | inl x =>
          change (pull (pair Y W) (Sum.inl (f.perm a p))).perm b (Sum.inl (f.perm b x)) = _
          rw [perm_inl, hr, perm_inl]
          cases (pull X p).perm b x <;> rfl
      · change ((f.eval F).hom ⊗ₘ (g.eval F).hom) ≫
          ((pull (pair Y W) (Sum.inl (f.perm a p))).eval F).hom = _
        rw [pull_inl, pull_inl]
        exact first_tensor _ _ _ _ _ er
    | inr p =>
      obtain ⟨r, hr, er⟩ := k p
      refine ⟨f.tensor r, ?_, ?_⟩
      · intro b x
        cases x with
        | inl => rfl
        | inr x =>
          change (pull (pair Y W) (Sum.inr (g.perm a p))).perm b (Sum.inr (g.perm b x)) = _
          rw [perm_inr, hr, perm_inr]
          cases (pull Z p).perm b x <;> rfl
      · change ((f.eval F).hom ⊗ₘ (g.eval F).hom) ≫
          ((pull (pair Y W) (Sum.inr (g.perm a p))).eval F).hom = _
        rw [pull_inr, pull_inr]
        exact second_tensor _ _ _ _ _ er

  | left X =>
    obtain _ | p := p
    · contradiction
    refine ⟨left _, ?_, ?_⟩
    · intro b x
      obtain _ | x := x
      · contradiction
      rw [perm_inr]
      change (pull X p).perm b x = Sum.map _root_.id _ (putR ((pull X p).perm b x))
      cases (pull X p).perm b x <;> rfl
    · rw [pull_inr]
      exact unit₁ _
  | right X =>
    obtain p | _ := p
    · refine ⟨right _, ?_, ?_⟩
      · intro b x
        obtain x | _ := x
        · rw [perm_inl]
          change (pull X p).perm b x = Sum.map _root_.id _ (putL ((pull X p).perm b x))
          cases (pull X p).perm b x <;> rfl
        · contradiction
      · rw [pull_inl]
        exact unit₂ _
    · contradiction
  | swap X Y =>
    cases p with
    | inl p =>
      refine ⟨swap _ _, ?_, ?_⟩
      · intro b x
        cases x with
        | inr => rfl
        | inl x =>
          change (pull (pair Y X) (Sum.inr p)).perm b (Sum.inr x) = _
          rw [perm_inr, perm_inl]
          cases (pull X p).perm b x <;> rfl
      · change _ ≫ ((pull (pair Y X) (Sum.inr p)).eval F).hom = _
        rw [pull_inr, pull_inl]
        exact swap₁ _ _
    | inr p =>
      refine ⟨swap _ _, ?_, ?_⟩
      · intro b x
        cases x with
        | inl => rfl
        | inr x =>
          change (pull (pair Y X) (Sum.inl p)).perm b (Sum.inl x) = _
          rw [perm_inl, perm_inr]
          cases (pull Y p).perm b x <;> rfl
      · change _ ≫ ((pull (pair Y X) (Sum.inl p)).eval F).hom = _
        rw [pull_inl, pull_inr]
        exact swap₂ _ _
  | assoc X Y Z =>
    obtain (p | p) | p := p
    · refine ⟨assoc _ _ _, ?_, ?_⟩
      · intro b x
        obtain (x | x) | x := x
        · change (pull (pair X (pair Y Z)) (Sum.inl p)).perm b (Sum.inl x) = _
          rw (config := { transparency := .default }) [perm_inl, perm_inl, perm_inl]
          cases (pull X p).perm b x <;> rfl
        · rfl
        · rfl
      · change _ ≫ ((pull (pair X (pair Y Z)) (Sum.inl p)).eval F).hom = _
        rw (config := { transparency := .default }) [pull_inl, pull_inl, pull_inl]
        exact assoc₁ _ _ _
    · refine ⟨assoc _ _ _, ?_, ?_⟩
      · intro b x
        obtain (x | x) | x := x
        · rfl
        · change (pull (pair X (pair Y Z)) (Sum.inr (Sum.inl p))).perm b
            (Sum.inr (Sum.inl x)) = _
          rw (config := { transparency := .default }) [perm_inr, perm_inl, perm_inl, perm_inr]
          cases (pull Y p).perm b x <;> rfl
        · rfl
      · change _ ≫ ((pull (pair X (pair Y Z)) (Sum.inr (Sum.inl p))).eval F).hom = _
        rw (config := { transparency := .default }) [pull_inr, pull_inl, pull_inl, pull_inr]
        exact assoc₂ _ _ _
    · refine ⟨assoc _ _ _, ?_, ?_⟩
      · intro b x
        obtain (x | x) | x := x
        · rfl
        · rfl
        · change (pull (pair X (pair Y Z)) (Sum.inr (Sum.inr p))).perm b
            (Sum.inr (Sum.inr x)) = _
          rw (config := { transparency := .default }) [perm_inr, perm_inr, perm_inr]
          cases (pull Z p).perm b x <;> rfl
      · change _ ≫ ((pull (pair X (pair Y Z)) (Sum.inr (Sum.inr p))).eval F).hom = _
        rw (config := { transparency := .default }) [pull_inr, pull_inr, pull_inr]
        exact assoc₃ _ _ _

end QPTL.Coherence
