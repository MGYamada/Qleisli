/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import QPTL.Coherence.Soundness

/-! The cartesian category of types separates different occurrence permutations.
Each coordinate can be filled independently, even when two labels agree. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

open Word Expr

namespace Coordinates

variable (F : L → Type v) {a : L}

noncomputable def pack (X : Word L) (t : ∀ b, X.Pos b → F b) : X.obj F :=
  match X with
  | unit => PUnit.unit
  | atom b => t b ⟨rfl⟩
  | pair X Y => (pack X (fun b x => t b (.inl x)), pack Y (fun b y => t b (.inr y)))

noncomputable def get (X : Word L) (p : X.Pos a) (t : X.obj F) : F a :=
  match X with
  | unit => nomatch p
  | atom b => (show PLift (b = a) from p).down ▸ (show F b from t)
  | pair X Y => match p with
    | .inl x => get X x t.1
    | .inr y => get Y y t.2

theorem get_pack (X : Word L) (t : ∀ b, X.Pos b → F b) (p : X.Pos a) :
    get F X p (pack F X t) = t a p := by
  induction X with
  | unit => cases p
  | atom b =>
    obtain ⟨rfl⟩ := (show PLift (b = a) from p)
    rfl
  | pair X Y h k =>
    cases p with
    | inl p => exact h (fun b x => t b (.inl x)) p
    | inr p => exact k (fun b y => t b (.inr y)) p

theorem get_eval {X Y : Word L} (f : Expr X Y) (p : X.Pos a) (t : X.obj F) :
    get F Y (f.perm a p) ((f.eval F).hom t) = get F X p t := by
  induction f with
  | id => rfl
  | comp f g h k => exact (k _ _).trans (h p t)
  | tensor f g h k =>
    cases p with
    | inl p => exact h p t.1
    | inr p => exact k p t.2
  | assoc => obtain (_ | _) | _ := p <;> rfl
  | left => cases p <;> first | rfl | contradiction
  | right => cases p <;> first | rfl | contradiction
  | swap => cases p <;> rfl
  | inv f h =>
    have e := h ((f.perm a).symm p) ((f.eval F).inv t)
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_apply] at e
    exact e.symm

end Coordinates

open Coordinates

variable {X Y : Word L}

/-- A single assignment depending on the source detects all of its output wirings. -/
theorem separates (f g : Expr X Y) (h : f.eval X.Pos = g.eval X.Pos) :
    f.perm = g.perm := by
  let t := pack X.Pos X (fun _ x => x)
  funext a
  apply Equiv.ext
  intro p
  obtain ⟨q, hq⟩ := (g.perm a).surjective (f.perm a p)
  have e := get_eval X.Pos f p t
  rw [h, ← hq, get_eval] at e
  unfold t at e
  rw [get_pack, get_pack] at e
  exact hq.symm.trans (congrArg (g.perm a) e)

/-- Equality in all symmetric monoidal categories of the indicated universes is
exactly equality of wirings. The forward implication uses only the category of
small types. The backward implication works at arbitrary universes by `coherence`. -/
theorem universal_iff (f g : Expr X Y) :
    (∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (F : L → C), f.eval F = g.eval F) ↔ f.perm = g.perm :=
  ⟨fun h => separates f g (h (Type) X.Pos), fun h _ _ _ _ F => coherence F f g h⟩

#print axioms universal_iff

end QPTL.Coherence
