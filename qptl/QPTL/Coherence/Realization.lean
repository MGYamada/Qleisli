/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Empty
import QPTL.Coherence.Extract

/-! Realize a wiring by pulling out a matched pair of occurrences and recurring
on the complements. No ordering or decidable equality on the labels is needed. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

open Word Expr

private theorem cancelLeft {U V W : Type} (e : U ⊕ V ≃ U ⊕ W)
    (h : ∀ u, e (.inl u) = .inl u) :
    ∃ d : V ≃ W, ∀ z, e z = Sum.map _root_.id d z := by
  have right (x : V) : ∃ y, e (.inr x) = .inr y := by
    cases he : e (.inr x) with
    | inl u => cases e.injective (he.trans (h u).symm)
    | inr y => exact ⟨y, rfl⟩
  choose f hf using right
  have bij : Function.Bijective f := by
    constructor
    · intro x x' eq
      apply Sum.inr.inj (α := U)
      apply e.injective
      rw [hf, hf, eq]
    · intro y
      obtain ⟨u | x, hx⟩ := e.surjective (.inr y)
      · rw [h] at hx
        contradiction
      · exact ⟨x, Sum.inr.inj ((hf x).symm.trans hx)⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  rintro (u | x)
  · exact h u
  · exact hf x

private theorem remove_match {X Y : Word L} (e : Wiring X Y) {a : L} (p : X.Pos a) :
    ∃ d : Wiring (rest X p) (rest Y (e a p)), ∀ b x,
      (pull Y (e a p)).perm b (e b x) = Sum.map _root_.id (d b) ((pull X p).perm b x) := by
  let c (b : L) : (atom a).Pos b ⊕ (rest X p).Pos b ≃
      (atom a).Pos b ⊕ (rest Y (e a p)).Pos b :=
    ((pull X p).perm b).symm.trans ((e b).trans ((pull Y (e a p)).perm b))
  have fixed (b : L) (t : (atom a).Pos b) : c b (.inl t) = .inl t := by
    obtain ⟨rfl⟩ := (show PLift (a = b) from t)
    change (pull Y (e a p)).perm a (e a (((pull X p).perm a).symm (.inl ⟨rfl⟩))) = _
    have hp := ((pull X p).perm a).symm_apply_eq.mpr (pull_selected X p).symm
    exact (congrArg (fun x => (pull Y (e a p)).perm a (e a x)) hp).trans
      (pull_selected Y (e a p))
  choose d hd using fun b => cancelLeft (c b) (fixed b)
  refine ⟨d, fun b x => ?_⟩
  calc
    _ = c b ((pull X p).perm b x) :=
      congrArg (fun y => (pull Y (e a p)).perm b (e b y))
        (((pull X p).perm b).symm_apply_apply x).symm
    _ = _ := hd b _

/-- Every type-preserving occurrence permutation has a structural representative. -/
theorem realize {X Y : Word L} (e : Wiring X Y) : ∃ f : Expr X Y, f.perm = e := by
  by_cases empty : Vacant X
  · refine ⟨comp (collapse X empty) (inv (collapse Y (empty.transport e))), ?_⟩
    funext b
    exact Equiv.ext fun x => (empty b x).elim
  · unfold Vacant at empty
    push Not at empty
    obtain ⟨a, p, _⟩ := empty
    obtain ⟨d, hd⟩ := remove_match e p
    obtain ⟨g, hg⟩ := realize d
    refine ⟨comp (pull X p) (comp (tensor (Expr.id _) g) (inv (pull Y (e a p)))), ?_⟩
    funext b
    apply Equiv.ext
    intro x
    apply ((pull Y (e a p)).perm b).injective
    rw [hd, ← hg]
    exact ((pull Y (e a p)).perm b).apply_symm_apply _
termination_by X.count
decreasing_by exact count_rest X p

#print axioms realize

end QPTL.Coherence
