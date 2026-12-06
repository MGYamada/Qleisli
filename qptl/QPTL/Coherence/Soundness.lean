/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.Coherence.Empty
import QPTL.Coherence.Factor

/-! Symmetric monoidal coherence by induction on the number of occurrences. -/

open CategoryTheory MonoidalCategory

universe u v w

namespace QPTL.Coherence

variable {L : Type u}

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : L → C) {X Y : Word L}

/-- Mac Lane coherence for structural isomorphisms in any symmetric monoidal category.
Labels may repeat, and the assignment need not distinguish different labels. -/
theorem coherence {X Y : Word L} (f g : Expr X Y) (h : f.perm = g.perm) : f.eval F = g.eval F := by
  apply Iso.ext
  by_cases empty : Vacant X
  · have k := empty.transport f.perm
    apply (cancel_mono ((collapse Y k).eval F).hom).mp
    rw [collapse_natural F f empty k, collapse_natural F g empty k]
  · unfold Vacant at empty
    push Not at empty
    obtain ⟨a, p, _⟩ := empty
    have hg := factor F g p
    rw [← h] at hg
    obtain ⟨r, hr, er⟩ := factor F f p
    obtain ⟨s, hs, es⟩ := hg
    have same : r.perm = s.perm := by
      funext b
      apply Equiv.ext
      intro x
      obtain ⟨y, hy⟩ := ((pull X p).perm b).surjective (Sum.inr x)
      have e := (hr b y).symm.trans ((congrArg ((pull Y (f.perm a p)).perm b)
        (DFunLike.congr_fun (congrFun h b) y)).trans (hs b y))
      rw [hy] at e
      exact Sum.inr.inj e
    apply (cancel_mono ((pull Y (f.perm a p)).eval F).hom).mp
    rw [er, es, coherence r s same]
termination_by X.count
decreasing_by exact count_rest X p

#print axioms coherence

end QPTL.Coherence
