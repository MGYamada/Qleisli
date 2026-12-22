import SurfaceWord

/-! The proof ranges over full private outcome histories. A stream supplies
only its first k words for a k-round execution.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

abbrev History := Nat → Syndrome

def record (h : History) (k : Nat) (t : Syndrome) : History :=
  fun i => if i = k then t else h i

def agrees (k : Nat) (h : History) (s : Syndrome) : Bool :=
  (List.range k).all fun i => decide (h i = s)

theorem agrees_iff (k : Nat) (h : History) (s : Syndrome) :
    agrees k h s = true ↔ ∀ i, i < k → h i = s := by
  simp [agrees]

theorem agrees_next (k : Nat) (h : History) (s : Syndrome) :
    agrees (k+1) h s = (agrees k h s && decide (h k = s)) := by
  simp [agrees, List.range_succ]

private theorem agrees_record (k : Nat) (h : History) (s t : Syndrome) :
    agrees (k+1) (record h k t) s = (agrees k h s && decide (t = s)) := by
  have prefixEq : agrees k (record h k t) s = agrees k h s := by
    apply Bool.eq_iff_iff.mpr
    rw [agrees_iff, agrees_iff]
    constructor
    · intro all i hi
      simpa [record, Nat.ne_of_lt hi] using all i hi
    · intro all i hi
      simp [record, Nat.ne_of_lt hi, all i hi]
  rw [agrees_next, prefixEq]
  simp [record]

variable {K : Type} [Field K]

/-- Enumerate all eight-bit outcomes for the next ancilla sweep over each
prefix. No renormalization and no postselection on the last word. -/
def sumHistories (r : Nat) : (History → K) → K :=
  Nat.rec (motive := fun _ => (History → K) → K) (fun f => f (fun _ => zeros 8))
    (fun n prefixSum f => sumWords 8 (fun t => prefixSum (fun h => f (record h n t)))) r

theorem sumHistories_succ (n : Nat) (f : History → K) :
    sumHistories (n+1) f =
      sumWords 8 (fun t => sumHistories n (fun h => f (record h n t))) := rfl

theorem sumHistories_zero (n : Nat) :
    sumHistories n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumHistories_succ, ih, sumWords_zero]

/-- Among all histories, exactly one consists of copies of a specified
syndrome. This statement also covers the empty prefix. -/
theorem sumHistories_constant (n : Nat) (s : Syndrome) (a : K) :
    sumHistories n (fun h => if agrees n h s then a else 0) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumHistories_succ]
    refine Eq.trans ?_ (sumWords_one 8 s a)
    congr 1
    funext t
    by_cases same : t = s
    · simp [agrees_record, same, ih]
    · simp [agrees_record, same, sumHistories_zero]

end FamilyInduction.Surface
