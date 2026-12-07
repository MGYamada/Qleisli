import Shor.Mass
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

theorem total_delta (a : R) (i : Nat) (xs : List Nat) (hn : xs.Nodup) (hi : i ∈ xs) :
    total (fun j => if i=j then a else 0) xs = a := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [total]
    by_cases he : i = x
    · subst x
      have hh : total (fun j => if i=j then a else 0) xs = total (fun _ => (0:R)) xs := by
        refine total_congr (fun j hj => ite_eq_right ?_)
        intro ej
        exact hx (ej ▸ hj)
      rw [hh,total_const,Semiring.mul_zero,Semiring.add_zero,ite_eq_left rfl]
    · rw [ite_eq_right he,AddCommMonoid.zero_add]
      exact ih ht ((List.mem_cons.mp hi).resolve_left he)

variable (z : Phase R Q)

/-- Character orthogonality by pairing the two halves. At an even frequency
both halves reduce to a smaller sum. At an odd frequency they cancel. -/
theorem orthogonal (n a k : Nat) (hw : a*2^n=Q) (hk : 0 < k) (hb : k < 2^n) :
    total (fun y => z.c (2*(a:Int)*k*y)) (List.range (2^n)) = 0 := by
  induction n generalizing a k with
  | zero => rw [Nat.pow_zero] at hb; omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hb ⊢
    have hq : a*2^n*2 = Q := by rw [Nat.pow_succ, ← Nat.mul_assoc] at hw; exact hw
    have he (y : Nat) :
        2*(a:Int)*k*((2^n+y:Nat):Int) = 2*(a:Int)*k*y + (Q:Int)*k := by
      rw [← hq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
      grind
    rw [List.range_add, total_append, total_map, ← total_add]
    by_cases heven : k%2 = 0
    · have ha : a*2*2^n = Q := by rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc,hq]
      have hsmall := ih (a*2) (k/2) ha (by omega) (by omega)
      have heq (y : Nat) : 2*(a:Int)*k*y = 2*((a*2:Nat):Int)*(k/2:Nat)*y := by
        have hd : (k:Int) = 2*((k/2:Nat):Int) := by omega
        rw [hd,Int.natCast_mul]
        grind
      have hp (y : Nat) : z.c (2*(a:Int)*k*((2^n+y:Nat):Int)) = z.c (2*(a:Int)*k*y) := by
        rw [he, show (Q:Int)*k = 2*(Q:Int)*((k/2:Nat):Int) by
          rw [show (k:Int) = 2*((k/2:Nat):Int) by omega]; grind]
        exact (z.period _ _).1
      simp only [hp]
      simp only [total_add, heq, hsmall, Semiring.add_zero]
    · have hp (y : Nat) : z.c (2*(a:Int)*k*((2^n+y:Nat):Int)) = -z.c (2*(a:Int)*k*y) := by
        rw [he, show (Q:Int)*k = Q+2*(Q:Int)*((k/2:Nat):Int) by
          rw [show (k:Int) = 1+2*((k/2:Nat):Int) by omega]; grind,
          ← Int.add_assoc, (z.period _ _).1, z.halfC]
      simp only [hp]
      have hh : ∀ w : R, w + -w = 0 := fun w => by grind
      simp only [hh, total_const, Semiring.mul_zero]

theorem orthogonal_Q {m k : Nat} (hQ : Q = 2^m) (hk : 0 < k) (hb : k < Q) :
    total (fun y => z.c (2*(k:Int)*y)) (List.range Q) = 0 := by
  have h := orthogonal z m 1 k (by omega) hk (by omega)
  rw [congrArg List.range hQ]
  simpa only [Int.natCast_one, Int.mul_one] using h

theorem cross_zero {m r i j : Nat} (hQ : Q = 2^m) (hr : 0 < r) (h : j < i) (hi : r*i < Q) :
    total (fun y => z.c (2*(r:Int)*y*i + -(2*(r:Int)*y*j))) (List.range Q) = 0 := by
  have hh := Nat.mul_lt_mul_of_pos_left h hr
  have he (y : Nat) : 2*(r:Int)*y*i + -(2*(r:Int)*y*j) = 2*((r*i-r*j:Nat):Int)*y := by
    rw [Int.natCast_sub (by omega : r*j ≤ r*i), Int.natCast_mul, Int.natCast_mul]
    grind
  simp only [he]
  exact orthogonal_Q z hQ (by omega) (by omega)

theorem block_total {m r L : Nat} (hQ : Q = 2^m) (hr : 0 < r) (hL : r*(L-1) < Q) :
    total (fun y => block z r y L) (List.range Q) = (L:R)*(Q:R) := by
  simp only [block,energy_expand]
  rw [total_comm]
  have inner (i : Nat) (hi : i ∈ List.range L) :
      total (fun y => total (fun j => z.c (2*(r:Int)*y*i + -(2*(r:Int)*y*j)))
        (List.range L)) (List.range Q) = (Q:R) := by
    rw [total_comm, ← total_delta (Q:R) i (List.range L) (range_unique L) hi]
    refine total_congr ?_
    intro j hj
    by_cases he : i = j
    · subst j
      simp only [Int.add_right_neg, z.c0, total_const, List.length_range, Semiring.mul_one, ite_true]
    · rw [ite_eq_right he]
      have hmax (k : Nat) (hk : k ∈ List.range L) : r*k < Q := by
        have := List.mem_range.mp hk
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r (by omega)) hL
      by_cases hlt : j < i
      · exact cross_zero z hQ hr hlt (hmax i hi)
      · have hh (y : Nat) : z.c (2*(r:Int)*y*i + -(2*(r:Int)*y*j)) =
            z.c (2*(r:Int)*y*j + -(2*(r:Int)*y*i)) := by
          rw [← z.cn, show -(2*(r:Int)*y*i + -(2*(r:Int)*y*j)) =
            2*(r:Int)*y*j + -(2*(r:Int)*y*i) by omega]
        simp only [hh]
        exact cross_zero z hQ hr (by omega : i < j) (hmax j hj)
  exact (total_congr (g:=fun _ => (Q:R)) inner).trans
    ((total_const (Q:R) (List.range L)).trans (by rw [List.length_range]))

theorem mass_total {m r : Nat} (hQ : Q = 2^m) (hr : 0 < r) (hrq : r ≤ Q) :
    total (mass z r) (List.range Q) = (Q:R)^2 := by
  unfold mass
  rw [total_comm]
  have h (j : Nat) (hj : j ∈ List.range r) :
      total (fun y => block z r y (len Q r j)) (List.range Q) = (Q:R)*(len Q r j:R) := by
    rw [block_total z hQ hr (lengths hr hrq (List.mem_range.mp hj)).1, CommSemiring.mul_comm]
  rw [total_congr h,total_scale,len_sum hr]
  grind

#print axioms mass_total
end Shor.Cyclo
