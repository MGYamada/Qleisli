import Shor.PhaseSum
import Shor.Center
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable (z : Phase R Q)
theorem offset_abs (L j : Nat) : (offset L j).natAbs = distance2 L j := by
  unfold offset distance2
  omega

theorem center_lower {m r L : Nat} (hQ : Q = 2^(m+1)) (e : Int)
    (he : 2*e.natAbs ≤ r) (hL : r*(L-1) < Q) :
    (Q:R)*(L:R) ≤ (Q:R)*total (fun j => z.c (e*offset L j)) (List.range L)
      + (r:R)*(centerSum2 L:R) := by
  have step (j : Nat) (hj : j ∈ List.range L) :
      (Q:R) ≤ (Q:R)*z.c (e*offset L j) + (r:R)*(distance2 L j:R) := by
    have hji := List.mem_range.mp hj
    have hd : distance2 L j ≤ L-1 := by unfold distance2; omega
    have hx : 2*(e*offset L j).natAbs ≤ r*distance2 L j := by
      rw [Int.natAbs_mul, offset_abs, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ he
    have ht := Nat.le_trans hx (Nat.le_trans (Nat.mul_le_mul_left r hd) (Nat.le_of_lt hL))
    have hw := cast_le (R:=R) hx
    rw [Semiring.natCast_mul,Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2] at hw
    exact Std.le_trans (z.chord hQ _ ht) (OrderedAdd.add_le_right _ hw)
  have hh := total_mono (xs:=List.range L) (f:=fun _ => (Q:R))
    (g:=fun j => (Q:R)*z.c (e*offset L j)+(r:R)*(distance2 L j:R)) step
  rw [total_const, List.length_range, total_add, total_scale, total_scale,
    total_nat (distance2 L), CommSemiring.mul_comm (L:R)] at hh
  exact hh

/-- Bounding the loss by the square of the endpoint error avoids division. -/
private theorem projection_aux (q p l c d : R) (hp : 0 < p) (hq : 0 < q)
    (hd : 2*d ≤ l*l) (hl : q*l ≤ q*c + p*d)
    (hlo : q ≤ p*l+p) (hhi : p*l ≤ q+p) (hpq : p ≤ q) :
    q-p ≤ 2*p*c := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hd (Std.le_of_lt hp)
  have h2 : 2*q*l ≤ 2*q*c + p*l*l := by grind
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (Std.le_of_lt hp)
  have h4 : 0 ≤ p+(q-p*l) := by grind
  have h5 : 0 ≤ p-(q-p*l) := by grind
  have h6 := OrderedRing.mul_nonneg h4 h5
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left hpq (Std.le_of_lt hp)
  apply cancel hq
  grind

theorem proj {m r L : Nat} (hQ : Q = 2^(m+1)) {e : Int}
    (he : 2*e.natAbs ≤ r) (hr : 0 < r) (hrq : r ≤ Q)
    (hL : r*(L-1) < Q) (hlo : Q ≤ r*L+r) (hhi : r*L ≤ Q+r) :
    (Q:R)-(r:R) ≤ 2*(r:R)*total (fun j => z.c (e*offset L j)) (List.range L) := by
  have h1 := cast_le (R:=R) (sum_abs_sub_center L)
  rw [Semiring.natCast_mul, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2] at h1
  have hh := cast_le (R:=R) hlo
  have hh' := cast_le (R:=R) hhi
  rw [Semiring.natCast_add, Semiring.natCast_mul] at hh hh'
  exact projection_aux _ _ _ _ _ (cast_pos hr) (cast_pos (Nat.lt_of_lt_of_le hr hrq))
    h1 (center_lower z hQ e he hL) hh hh' (cast_le hrq)

theorem square_mono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_trans hx h)
  grind

theorem block_bound {m r L d y : Nat} (hQ : Q = 2^(m+1)) {e : Int}
    (hy : (r:Int)*y = (d:Int)*Q+e) (he : 2*e.natAbs ≤ r)
    (hr : 0 < r) (hrq : r ≤ Q)
    (hL : r*(L-1) < Q) (hlo : Q ≤ r*L+r) (hhi : r*L ≤ Q+r) :
    ((Q:R)-(r:R))^2 ≤ (4*(r:R)*(r:R))*block z r y L := by
  have hs := cast_le (R:=R) hrq
  have h := square_mono (by grind : 0 ≤ (Q:R)-(r:R)) (proj z hQ he hr hrq hL hlo hhi)
  rw [centered z hy]
  unfold energy
  have h1 := OrderedRing.sq_nonneg (a:=(2:R)*(r:R)*
    total (fun j => z.s (e*offset L j)) (List.range L))
  grind

#print axioms block_bound
end Shor.Cyclo
