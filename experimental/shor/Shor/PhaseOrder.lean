import Init
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-- Coordinates of a 2Q-th root character in the ordered real part.
The sign constraints are only at dyadic generators inside the first quadrant.
Neither a chord bound nor positivity at arbitrary ticks is assumed. -/
structure Phase (R : Type) [CommRing R] [LT R] (Q : Nat) where
  c : Int → R
  s : Int → R
  c0 : c 0 = 1
  s0 : s 0 = 0
  cn : ∀ x, c (-x) = c x
  sn : ∀ x, s (-x) = -s x
  ca : ∀ x y, c (x+y) = c x*c y - s x*s y
  sa : ∀ x y, s (x+y) = s x*c y + c x*s y
  half : c Q = -1
  halfS : s Q = 0
  branch : ∀ j : Nat, 2*2^j < Q → 0 < c ((2^j : Nat) : Int)

theorem cancel {a b d : R} (hd : 0 < d) (h : d*a ≤ d*b) : a ≤ b :=
  Std.not_lt.mp (fun hn => (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left hn hd))

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) :=
  OrderedRing.natCast_le_natCast_of_le a b h

theorem cast_pos {a : Nat} (h : 0 < a) : (0 : R) < (a : R) :=
  OrderedRing.pos_natCast_of_pos a h

variable (z : Phase R Q)
theorem Phase.unit (x : Int) : z.c x*z.c x + z.s x*z.s x = 1 := by
  have h := z.ca x (-x)
  rw [Int.add_right_neg, z.c0, z.cn, z.sn] at h
  grind

theorem Phase.upper (x : Int) : z.c x ≤ 1 := by
  have h := z.unit x
  have h1 := OrderedRing.sq_nonneg (a := z.c x-1)
  have h2 := OrderedRing.sq_nonneg (a := z.s x)
  grind

theorem Phase.halfC (x : Int) : z.c (x+Q) = -z.c x := by
  rw [z.ca, z.half,z.halfS]
  grind
theorem Phase.halfSin (x : Int) : z.s (x+Q) = -z.s x := by
  rw [z.sa, z.half,z.halfS]
  grind

theorem Phase.period (x : Int) (k : Nat) :
    z.c (x+2*(Q:Int)*k) = z.c x ∧ z.s (x+2*(Q:Int)*k) = z.s x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+2*(Q:Int)*(k.succ:Int) = x+2*(Q:Int)*k+Q+Q by grind,
      z.halfC, z.halfC, z.halfSin, z.halfSin, ih.1, ih.2]
    grind

theorem Phase.quarter (u : Nat) (hu : 2*u=Q) : z.c (u:Int) = 0 := by
  have h := z.halfC (-(u:Int))
  rw [show -(u:Int)+Q = (u:Int) by omega,z.cn] at h
  grind

theorem Phase.mid (x t : Int) (ht : 0 < z.c t) (hl : 0 ≤ z.c (x + -t))
    (hr : 0 ≤ z.c (x + t)) :
    z.c (x + -t) + z.c (x + t) ≤ 2*z.c x := by
  have he : z.c (x + -t) + z.c (x + t) = 2*(z.c t*z.c x) := by
    rw [z.ca, z.ca, z.cn, z.sn]
    grind
  have h : 0 ≤ z.c x := by
    apply cancel ht
    rw [Semiring.mul_zero]
    grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right (z.upper t) h
  grind

/-- Linear chord at all ticks of the dyadic quadrant. Doubling the grid
introduces midpoints. The product-to-sum identity bounds each one. -/
theorem Phase.grid (u : Nat) (hu : 2*u = Q) (hu0 : 0 < u)
    (depth j : Nat) (hw : 2^depth * 2^j = u) (k : Nat) (hk : k ≤ 2^depth) :
    (u : R) ≤ (u : R) * z.c ((k * 2^j : Nat) : Int) + ((k * 2^j : Nat) : R) := by
  induction depth generalizing j k with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hw hk
    rcases (show k = 0 ∨ k = 1 by omega) with h|h
    · rw [h, Nat.zero_mul, Int.natCast_zero, z.c0, Semiring.natCast_zero, Semiring.mul_one, Semiring.add_zero]
      exact Std.le_refl _
    · rw [h, Nat.one_mul, hw, z.quarter u hu, Semiring.mul_zero, AddCommMonoid.zero_add]
      exact Std.le_refl _
  | succ depth ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^j), ← Nat.pow_succ] at hw
    rw [Nat.pow_succ] at hk
    let i := k/2
    have hi : i ≤ 2^depth := by omega
    have hl := ih (j+1) hw i hi
    by_cases h : k%2 = 0
    · rw [show k * 2^j = i * 2^(j+1) by
        rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, ← Nat.mul_assoc, show i*2=k by omega]]
      exact hl
    · have hir : i+1 ≤ 2^depth := by omega
      have hr := ih (j+1) hw (i+1) hir
      let l := i*2^(j+1)
      let b := (i+1)*2^(j+1)
      let x := k*2^j
      let t := 2^j
      have hlt : l+t=x := by
        dsimp [l,t,x]
        rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, ← Nat.mul_assoc, ← Nat.succ_mul,
          show (i*2).succ=k by omega]
      have hbt : x+t=b := by
        dsimp [b,x,t]
        rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, ← Nat.mul_assoc, ← Nat.succ_mul,
          show k.succ=(i+1)*2 by omega]
      have hb : b ≤ u := Nat.le_trans (Nat.mul_le_mul_right _ hir) (Nat.le_of_eq hw)
      have hl' : l ≤ u := Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_of_eq hw)
      have hpos : (0:R) < (u:R) := cast_pos hu0
      have nn (w : Nat) (hw' : w ≤ u) (hx : (u:R) ≤ (u:R)*z.c (w:Int) + (w:R)) :
          0 ≤ z.c (w:Int) := by
        apply cancel hpos
        rw [Semiring.mul_zero]
        have := cast_le (R:=R) hw'
        grind
      have hx : (x:Int) + -(t:Int) = (l:Int) := by omega
      have hy : (x:Int) + (t:Int) = (b:Int) := by omega
      have hm := z.mid (x:Int) t (z.branch j (by change 2*t < Q; omega))
        (by rw [hx]; exact nn l hl' hl) (by rw [hy]; exact nn b hb hr)
      rw [hx, hy] at hm
      have hh := OrderedRing.mul_le_mul_of_nonneg_left hm (Std.le_of_lt hpos)
      have hc : (l:R)+(b:R) = (x:R)+(x:R) := by
        rw [← Semiring.natCast_add, ← Semiring.natCast_add, show l+b=x+x by omega]
      change (u:R) ≤ (u:R) * z.c (l:Int) + (l:R) at hl
      change (u:R) ≤ (u:R) * z.c (b:Int) + (b:R) at hr
      change (u:R) ≤ (u:R) * z.c (x:Int) + (x:R)
      clear nn
      grind

theorem Phase.chord {m : Nat} (hQ : Q = 2^(m+1)) (t : Int) (ht : 2*t.natAbs ≤ Q) :
    (Q:R) ≤ (Q:R)*z.c t + 2*(t.natAbs:R) := by
  have hu : 2*2^m = Q := by rw [hQ, Nat.pow_succ, Nat.mul_comm]
  have hh := z.grid (2^m) hu (Nat.pow_pos (by decide)) m 0 (by simp) t.natAbs (by omega)
  have hct : z.c (t.natAbs:Int) = z.c t := by
    by_cases h : 0 ≤ t
    · rw [show (t.natAbs:Int) = t by omega]
    · rw [show (t.natAbs:Int) = -t by omega, z.cn]
  rw [Nat.pow_zero,Nat.mul_one,hct] at hh
  have he : (Q:R) = 2*((2^m:Nat):R) := by
    rw [← hu, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast]
  rw [he]
  grind only

#print axioms Phase.chord
end Shor.Cyclo
