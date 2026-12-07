import Shor.Dyadic
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- The ordered dyadic radical embedding. At level n, t n is the sum
of a primitive root of order 2^(n+2) and its inverse. -/
structure Tower (R : Type) [CommRing R] [LT R] where
  half : R
  dyadic : 2 * half = 1
  t : Nat → R
  base : t 0 = 0
  sq : ∀ n, t (n+1) * t (n+1) = 2 + t n
  pos : ∀ n, 0 < t (n+1)

variable (T : Tower R)

/-- 2−t_n is a unit over the dyadics by a finite norm recursion. -/
def Tower.invMinus : Nat → R
  | 0 => T.half
  | n+1 => (2 + T.t (n+1)) * Tower.invMinus n

theorem Tower.invMinus_spec (n : Nat) : (2-T.t n)*T.invMinus n = 1 := by
  induction n with
  | zero => rw [Tower.invMinus,T.base]; have := T.dyadic; grind
  | succ n ih =>
    rw [Tower.invMinus, ← Semiring.mul_assoc,
      show (2-T.t (n+1))*(2+T.t (n+1)) = 2-T.t n by have := T.sq n; grind]
    exact ih

theorem Tower.invNext (n : Nat) : ∃ d : R, T.t (n+1)*d = 1 := by
  cases n with
  | zero =>
    refine ⟨T.t 1*T.half, ?_⟩
    rw [← Semiring.mul_assoc,T.sq 0,T.base,Semiring.add_zero,T.dyadic]
  | succ n =>
    refine ⟨T.t (n+2)*((2-T.t (n+1))*T.invMinus n), ?_⟩
    rw [← Semiring.mul_assoc,T.sq (n+1),← Semiring.mul_assoc,
      show (2+T.t (n+1))*(2-T.t (n+1)) = 2-T.t n by have := T.sq n; grind]
    exact T.invMinus_spec n

private theorem root_laws {p q u v : R} (hpq : p*p+q*q=1)
    (hu : 2*u*u=1+p) (hv : 2*u*v=q) (hp : 0 < u) :
    u*u+v*v=1 ∧ u*u-v*v=p := by
  have hmul : (2*u)*(2*u)*(u*u+v*v) = (2*u)*(2*u)*1 := by
    calc
      _ = (2*u*u)*(2*u*u) + (2*u*v)*(2*u*v) := by grind
      _ = (1+p)*(1+p) + q*q := by rw [hu,hv]
      _ = _ := by grind
  have ht : 0 < 2*u := OrderedRing.mul_pos (by grind) hp
  have hy := OrderedRing.mul_pos ht ht
  have h : u*u+v*v=1 := Std.le_antisymm
    (cancel hy (by rw [hmul]; exact Std.le_refl _))
    (cancel hy (by rw [hmul]; exact Std.le_refl _))
  grind

/-- The character exists at every level of the radical tower. Even indices
are the preceding character. The formula for v uses no field division. -/
theorem Tower.phase (m : Nat) : ∃ z : Phase R (2^(m+1)), 2*z.c 1 = T.t m := by
  induction m with
  | zero =>
    refine ⟨fourth R, ?_⟩
    change (2:R)*0 = T.t 0
    rw [T.base,Semiring.mul_zero]
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨d,hd⟩ := T.invNext m
    let u := T.t (m+1)*T.half
    let v := z.s 1*d
    have hh := T.dyadic
    have hu : 2*u = T.t (m+1) := by unfold u; grind
    have hp : 0 < u := by have := T.pos m; grind
    have hs : 2*u*u = 1+z.c 1 := by
      have ht : (2*u)*(2*u) = 2+2*z.c 1 := by rw [hu,hz,T.sq]
      grind
    have hv : 2*u*v = z.s 1 := by
      rw [hu]
      unfold v
      rw [CommSemiring.mul_comm (z.s 1), ← Semiring.mul_assoc, hd,Semiring.one_mul]
    obtain ⟨hn,hr⟩ := root_laws (z.unit 1) hs hv hp
    let w : Step z := ⟨u,v,hp,hn,hr,hv⟩
    rw [Nat.pow_succ 2 (m+1)]
    refine ⟨w.lift, ?_⟩
    change 2*w.c 1 = _
    rw [w.c_odd _ (by decide),show (1:Int)/2=0 by decide,z.c0,z.s0]
    change 2*((1:R)*u-0*v) = _
    grind

#print axioms Tower.phase
end Shor.Cyclo
