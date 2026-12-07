import Shor.PhaseOrder
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- A square root of the preceding generator, with the positive real branch.
No sine, cosine, or other analytic function occurs in this data. -/
structure Step (z : Phase R Q) where
  u : R
  v : R
  pos : 0 < u
  norm : u*u+v*v = 1
  re : u*u-v*v = z.c 1
  im : 2*u*v = z.s 1

/-- The first generator is i. -/
def fourth (R : Type) [CommRing R] [LT R] : Phase R 2 where
  c x := if x%4=0 then 1 else if x%4=2 then -1 else 0
  s x := if x%4=1 then 1 else if x%4=3 then -1 else 0
  c0 := by simp
  s0 := by simp
  cn x := by grind
  sn x := by grind
  ca x y := by
    have hm (t : Int) : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rw [Int.add_emod]
    rcases hm x with hx|hx|hx|hx <;> rcases hm y with hy|hy|hy|hy <;>
      rw [hx,hy] <;> simp <;> grind
  sa x y := by
    have hm (t : Int) : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rw [Int.add_emod]
    rcases hm x with hx|hx|hx|hx <;> rcases hm y with hy|hy|hy|hy <;>
      rw [hx,hy] <;> simp <;> grind
  half := by simp
  halfS := by simp
  branch j hj := by have := Nat.pow_pos (n:=j) (by decide : 0<2); omega

variable {z : Phase R Q} (w : Step z)

def Step.c (x : Int) := if x%2 = 0 then z.c (x/2) else z.c (x/2)*w.u-z.s (x/2)*w.v
def Step.s (x : Int) := if x%2 = 0 then z.s (x/2) else z.s (x/2)*w.u+z.c (x/2)*w.v

theorem Step.c_even (x : Int) (h : x%2=0) : w.c x = z.c (x/2) := by rw [Step.c,ite_eq_left h]
theorem Step.s_even (x : Int) (h : x%2=0) : w.s x = z.s (x/2) := by rw [Step.s,ite_eq_left h]
theorem Step.c_odd (x : Int) (h : x%2≠0) :
    w.c x = z.c (x/2)*w.u-z.s (x/2)*w.v := by rw [Step.c,ite_eq_right h]
theorem Step.s_odd (x : Int) (h : x%2≠0) :
    w.s x = z.s (x/2)*w.u+z.c (x/2)*w.v := by rw [Step.s,ite_eq_right h]

theorem Step.plus (x y : Int) :
    w.c (x+y) = w.c x*w.c y-w.s x*w.s y ∧ w.s (x+y) = w.s x*w.c y+w.c x*w.s y := by
  by_cases hx : x%2=0
  · rw [w.c_even x hx,w.s_even x hx]
    by_cases hy : y%2=0
    · rw [w.c_even y hy,w.s_even y hy,w.c_even (x+y) (by omega),w.s_even (x+y) (by omega),
        show (x+y)/2=x/2+y/2 by omega,z.ca,z.sa]
      exact ⟨rfl,rfl⟩
    · rw [w.c_odd y hy,w.s_odd y hy,w.c_odd (x+y) (by omega),w.s_odd (x+y) (by omega),
        show (x+y)/2=x/2+y/2 by omega,z.ca,z.sa]
      grind
  · rw [w.c_odd x hx,w.s_odd x hx]
    by_cases hy : y%2=0
    · rw [w.c_even y hy,w.s_even y hy,w.c_odd (x+y) (by omega),w.s_odd (x+y) (by omega),
        show (x+y)/2=x/2+y/2 by omega,z.ca,z.sa]
      grind
    · rw [w.c_odd y hy,w.s_odd y hy,w.c_even (x+y) (by omega),w.s_even (x+y) (by omega),
        show (x+y)/2=x/2+y/2+1 by omega,z.ca (x/2+y/2) 1,z.sa (x/2+y/2) 1,z.ca,z.sa,← w.re,← w.im]
      grind

theorem Step.negate (x : Int) : w.c (-x) = w.c x ∧ w.s (-x) = -w.s x := by
  by_cases hx : x%2=0
  · rw [w.c_even x hx,w.s_even x hx,w.c_even (-x) (by omega),w.s_even (-x) (by omega),
      show (-x)/2 = -(x/2) by omega,z.cn,z.sn]
    exact ⟨rfl,rfl⟩
  · rw [w.c_odd x hx,w.s_odd x hx,w.c_odd (-x) (by omega),w.s_odd (-x) (by omega),
      show (-x)/2 = -(x/2+1) by omega,z.cn,z.sn,z.ca,z.sa,← w.re,← w.im]
    have h := w.norm
    grind

def Step.lift : Phase R (Q*2) where
  c := w.c
  s := w.s
  c0 := by rw [w.c_even 0 (by decide)]; exact z.c0
  s0 := by rw [w.s_even 0 (by decide)]; exact z.s0
  cn x := (w.negate x).1
  sn x := (w.negate x).2
  ca x y := (w.plus x y).1
  sa x y := (w.plus x y).2
  half := by rw [w.c_even _ (by omega),show ((Q*2:Nat):Int)/2 = Q by omega, z.half]
  halfS := by rw [w.s_even _ (by omega),show ((Q*2:Nat):Int)/2 = Q by omega,z.halfS]
  branch j h := by
    cases j with
    | zero =>
      change 0 < w.c 1
      rw [w.c_odd 1 (by decide),show (1:Int)/2=0 by decide,z.c0,z.s0]
      have := w.pos
      grind
    | succ j =>
      rw [Nat.pow_succ] at h ⊢
      rw [w.c_even _ (by omega),show ((2^j*2:Nat):Int)/2 = ((2^j:Nat):Int) by omega]
      exact z.branch j (by omega)

#print axioms Step.lift
end Shor.Cyclo
