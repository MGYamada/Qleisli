import Shor.Radicals
import Shor.BlockBound
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Integer coordinates A+B t_(n+1). Signs do not depend on the common
positive power-of-two denominator. No floating-point or oracle calls. -/
abbrev Coord : Nat → Type
  | 0 => Int
  | n+1 => Coord n × Coord n

namespace Coord

def lit : (n : Nat) → Int → Coord n
  | 0, x => x
  | n+1, x => (lit n x,lit n 0)

def gen : (n : Nat) → Coord n
  | 0 => (0:Int)
  | n+1 => (lit n 0,lit n 1)

def plus : (n : Nat) → Coord n → Coord n → Coord n
  | 0, x,y => (x:Int) + (y:Int)
  | n+1, (a,b), (c,d) => (plus n a c,plus n b d)

def neg : (n : Nat) → Coord n → Coord n
  | 0,x => -(x:Int)
  | n+1,(a,b) => (neg n a,neg n b)

def times : (n : Nat) → Coord n → Coord n → Coord n
  | 0, x,y => (x:Int) * (y:Int)
  | n+1, (a,b),(c,d) =>
    (plus n (times n a c) (times n (plus n (lit n 2) (gen n)) (times n b d)),
     plus n (times n a d) (times n b c))

def delta (n : Nat) (a b : Coord n) :=
  plus n (times n a a) (neg n (times n (plus n (lit n 2) (gen n)) (times n b b)))

def nn : (n : Nat) → Coord n → Bool
  | 0,x => decide (0 ≤ (x:Int))
  | n+1,(a,b) =>
    if nn n a then
      if nn n b then true else nn n (delta n a b)
    else
      if nn n b then nn n (neg n (delta n a b)) else false

/-- Comparison after common-denominator alignment. -/
def le (n : Nat) (x y : Coord n) : Bool := nn n (plus n y (neg n x))

variable (T : Tower R)
def eval : (n : Nat) → Coord n → R
  | 0,x => ((x:Int):R)
  | n+1,(a,b) => eval n a + T.t (n+1)*eval n b

theorem lit_eval (n : Nat) (x : Int) : eval T n (lit n x) = (x:R) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [lit,eval,ih,ih,Ring.intCast_zero, Semiring.mul_zero,Semiring.add_zero]

theorem gen_eval (n : Nat) : eval T n (gen n) = T.t n := by
  cases n with
  | zero => exact (Ring.intCast_zero (α:=R)).trans T.base.symm
  | succ n =>
    rw [gen,eval,lit_eval,lit_eval,Ring.intCast_zero,Ring.intCast_one]
    grind

theorem plus_eval (n : Nat) (x y : Coord n) :
    eval T n (plus n x y) = eval T n x + eval T n y := by
  induction n with
  | zero => exact Ring.intCast_add (α:=R) (x:Int) (y:Int)
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    simp only [plus,eval,ih]
    grind

theorem neg_eval (n : Nat) (x : Coord n) :
    eval T n (neg n x) = -eval T n x := by
  induction n with
  | zero => exact Ring.intCast_neg (α:=R) (x:Int)
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    simp only [neg,eval,ih]
    grind

theorem times_eval (n : Nat) (x y : Coord n) :
    eval T n (times n x y) = eval T n x * eval T n y := by
  induction n with
  | zero => exact Ring.intCast_mul (α:=R) (x:Int) (y:Int)
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    simp only [times,eval,plus_eval,ih,lit_eval,gen_eval]
    rw [show ((2:Int):R) = 2 from Ring.intCast_ofNat 2, ← T.sq]
    grind

theorem delta_eval (n : Nat) (a b : Coord n) :
    eval T n (delta n a b) = (eval T n a)^2 - (T.t (n+1)*eval T n b)^2 := by
  simp only [delta,plus_eval,neg_eval,times_eval,lit_eval,gen_eval]
  rw [show ((2:Int):R) = 2 from Ring.intCast_ofNat 2, ← T.sq]
  grind

private theorem square_iff {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 ≤ b^2 ↔ a ≤ b := by
  refine ⟨fun hh => Std.not_lt.mp (fun hn => ?_), square_mono ha⟩
  have hp := OrderedRing.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  grind

theorem nn_spec (n : Nat) (x : Coord n) : nn n x = true ↔ 0 ≤ eval T n x := by
  induction n with
  | zero =>
    change decide (0 ≤ (x:Int)) = true ↔ (0:R) ≤ ((x:Int):R)
    rw [decide_eq_true_eq]
    exact ⟨OrderedRing.nonneg_intCast_of_nonneg _,fun h =>
      OrderedRing.le_of_intCast_le_intCast (R:=R) 0 _ (by rw [Ring.intCast_zero]; exact h)⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    rw [nn,eval]
    by_cases ha : nn n a = true <;> by_cases hb : nn n b = true
    · rw [ite_eq_left ha,ite_eq_left hb]
      have hp := OrderedRing.mul_nonneg (Std.le_of_lt (T.pos n)) ((ih b).mp hb)
      have := (ih a).mp ha
      grind
    · rw [ite_eq_left ha,ite_eq_right hb,ih,delta_eval]
      have hp := OrderedRing.mul_neg_of_pos_of_neg (T.pos n) (Std.not_le.mp (mt (ih b).mpr hb))
      have he := square_iff (show 0 ≤ -(T.t (n+1)*eval T n b) by grind) ((ih a).mp ha)
      grind
    · rw [ite_eq_right ha,ite_eq_left hb,ih,neg_eval,delta_eval]
      have hp := OrderedRing.mul_nonneg (Std.le_of_lt (T.pos n)) ((ih b).mp hb)
      have hn := Std.not_le.mp (mt (ih a).mpr ha)
      have he := square_iff (show 0 ≤ -eval T n a by grind) hp
      grind
    · rw [ite_eq_right ha,ite_eq_right hb]
      have hp := OrderedRing.mul_neg_of_pos_of_neg (T.pos n) (Std.not_le.mp (mt (ih b).mpr hb))
      have hn := Std.not_le.mp (mt (ih a).mpr ha)
      grind

theorem le_spec (n : Nat) (x y : Coord n) :
    le n x y = true ↔ eval T n x ≤ eval T n y := by
  rw [le,nn_spec T,plus_eval,neg_eval]
  grind
end Coord
#print axioms Coord.le_spec
end Shor.Cyclo
