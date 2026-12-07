import Shor.Probability
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Raise a coordinate by adjoining zero coefficients. -/
def Coord.raise (n : Nat) (x : Coord n) : (k : Nat) → Coord (n+k)
  | 0 => x
  | k+1 => (Coord.raise n x k, Coord.lit (n+k) 0)

theorem Coord.eval_raise (T : Tower R) (n : Nat) (x : Coord n) (k : Nat) :
    eval T (n+k) (Coord.raise n x k) = eval T n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Coord.raise]
    change eval T ((n+k)+1) (_,_) = _
    rw [eval,lit_eval,Ring.intCast_zero,Semiring.mul_zero,Semiring.add_zero]
    exact ih

def Coord.transport {n m : Nat} (h : n = m) (x : Coord n) : Coord m := h ▸ x

theorem Coord.eval_transport (T : Tower R) {n m : Nat} (h : n=m) (x : Coord n) :
    eval T m (transport h x) = eval T n x := by cases h; rfl

/-- A real dyadic cyclotomic element. Different levels and denominators may
represent the same element. Equality of values is mutual comparison. -/
structure RealWord where
  level : Nat
  numerator : Coord level
  exponent : Nat

namespace RealWord
def value (T : Tower R) (x : RealWord) := Coord.eval T x.level x.numerator * T.half^x.exponent

def lessEq (x y : RealWord) : Bool :=
  let n := x.level + y.level
  let a := Coord.raise x.level x.numerator y.level
  let b := Coord.transport (Nat.add_comm y.level x.level) (Coord.raise y.level y.numerator x.level)
  Coord.le n (Coord.times n a (Coord.lit n ((2^y.exponent : Nat) : Int)))
    (Coord.times n b (Coord.lit n ((2^x.exponent : Nat) : Int)))

theorem lessEq_spec (T : Tower R) (x y : RealWord) :
    lessEq x y = true ↔ value T x ≤ value T y := by
  unfold lessEq
  dsimp only
  rw [Coord.le_spec T, Coord.times_eval, Coord.times_eval, Coord.lit_eval, Coord.lit_eval,
    Coord.eval_raise, Coord.eval_transport, Coord.eval_raise, Ring.intCast_natCast, Ring.intCast_natCast]
  let p : R := ((2^x.exponent:Nat):R)
  let q : R := ((2^y.exponent:Nat):R)
  have hp : 0 < p := cast_pos (Nat.pow_pos (by decide))
  have hq : 0 < q := cast_pos (Nat.pow_pos (by decide))
  have hxy := OrderedRing.mul_pos hp hq
  have hx : (p*q)*value T x = Coord.eval T x.level x.numerator*q := by
    have hi : p*T.half^x.exponent = 1 := T.dyadic_inverse _
    unfold value
    calc
      _ = (p*T.half^x.exponent)*(Coord.eval T x.level x.numerator*q) := by grind
      _ = _ := by rw [hi,Semiring.one_mul]
  have hy : (p*q)*value T y = Coord.eval T y.level y.numerator*p := by
    have hi : q*T.half^y.exponent = 1 := T.dyadic_inverse _
    unfold value
    calc
      _ = (q*T.half^y.exponent)*(Coord.eval T y.level y.numerator*p) := by grind
      _ = _ := by rw [hi,Semiring.one_mul]
  rw [← hx,← hy]
  exact ⟨cancel hxy,fun h => OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hxy)⟩

/-- Non-canonical encodings are compared by value. -/
theorem equal_iff (T : Tower R) (x y : RealWord) :
    (lessEq x y && lessEq y x) = true ↔ value T x = value T y := by
  rw [Bool.and_eq_true,lessEq_spec T,lessEq_spec T]
  exact ⟨fun h => Std.le_antisymm h.1 h.2,fun h => ⟨Std.le_of_eq h,Std.le_of_eq h.symm⟩⟩
end RealWord

/-- A general construction in any algebraic ordered extension supplying
positive square roots. This closure is required only of the ambient model. -/
def radicals (root : R → R) : Nat → R
  | 0 => 0
  | n+1 => root (2+radicals root n)

def fromRoots (half : R) (hh : 2*half=1) (root : R → R)
    (hroot : ∀ x, 0 < x → 0 < root x ∧ root x*root x = x) : Tower R :=
  let pos : ∀ n, 0 < 2+radicals root n := by
    intro n
    induction n with
    | zero => rw [radicals]; grind
    | succ n ih =>
      rw [radicals]
      have := (hroot _ ih).1
      grind
  { half := half
    dyadic := hh
    t := radicals root
    base := rfl
    sq := fun n => (hroot _ (pos n)).2
    pos := fun n => (hroot _ (pos n)).1 }

#print axioms RealWord.lessEq_spec
#print axioms fromRoots
end Shor.Cyclo
