import Shor.PhaseOrder
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def total (f : Nat → R) : List Nat → R
  | [] => 0
  | x::xs => f x + total f xs

theorem total_congr {f g : Nat → R} {xs : List Nat} (h : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem total_const (a : R) (xs : List Nat) :
    total (fun _ => a) xs = (xs.length:R)*a := by
  induction xs with
  | nil => rw [total, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
  | cons x xs ih =>
    rw [total,ih,List.length_cons,Semiring.natCast_succ]
    grind

theorem total_scale (a : R) (f : Nat → R) (xs : List Nat) :
    total (fun x => a*f x) xs = a*total f xs := by
  induction xs with
  | nil => rw [total,total,Semiring.mul_zero]
  | cons x xs ih => rw [total,total,ih,Semiring.left_distrib]

theorem total_add (f g : Nat → R) (xs : List Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rw [total,total,total,Semiring.add_zero]
  | cons x xs ih =>
    rw [total,total,total,ih]
    grind

theorem total_comm (f : Nat → Nat → R) (xs ys : List Nat) :
    total (fun i => total (f i) ys) xs = total (fun j => total (fun i => f i j) xs) ys := by
  induction xs with
  | nil =>
    simp only [total]
    rw [total_const, Semiring.mul_zero]
  | cons x xs ih =>
    simp only [total]
    rw [ih, total_add]

theorem total_mono {f g : Nat → R} {xs : List Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    exact OrderedAdd.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem total_nat (f : Nat → Nat) (xs : List Nat) :
    total (fun j => (f j : R)) xs = (((xs.map f).sum:Nat):R) := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero]
  | cons x xs ih =>
    rw [total, List.map_cons, List.sum_cons, Semiring.natCast_add, ih]

theorem total_pos {f : Nat → R} (xs : List Nat) (h : ∀ j, 0 ≤ f j) :
    0 ≤ total f xs := by
  have hh := total_mono (xs:=xs) (f:=fun _ => (0:R)) (g:=f) (fun j _ => h j)
  rw [total_const, Semiring.mul_zero] at hh
  exact hh

variable (z : Phase R Q)

def energy (L : Nat) (t : Nat → Int) : R :=
  (total (fun j => z.c (t j)) (List.range L))^2 +
  (total (fun j => z.s (t j)) (List.range L))^2

theorem energy_pos (L : Nat) (t : Nat → Int) : 0 ≤ energy z L t := by
  unfold energy
  have h := OrderedAdd.add_le_add (OrderedRing.sq_nonneg (a:=total (fun j => z.c (t j)) (List.range L)))
    (OrderedRing.sq_nonneg (a:=total (fun j => z.s (t j)) (List.range L)))
  rwa [Semiring.add_zero] at h

theorem energy_expand (L : Nat) (t : Nat → Int) :
    energy z L t =
      total (fun i => total (fun j => z.c (t i + -t j)) (List.range L)) (List.range L) := by
  have h (i j : Nat) : z.c (t i + -t j) = z.c (t i)*z.c (t j) + z.s (t i)*z.s (t j) := by
    rw [z.ca,z.cn,z.sn]
    grind
  have hh (f : Nat → R) (xs : List Nat) :
      total (fun i => f i * total f xs) xs = (total f xs)^2 := by
    calc
      _ = total (fun i => total f xs * f i) xs := total_congr (fun i _ => CommSemiring.mul_comm _ _)
      _ = _ := by rw [total_scale]; grind
  simp only [h, total_add, total_scale]
  unfold energy
  rw [hh (fun i => z.c (t i)), hh (fun i => z.s (t i))]

theorem energy_shift (L : Nat) (t : Nat → Int) (b : Int) :
    energy z L (fun j => t j + b) = energy z L t := by
  rw [energy_expand,energy_expand]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  rw [show t i+b + -(t j+b) = t i + -t j by omega]

/-- Squared modulus of the geometric sum, without the common 1/Q². -/
def block (r y L : Nat) : R := energy z L (fun j => 2*(r:Int)*y*j)

def offset (L j : Nat) : Int := 2*(j:Int)+1-L

theorem centered {r y d : Nat} {e : Int} (he : (r:Int)*y = (d:Int)*Q+e) (L : Nat) :
    block z r y L = energy z L (fun j => e*offset L j) := by
  have ht (j : Nat) : 2*(r:Int)*y*j = 2*e*j + 2*(Q:Int)*((d*j:Nat):Int) := by
    rw [Int.mul_assoc 2 (r:Int), he, Int.natCast_mul]
    grind
  have hv (j : Nat) : e*offset L j = 2*e*j + e*(1-(L:Int)) := by
    unfold offset
    grind
  unfold block
  simp only [ht, hv]
  rw [energy_shift z L (fun j => 2*e*j) (e*(1-(L:Int)))]
  unfold energy
  simp only [(z.period _ _).1,(z.period _ _).2]

end Shor.Cyclo
