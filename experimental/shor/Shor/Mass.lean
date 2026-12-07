import Shor.BlockBound
import Shor.GoodBins
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Number of x < Q with x mod r = j, for j < r. -/
def len (Q r j : Nat) : Nat := Q/r + if j < Q%r then 1 else 0

theorem lengths {r j : Nat} (hr : 0 < r) (hrq : r ≤ Q) (hj : j < r) :
    r*(len Q r j - 1) < Q ∧ Q ≤ r*len Q r j+r ∧ r*len Q r j ≤ Q+r ∧
    j+r*(len Q r j - 1) < Q ∧ Q ≤ j+r*len Q r j := by
  have hm := Nat.mod_lt Q hr
  have he := Nat.mod_add_div Q r
  have hp : 1 ≤ Q/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
  have hh : 1 ≤ len Q r j := by unfold len; omega
  have hk : r*(len Q r j-1) + r = r*len Q r j := by
    rw [← Nat.mul_succ, show (len Q r j - 1).succ = len Q r j by omega]
  by_cases h : j < Q%r
  · have hmul : r * len Q r j = r * (Q/r) + r := by rw [len, ite_eq_left h, Nat.mul_add, Nat.mul_one]
    omega
  · have hmul : r * len Q r j = r * (Q/r) := by rw [len, ite_eq_right h, Nat.add_zero]
    omega

theorem total_append (f : Nat → R) (xs ys : List Nat) :
    total f (xs++ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp only [List.nil_append,total,AddCommMonoid.zero_add]
  | cons x xs ih => rw [List.cons_append,total,ih,total,Semiring.add_assoc]

theorem total_map (f : Nat → R) (g : Nat → Nat) (xs : List Nat) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,ih,total]

theorem total_subset {xs ys : List Nat} {f : Nat → R} (hf : ∀ x, 0 ≤ f x)
    (hd : xs.Nodup) (hs : xs ⊆ ys) : total f xs ≤ total f ys := by
  induction xs generalizing ys with
  | nil => exact total_pos ys hf
  | cons x xs ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (hs List.mem_cons_self)
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hsub : xs ⊆ u++v := by
      intro y hy
      have h := List.mem_append.mp (hs (List.mem_cons_of_mem x hy))
      have hn : y ≠ x := fun he => hx (he ▸ hy)
      exact List.mem_append.mpr (h.imp_right (fun t => (List.mem_cons.mp t).resolve_left hn))
    have hh := ih ht hsub
    rw [total_append] at hh
    rw [total_append,total,total, ← Semiring.add_assoc, Semiring.add_comm (total f u) (f x),
      Semiring.add_assoc]
    exact OrderedAdd.add_le_right _ hh

theorem len_sum {r : Nat} (hr : 0 < r) :
    total (fun j => (len Q r j : R)) (List.range r) = (Q:R) := by
  have hm := Nat.mod_lt Q hr
  have hp : List.range r = List.range (Q%r) ++
      (List.range (r-Q%r)).map (fun j => Q%r+j) := by
    rw [← List.range_add,Nat.add_sub_of_le (Nat.le_of_lt hm)]
  have hc : total (fun j => ((if j<Q%r then 1 else 0 : Nat):R)) (List.range r) = ((Q%r:Nat):R) := by
    rw [hp,total_append,total_map]
    have hleft : total (fun j => ((if j<Q%r then 1 else 0 : Nat):R)) (List.range (Q%r)) =
        total (fun _ => (1:R)) (List.range (Q%r)) := by
      exact total_congr (fun j hj => by rw [ite_eq_left (List.mem_range.mp hj), Semiring.natCast_one])
    rw [hleft,total_const,List.length_range,Semiring.mul_one]
    simp only [show ∀ j, ¬ Q%r+j < Q%r by intro j; omega, ite_false, Semiring.natCast_zero,
      total_const, Semiring.mul_zero, Semiring.add_zero]
  simp only [len, Semiring.natCast_add, total_add, total_const, List.length_range, hc]
  rw [Semiring.add_comm, ← Semiring.natCast_mul, ← Semiring.natCast_add, Nat.mod_add_div]

variable (z : Phase R Q)

/-- Born numerator for the r distinct work residues. The probability is
mass / Q², with Q a power of two. No division by r is performed in R. -/
def mass (r y : Nat) : R := total (fun j => block z r y (len Q r j)) (List.range r)
def successMass (N a r : Nat) : R := total (mass z r) (recoveredBins N a Q r)

theorem mass_nonneg (r y : Nat) : 0 ≤ mass z r y := total_pos _ (fun _ => energy_pos z _ _)

theorem mass_bound {m r y d : Nat} (hQ : Q = 2^(m+1)) (hr : 0 < r)
    (hrq : r ≤ Q) (hg : GoodBin Q r d y) :
    ((Q:R)-(r:R))^2 ≤ (4*(r:R))*mass z r y := by
  obtain ⟨e,hy,h1,h2⟩ := hg
  have he : 2*e.natAbs ≤ r := by omega
  have h := total_mono (xs:=List.range r) (f:=fun _ => ((Q:R)-(r:R))^2)
    (g:=fun j => (4*(r:R)*(r:R))*block z r y (len Q r j)) (by
      intro j hj
      obtain ⟨hl,lo,hi,_⟩ := lengths hr hrq (List.mem_range.mp hj)
      exact block_bound z hQ hy he hr hrq hl lo hi)
  rw [total_const,List.length_range,total_scale] at h
  apply cancel (cast_pos (R:=R) hr)
  unfold mass
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm (r:R) (4*(r:R))]
  exact h

theorem event_mass_bound {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) {xs : List Nat} (incl : goodBins Q r ⊆ xs) :
    (phi r:R)*((Q:R)-(r:R))^2 ≤ (4*(r:R))*total (mass z r) xs := by
  have hrq := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) r) (Nat.le_of_lt hs)
  have hh := total_mono (xs:=goodBins Q r) (f:=fun _ => ((Q:R)-(r:R))^2)
    (g:=fun y => (4*(r:R))*mass z r y) (by
      intro y hy
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
      exact mass_bound z hQ h.positive hrq (yNear_error Q r d h.positive))
  rw [total_const, total_scale, show (goodBins Q r).length = phi r by
    simp [goodBins,phi]] at hh
  have hsub := total_subset (mass_nonneg z r) (goodBins_unique h.positive hrq) incl
  have hp : (0:R) ≤ 4*(r:R) :=
    OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 4) (Std.le_of_lt (cast_pos h.positive))
  exact Std.le_trans hh (OrderedRing.mul_le_mul_of_nonneg_left hsub hp)

theorem success_sharp {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) :
    (phi r:R)*((Q:R)-(r:R))^2 ≤ (4*(r:R))*successMass z N a r := by
  exact event_mass_bound z hQ h hs (goodBins_recovered h hs)

theorem success_bound {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) (h2 : 2*r ≤ Q) :
    (phi r:R)*(Q:R)^2 ≤ (16*(r:R))*successMass z N a r := by
  have hl := cast_le (R:=R) h2
  rw [Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2] at hl
  have hsq := square_mono (x:=(Q:R)) (y:=2*((Q:R)-(r:R))) OrderedRing.natCast_nonneg (by grind)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsq
    (show (0:R) ≤ (phi r:R) from OrderedRing.natCast_nonneg)
  have hh := success_sharp z hQ h hs
  grind

#print axioms mass_bound
#print axioms success_sharp
#print axioms success_bound
end Shor.Cyclo
