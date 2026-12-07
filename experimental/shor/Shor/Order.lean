import Shor.Postprocess
import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Basic

/-! Exact, certificate-friendly order checking. The optional continued
fraction decoder proposes candidates; it does not assert least order. -/
namespace Shor

def orbit (N a x : Nat) : Nat := a^x % N

/-- The periodicity premise is a modular equation; no Mathlib group is needed. -/
theorem orbit_mod_period (N a r x : Nat) (hr : orbit N a r = 1) :
    orbit N a x = orbit N a (x%r) := by
  have hx := Nat.mod_add_div x r
  have hone : 1 % N = 1 := by
    rw [← hr]
    exact Nat.mod_mod _ _
  unfold orbit at hr ⊢
  calc
    a^x % N = a^(x%r + r*(x/r)) % N := congrArg (fun k => a^k % N) hx.symm
    _ = a^(x%r) % N := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a^r), hr,
        Nat.one_pow, hone, Nat.mul_one, Nat.mod_mod]


theorem powMod_eq_orbit (N a r : Nat) : powMod N a r = orbit N a r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [powMod, ih, orbit, orbit, Nat.pow_succ, Nat.mul_comm (a^r) a,
      Nat.mul_mod a (a^r%N) N, Nat.mod_mod, ← Nat.mul_mod]

structure IsOrder (N a r : Nat) : Prop where
  positive : 0 < r
  period : orbit N a r = 1
  least : ∀ i, 0 < i → i < r → orbit N a i ≠ 1

def checkOrder (N a r : Nat) : Bool :=
  decide (0 < r ∧ powMod N a r = 1) &&
    (List.range r).all (fun i => decide (i = 0 ∨ powMod N a i ≠ 1))

theorem checkOrder_iff (N a r : Nat) : checkOrder N a r = true ↔ IsOrder N a r := by
  simp only [checkOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, powMod_eq_orbit]
  constructor
  · rintro ⟨⟨pos,per⟩, h⟩
    refine ⟨pos,per,fun i hp hi => ?_⟩
    exact (h i hi).resolve_left (by omega)
  · intro h
    refine ⟨⟨h.positive,h.period⟩, fun i hi => ?_⟩
    by_cases hz : i=0
    · exact Or.inl hz
    · exact Or.inr (h.least i (by omega) hi)

theorem IsOrder.dvd_period {N a r q : Nat} (h : IsOrder N a r)
    (hq : orbit N a q = 1) : r ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  apply Decidable.byContradiction
  intro hn
  exact h.least _ (by omega) (Nat.mod_lt _ h.positive)
    ((orbit_mod_period N a r q h.period).symm.trans hq)

theorem orbit_add (N a b c : Nat) :
    orbit N a (b+c) = (orbit N a b * orbit N a c)%N := by
  simp only [orbit, Nat.pow_add]
  exact Nat.mul_mod _ _ _

theorem IsOrder.distinct {N a r : Nat} (h : IsOrder N a r) (b : Nat) (hb : b < r)
    (c : Nat) (hc : c < r) (he : orbit N a b = orbit N a c) : b = c := by
  suffices ordered : ∀ u v : Nat, u ≤ v → v < r →
      orbit N a u = orbit N a v → u = v by
    by_cases hbc : b ≤ c
    · exact ordered b c hbc hc he
    · exact (ordered c b (by omega) hb he.symm).symm
  intro u v huv hv eq
  have yes : orbit N a (u+(r-u)) = 1 := by
    rw [show u+(r-u)=r by omega, h.period]
  have same : orbit N a (u+(r-u)) = orbit N a (v+(r-u)) := by
    rw [orbit_add, orbit_add, eq]
  have reduced : orbit N a (v-u) = orbit N a (v+(r-u)) := by
    rw [show v+(r-u)=(v-u)+r by omega, orbit_add, h.period, Nat.mul_one]
    unfold orbit
    rw [Nat.mod_mod]
  apply Decidable.byContradiction
  intro hn
  exact h.least (v-u) (by omega) (by omega) (reduced.trans (same.symm.trans yes))

/-- The original Shor rounding rule, with the error as two exact integer
bounds. This is not the continued-fraction convergence theorem. -/
def yNear (Q r d : Nat) : Nat := (2*d*Q+r)/(2*r)

theorem yNear_error (Q r d : Nat) (hr : 0<r) :
    ∃ e : Int, (r : Int)*(yNear Q r d : Nat) = (d : Int)*Q+e ∧
      -(r : Int) ≤ 2*e ∧ 2*e ≤ (r : Int) := by
  let t := (2*d*Q+r)%(2*r)
  have ht : t < 2*r := Nat.mod_lt _ (by omega)
  have h : 2*r*yNear Q r d + t = 2*d*Q+r := by
    have h0 := Nat.mod_add_div (2*d*Q+r) (2*r)
    change t + 2*r*yNear Q r d = _ at h0
    omega
  have hi := congrArg Int.ofNat h
  simp only [Int.natCast_mul, Int.natCast_add, Int.ofNat_eq_natCast] at hi
  rw [Int.mul_assoc, Int.mul_assoc] at hi
  refine ⟨(r : Int)*(yNear Q r d : Nat)-(d : Int)*Q, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem yNear_lt (Q r d : Nat) (hd : d<r) (hrQ : r≤Q) :
    yNear Q r d < Q := by
  have hr : 0<2*r := by omega
  rw [yNear, Nat.div_lt_iff_lt_mul hr]
  have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Q (show d+1≤r by omega))
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h
  rw [Nat.mul_assoc 2 d Q, show Q*(2*r) = 2*(r*Q) by ac_rfl]
  omega

theorem yNear_strictMono (Q r d d' : Nat) (hr : 0<r) (hrQ : r≤Q) (hd : d<d') :
    yNear Q r d < yNear Q r d' := by
  rw [yNear, yNear, Nat.lt_iff_add_one_le, ← Nat.add_div_right _ (show 0<2*r by omega)]
  apply Nat.div_le_div_right
  have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Q (show d+1≤d' by omega))
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h
  rw [Nat.mul_assoc 2 d Q, Nat.mul_assoc 2 d' Q]
  omega

/- The general default instance uses choice. On Nat the comparison is decidable. -/
local instance : Std.MinEqOr Nat where
  min_eq_or x y := by
    by_cases h : x ≤ y
    · exact Or.inl (Nat.min_eq_left h)
    · exact Or.inr (Nat.min_eq_right (by omega))

theorem pickPeriod_sound (N a q : Nat) (cs : List Nat)
    (h : pickPeriod N a cs = some q) : q ∈ cs ∧ 0 < q ∧ orbit N a q = 1 := by
  have hm := List.min?_mem h
  simpa only [periodCandidates, List.mem_filter, decide_eq_true_eq, powMod_eq_orbit,
    and_assoc] using hm

/-- Constructive specialization of the direction of List.min?_eq_some_iff we use. -/
private theorem min_of_member_le {r : Nat} {xs : List Nat}
    (hr : r ∈ xs) (hle : ∀ q ∈ xs, r ≤ q) : xs.min? = some r := by
  induction xs with
  | nil => cases hr
  | cons x xs ih =>
    rw [List.min?_cons]
    cases List.mem_cons.mp hr with
    | inl he =>
      subst x
      cases hm : xs.min? with
      | none => rfl
      | some m =>
        have h := hle m (List.mem_cons_of_mem _ (List.min?_mem hm))
        exact congrArg some (Nat.min_eq_left h)
    | inr ht =>
      rw [ih ht (fun q hq => hle q (List.mem_cons_of_mem _ hq))]
      exact congrArg some (Nat.min_eq_right (hle x List.mem_cons_self))

theorem pickPeriod_eq_order (N a r : Nat) (cs : List Nat) (h : IsOrder N a r)
    (hr : r ∈ cs) : pickPeriod N a cs = some r := by
  unfold pickPeriod
  apply min_of_member_le
  · simp [periodCandidates, hr, h.positive, powMod_eq_orbit, h.period]
  · intro q hq
    have ht := (List.mem_filter.mp hq).2
    have hp : 0 < q ∧ orbit N a q = 1 := by
      simpa only [decide_eq_true_eq, powMod_eq_orbit] using ht
    exact Nat.le_of_dvd hp.1 (h.dvd_period hp.2)

#print axioms yNear_error
#print axioms yNear_lt
#print axioms yNear_strictMono
#print axioms checkOrder_iff
#print axioms IsOrder.distinct
#print axioms pickPeriod_eq_order

end Shor
