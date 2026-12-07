import Shor.Normalize
import Shor.Compare
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Exactly the fibre of a distinct work label. Each x in it has a unique
index k = x/r since j < r. -/
theorem fibre_iff {N a r j x : Nat} (h : IsOrder N a r) (hrq : r ≤ Q) (hj : j < r) :
    (x < Q ∧ orbit N a x = orbit N a j) ↔
    ∃ k, k < len Q r j ∧ x = j + r*k := by
  have hr := h.positive
  obtain ⟨_,_,_,hmax,hmin⟩ := lengths hr hrq hj
  constructor
  · rintro ⟨hx,he⟩
    rw [orbit_mod_period N a r x h.period] at he
    have hres := h.distinct _ (Nat.mod_lt _ hr) _ hj he
    have hx' := Nat.mod_add_div x r
    rw [hres] at hx'
    refine ⟨x/r, ?_, hx'.symm⟩
    by_cases hb : x/r < len Q r j
    · exact hb
    · have := Nat.mul_le_mul_left r (Nat.le_of_not_lt hb)
      omega
  · rintro ⟨k,hk,rfl⟩
    have := Nat.mul_le_mul_left r (show k ≤ len Q r j-1 by omega)
    refine ⟨by omega, ?_⟩
    rw [orbit_mod_period N a r (j+r*k) h.period,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

variable (z : Phase R Q)

/-- Unscaled squared amplitude at work label a^j, including its initial
phase. The phase character has order 2Q, hence the factor 2. -/
def fibreEnergy (r y j : Nat) : R :=
  energy z (len Q r j) (fun k => 2*((j+r*k:Nat):Int)*y)

theorem fibreEnergy_eq (r y j : Nat) :
    fibreEnergy z r y j = block z r y (len Q r j) := by
  have ht (k : Nat) : 2*((j+r*k:Nat):Int)*y = 2*(r:Int)*y*k + 2*(j:Int)*y := by
    rw [Int.natCast_add,Int.natCast_mul]
    grind
  unfold fibreEnergy block
  simp only [ht]
  exact energy_shift z _ (fun k => 2*(r:Int)*y*k) _

/-- invQ is the dyadic scalar 1/Q. The numerator sums over work labels. -/
def prob (invQ : R) (r y : Nat) : R :=
  invQ^2 * total (fibreEnergy z r y) (List.range r)

def successProb (invQ : R) (N a r : Nat) : R :=
  total (prob z invQ r) (recoveredBins N a Q r)

theorem prob_eq (invQ : R) (r y : Nat) :
    prob z invQ r y = invQ^2 * mass z r y := by
  unfold prob mass
  simp only [show fibreEnergy z r y = (fun j => block z r y (len Q r j)) from
    funext (fibreEnergy_eq z r y)]

theorem prob_sum (invQ : R) (r : Nat) (xs : List Nat) :
    total (prob z invQ r) xs = invQ^2 * total (mass z r) xs := by
  rw [← total_scale]
  exact total_congr (fun y _ => prob_eq z invQ r y)

theorem prob_nonneg (invQ : R) (r y : Nat) : 0 ≤ prob z invQ r y := by
  rw [prob_eq]
  exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg (mass_nonneg z r y)

theorem sum_prob {m r : Nat} (hQ : Q = 2^m) (hr : 0 < r) (hrq : r ≤ Q)
    {invQ : R} (hi : (Q:R)*invQ = 1) :
    total (prob z invQ r) (List.range Q) = 1 := by
  rw [prob_sum, mass_total z hQ hr hrq]
  calc
    _ = ((Q:R)*invQ)*((Q:R)*invQ) := by grind
    _ = 1 := by rw [hi,Semiring.mul_one]

theorem event_prob_bound {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) {invQ : R} (hi : (Q:R)*invQ = 1)
    {xs : List Nat} (incl : goodBins Q r ⊆ xs) :
    (phi r:R)*(1-(r:R)*invQ)^2 ≤ (4*(r:R))*total (prob z invQ r) xs := by
  rw [prob_sum]
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (event_mass_bound z hQ h hs incl)
    (OrderedRing.sq_nonneg (a:=invQ))
  change invQ^2*((phi r:R)*((Q:R)-(r:R))^2) ≤ invQ^2*(4*(r:R)*total (mass z r) xs) at hh
  rw [show (1:R)-(r:R)*invQ = ((Q:R)-(r:R))*invQ by grind]
  grind

theorem successProb_ge {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) {invQ : R} (hi : (Q:R)*invQ = 1) :
    (phi r:R)*(1-(r:R)*invQ)^2 ≤ (4*(r:R))*successProb z invQ N a r := by
  exact event_prob_bound z hQ h hs hi (goodBins_recovered h hs)

theorem successProb_ge_simple {m N a r : Nat} (hQ : Q = 2^(m+1)) (h : IsOrder N a r)
    (hs : r^2 < Q) (h2 : 2*r ≤ Q) {invQ : R} (hi : (Q:R)*invQ = 1) :
    (phi r:R) ≤ (16*(r:R))*successProb z invQ N a r := by
  unfold successProb
  rw [prob_sum]
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (success_bound z hQ h hs h2)
    (OrderedRing.sq_nonneg (a:=invQ))
  unfold successMass at hh
  calc
    _ = invQ^2*((phi r:R)*(Q:R)^2) := by
      calc
        _ = (phi r:R)*((Q:R)*invQ)*((Q:R)*invQ) := by rw [hi,Semiring.mul_one,Semiring.mul_one]
        _ = _ := by grind
    _ ≤ _ := Std.le_trans hh (Std.le_of_eq (by grind))

theorem Tower.dyadic_inverse (T : Tower R) (m : Nat) :
    ((2^m:Nat):R)*T.half^m = 1 := by
  induction m with
  | zero => rw [Nat.pow_zero,Semiring.natCast_one,Semiring.pow_zero,Semiring.mul_one]
  | succ m ih =>
    rw [Nat.pow_succ, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2,Semiring.pow_succ]
    calc
      _ = (((2^m:Nat):R)*T.half^m)*(2*T.half) := by grind
      _ = 1 := by rw [ih,T.dyadic,Semiring.mul_one]

/-- Distribution and lower bounds for every ordered realization of the
dyadic radical tower. Q = 2^(m+1), with m starting at zero. -/
theorem shor_probability (T : Tower R) {N a m : Nat} (hn : 1 < N) (ha : a.Coprime N)
    (hq : N^2 ≤ 2^(m+1)) :
    ∃ (r : Nat) (w : Phase R (2^(m+1))), IsOrder N a r ∧ r < N ∧ 2*w.c 1 = T.t m ∧
      (∀ y, 0 ≤ prob w (T.half^(m+1)) r y) ∧
      total (prob w (T.half^(m+1)) r) (List.range (2^(m+1))) = 1 ∧
      (phi r:R)*(1-(r:R)*T.half^(m+1))^2 ≤
        (4*(r:R))*successProb w (T.half^(m+1)) N a r ∧
      (phi r:R) ≤ (16*(r:R))*successProb w (T.half^(m+1)) N a r := by
  obtain ⟨r,h,hl⟩ := exists_order_lt hn ha
  obtain ⟨hs,h2⟩ := order_bounds h.positive hl hq
  obtain ⟨w,hw⟩ := T.phase m
  have hi := T.dyadic_inverse (m+1)
  exact ⟨r,w,h,hl,hw,prob_nonneg w _ r,
    sum_prob w rfl h.positive (by omega) hi,successProb_ge w rfl h hs hi,
    successProb_ge_simple w rfl h hs h2 hi⟩

#print axioms fibre_iff
#print axioms sum_prob
#print axioms successProb_ge
#print axioms successProb_ge_simple
#print axioms shor_probability
end Shor.Cyclo
