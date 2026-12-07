import Shor.Legendre
namespace Shor

/-- The good-bin condition in integer coordinates. -/
def GoodBin (Q r d y : Nat) : Prop :=
  ∃ e : Int, (r : Int)*y = (d : Int)*Q + e ∧ -(r : Int) ≤ 2*e ∧ 2*e ≤ (r : Int)

theorem exists_convergent_eq {Q r d y : Nat} (hr : 0 < r) (hc : d.Coprime r)
    (hg : GoodBin Q r d y) (hs : r^2 < Q) :
    (d,r) ∈ cfPairs (Q+1) y Q 0 1 1 0 := by
  obtain ⟨e,he,hl,hu⟩ := hg
  have hb : 2*e.natAbs ≤ r := by omega
  have hsmall := Nat.mul_le_mul_right r hb
  rw [Nat.pow_two] at hs
  have he' : ((r*y : Nat) : Int) = ((d*Q : Nat) : Int)+e := by
    simpa only [Int.natCast_mul] using he
  apply legendre_nat (E := e.natAbs) hr hc _ _ (by omega)
  · rw [Nat.mul_comm y r, Nat.mul_comm Q d]
    omega
  · rw [Nat.mul_comm y r, Nat.mul_comm Q d]
    omega

def denominators (Q y : Nat) := cfDenominators (Q+1) y Q 1 0

theorem denominator_of_good {Q r d y : Nat} (hr : 0 < r) (hc : d.Coprime r)
    (hg : GoodBin Q r d y) (hs : r^2 < Q) : r ∈ denominators Q y := by
  unfold denominators
  rw [← cfPairs_den (Q+1) y Q 0 1 1 0]
  exact List.mem_map_of_mem (f := Prod.snd) (exists_convergent_eq hr hc hg hs)

/-- The GitHub decoder includes the convergent 0/1, even when y=0. -/
def postprocess (N a Q y : Nat) : Nat :=
  (pickPeriod N a (denominators Q y)).getD 0

theorem isLeast_candidates {N a r d Q y : Nat} (h : IsOrder N a r)
    (hc : d.Coprime r) (hg : GoodBin Q r d y) (hs : r^2 < Q) :
    let cs := periodCandidates N a (denominators Q y)
    r ∈ cs ∧ ∀ q ∈ cs, r ≤ q := by
  constructor
  · refine List.mem_filter.mpr ⟨denominator_of_good h.positive hc hg hs, ?_⟩
    simp [powMod_eq_orbit, h.positive, h.period]
  · intro q hq
    have hp : 0 < q ∧ orbit N a q = 1 := by
      simpa only [decide_eq_true_eq, powMod_eq_orbit] using (List.mem_filter.mp hq).2
    exact Nat.le_of_dvd hp.1 (h.dvd_period hp.2)

theorem postprocess_good {N a r d Q y : Nat} (h : IsOrder N a r)
    (hc : d.Coprime r) (hg : GoodBin Q r d y) (hs : r^2 < Q) :
    postprocess N a Q y = r := by
  unfold postprocess
  rw [pickPeriod_eq_order N a r _ h (denominator_of_good h.positive hc hg hs)]
  rfl

theorem measuredCandidates_near {Q r d bound : Nat} (hr : 1 < r)
    (hd : d < r) (hc : d.Coprime r) (hs : r^2 < Q) (hb : r ≤ bound) :
    r ∈ measuredCandidates (yNear Q r d) Q bound := by
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by
    by_cases hz : d = 0
    · rw [hz, Nat.coprime_zero_left] at hc
      omega
    · omega
  have hq := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) r) (Nat.le_of_lt hs)
  have ht := yNear_lt Q r d hd hq
  have hp := yNear_strictMono Q r 0 d hr0 hq hd0
  rw [measuredCandidates, ite_eq_right (by omega)]
  exact List.mem_filter.mpr ⟨denominator_of_good hr0 hc (yNear_error Q r d hr0) hs,
    decide_eq_true hb⟩

theorem factorFromMeasurement_near {N a r d Q bound : Nat} (hN : 1 < N)
    (h : IsOrder N a r) (hd : d < r) (hc : d.Coprime r) (hs : r^2 < Q)
    (hb : r ≤ bound) (heven : r%2 = 0) (hm1 : orbit N a (r/2) ≠ N-1) :
    factorFromMeasurement N a (yNear Q r d) Q bound =
      some (orderFactor N a r, N / orderFactor N a r) :=
  factorFromMeasurement_of_order hN h heven hm1
    (measuredCandidates_near (by have := h.positive; omega) hd hc hs hb)

#print axioms exists_convergent_eq
#print axioms isLeast_candidates
#print axioms postprocess_good
#print axioms factorFromMeasurement_near
end Shor
