import Shor.Probability
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}

/-- The event uses only the actual output of the bounded classical decoder.
In particular it does not test whether the unknown order was recovered. -/
def splitBins (N a Q : Nat) : List Nat :=
  (List.range Q).filter fun y => (factorFromMeasurement N a y Q (N-1)).isSome

theorem splitBins_sound {N a y : Nat} (hy : y ∈ splitBins N a Q) :
    ∃ d e, factorFromMeasurement N a y Q (N-1) = some (d,e) ∧
      ProperFactor N d ∧ ProperFactor N e ∧ d*e = N := by
  have hh := (List.mem_filter.mp hy).2
  cases he : factorFromMeasurement N a y Q (N-1) with
  | none => simp [he] at hh
  | some p =>
    obtain ⟨d,e⟩ := p
    exact ⟨d,e,rfl,split_sound he⟩

/-- Fixed-base probability of returning two proper factors whose product is N.
Both hypotheses on the order are essential for this reduction. -/
theorem shor_split_probability {N a r m : Nat} (z : Phase R Q) (hq : Q = 2^(m+1))
    {invQ : R} (hi : (Q:R)*invQ = 1) (hn : 1 < N) (h : IsOrder N a r)
    (hl : r < N) (hQ : N^2 ≤ Q) (heven : r%2 = 0) (hm1 : orbit N a (r/2) ≠ N-1) :
    (phi r:R)*(1-(r:R)*invQ)^2 ≤ (4*(r:R))*total (prob z invQ r) (splitBins N a Q) := by
  have hs := (order_bounds h.positive hl hQ).1
  apply event_prob_bound z hq h hs hi
  intro y hy
  have hyr := (List.mem_filter.mp (goodBins_recovered h hs hy)).1
  obtain ⟨d,e,hout,_⟩ := goodBins_factor hn h hl hQ heven hm1 hy
  exact List.mem_filter.mpr ⟨hyr, by simp [hout]⟩

#print axioms splitBins_sound
#print axioms shor_split_probability
end Shor.Cyclo
