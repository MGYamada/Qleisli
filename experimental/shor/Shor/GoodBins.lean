import Shor.OrderBounds
namespace Shor

def reducedIndices (r : Nat) : List Nat :=
  (List.range r).filter fun d => decide (d.Coprime r)

def phi (r : Nat) : Nat := (reducedIndices r).length

def goodBins (Q r : Nat) : List Nat := (reducedIndices r).map (yNear Q r)

def recoveredBins (N a Q r : Nat) : List Nat :=
  (List.range Q).filter fun y => decide (postprocess N a Q y = r)

theorem goodBins_unique {Q r : Nat} (hr : 0 < r) (hQ : r ≤ Q) :
    (goodBins Q r).Nodup := by
  have hu : (reducedIndices r).Nodup := List.Pairwise.filter _ (range_unique r)
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ hu
  intro i j _ _ hne he
  by_cases h : i < j
  · exact (Nat.ne_of_lt (yNear_strictMono Q r i j hr hQ h)) he
  · exact (Nat.ne_of_lt (yNear_strictMono Q r j i hr hQ (by omega))) he.symm

theorem goodBins_recovered {N a r Q : Nat} (h : IsOrder N a r) (hs : r^2 < Q) :
    goodBins Q r ⊆ recoveredBins N a Q r := by
  intro y hy
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hd',hc⟩ := List.mem_filter.mp hd
  have hq := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) r) (Nat.le_of_lt hs)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (yNear_lt Q r d (List.mem_range.mp hd') hq),
    decide_eq_true (postprocess_good h (of_decide_eq_true hc) (yNear_error Q r d h.positive) hs)⟩

/-- A lower bound on the number of words. This alone says nothing about their weights. -/
theorem recovery_count {N a r Q : Nat} (h : IsOrder N a r) (hs : r^2 < Q) :
    phi r ≤ (recoveredBins N a Q r).length := by
  have hq := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) r) (Nat.le_of_lt hs)
  have hc := length_subset (goodBins_unique h.positive hq) (goodBins_recovered h hs)
  simpa only [goodBins, List.length_map, phi] using hc

theorem order_finding_count {N a Q : Nat} (hN : 1 < N) (ha : a.Coprime N) (hQ : N^2 ≤ Q) :
    ∃ r, IsOrder N a r ∧ r < N ∧ phi r ≤ (recoveredBins N a Q r).length := by
  obtain ⟨r,h,hl⟩ := exists_order_lt hN ha
  exact ⟨r,h,hl,recovery_count h (order_bounds h.positive hl hQ).1⟩

/-- Every good bin produces a proper split under the two reduction hypotheses.
No candidate inclusion premise and no classical factoring oracle. -/
theorem goodBins_factor {N a r Q y : Nat} (hN : 1 < N) (h : IsOrder N a r)
    (hl : r < N) (hQ : N^2 ≤ Q) (heven : r%2 = 0)
    (hm1 : orbit N a (r/2) ≠ N-1) (hy : y ∈ goodBins Q r) :
    ∃ d e, factorFromMeasurement N a y Q (N-1) = some (d,e) ∧
      ProperFactor N d ∧ ProperFactor N e ∧ d*e = N := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hi',hc⟩ := List.mem_filter.mp hi
  have hs := (order_bounds h.positive hl hQ).1
  have hf := factorFromMeasurement_near (bound := N-1) hN h (List.mem_range.mp hi')
    (of_decide_eq_true hc) hs (by omega) heven hm1
  exact ⟨_,_,hf,split_sound hf⟩

#print axioms goodBins_unique
#print axioms order_finding_count
#print axioms goodBins_factor
end Shor
