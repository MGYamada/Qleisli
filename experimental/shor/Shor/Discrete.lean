import Shor.GateShor
import Shor.GoodBins
import Shor.Center

namespace Shor
open Gates

theorem gcd_sub_one_mod {x N : Nat} (h : 0 < x%N) :
    Nat.gcd (x-1) N = Nat.gcd (x%N-1) N := by
  have hx := Nat.mod_add_div x N
  have he : x-1 = (x%N-1) + N*(x/N) := by omega
  rw [he,Nat.gcd_add_mul_left_left]

theorem raw_factor_of_order {N a r : Nat} (hn : 1 < N) (ha : a.Coprime N)
    (h : IsOrder N a r) (hev : r%2 = 0) (hm : orbit N a (r/2) ≠ N-1) :
    ProperFactor N (Nat.gcd (a^(r/2)-1) N) := by
  have hg : 0 < a^(r/2)%N := by
    by_cases hz : a^(r/2)%N = 0
    · have hd := Nat.dvd_of_mod_eq_zero hz
      have := (ha.pow_left (r/2)).symm.eq_one_of_dvd hd
      omega
    · omega
  rw [gcd_sub_one_mod hg]
  exact nontrivial_factor_of_order hn h hev hm

/-- Combined discrete contract. The number of distinct good words is NOT
a lower bound on the probability of drawing one. -/
theorem discrete_shor {N a n m : Nat} (hn : 1 < N) (ha : a.Coprime N)
    (hw : N ≤ 2^n) (hq : N^2 ≤ 2^m) :
    ∃ r inv, IsOrder N a r ∧ r < N ∧ inv*a%N = 1 ∧
      (∀ k : Fin (2^m), (fullExp m n N a inv).run (k,state n 1 0 false) =
        (k,state n (orbit N a k.val) 0 false)) ∧
      (goodBins (2^m) r).Nodup ∧ (goodBins (2^m) r).length = phi r ∧
      (∀ y ∈ goodBins (2^m) r, y < 2^m ∧ postprocess N a (2^m) y = r) ∧
      (r%2 = 0 → orbit N a (r/2) ≠ N-1 → ∀ y ∈ goodBins (2^m) r,
        ∃ d e, factorFromMeasurement N a y (2^m) (N-1) = some (d,e) ∧
          ProperFactor N d ∧ ProperFactor N e ∧ d*e=N) := by
  obtain ⟨r,h,hl⟩ := exists_order_lt hn ha
  have hi := inverse_of_order h
  obtain ⟨hs,h2⟩ := order_bounds h.positive hl hq
  refine ⟨r,_,h,hl,hi,fullExp_orbit hw hn hi,goodBins_unique h.positive (by omega),
    by simp [goodBins, phi], ?_, fun he hm _ hy => goodBins_factor hn h hl hq he hm hy⟩
  intro y hy
  obtain ⟨hy',hp⟩ := List.mem_filter.mp (goodBins_recovered h hs hy)
  exact ⟨List.mem_range.mp hy',of_decide_eq_true hp⟩

#print axioms raw_factor_of_order
#print axioms discrete_shor
end Shor
