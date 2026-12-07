import Shor.Order

/-! The reduction in MGYamada/Shor's Reduction.lean, expressed with Nat
remainders and Lean core's Euclidean gcd, rather than ZMod and Mathlib. -/
namespace Shor

theorem nontrivial_factor_of_square_root {N x : Nat} (hN : 1 < N) (hx : x < N)
    (h1 : x ≠ 1) (hm1 : x ≠ N-1) (hs : (x*x)%N = 1) :
    ProperFactor N (Nat.gcd (x-1) N) := by
  have hx0 : 0 < x := by
    by_cases h : x=0
    · simp [h] at hs
    · omega
  have hfact : N ∣ (x-1)*(x+1) := by
    have h := Nat.mod_add_div (x*x) N
    rw [hs] at h
    refine ⟨(x*x)/N, ?_⟩
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  let g := Nat.gcd (x-1) N
  have hd : g ∣ N := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.gcd_pos_iff.mpr (Or.inr (by omega))
  have gl : g < N := by
    have hle := Nat.le_of_dvd (by omega : 0 < N) hd
    apply Decidable.byContradiction
    intro hn
    have hg : g=N := by omega
    have hh : N ∣ x-1 := by rw [← hg]; exact Nat.gcd_dvd_left _ _
    have ht : 0 < x-1 := by omega
    have := Nat.le_of_dvd ht hh
    omega
  have gu : g ≠ 1 := by
    intro hg
    have cop : Nat.Coprime N (x-1) := by
      rw [Nat.coprime_comm]
      exact hg
    have hh := cop.dvd_of_dvd_mul_left hfact
    have hlow := Nat.le_of_dvd (by omega : 0 < x+1) hh
    exact hm1 (by omega)
  exact ⟨by omega,gl,hd⟩

theorem nontrivial_factor_of_order {N a r : Nat} (hN : 1 < N)
    (h : IsOrder N a r) (heven : r%2 = 0) (hm1 : orbit N a (r/2) ≠ N-1) :
    ProperFactor N (Nat.gcd (orbit N a (r/2)-1) N) := by
  apply nontrivial_factor_of_square_root hN (Nat.mod_lt _ (by omega))
  · exact h.least _ (by have := h.positive; omega) (by have := h.positive; omega)
  · exact hm1
  · change (orbit N a (r/2) * orbit N a (r/2))%N = 1
    rw [← orbit_add, show r/2+r/2=r by omega]
    exact h.period

theorem recoverFactor_of_order {N a r : Nat} (hN : 1 < N) (h : IsOrder N a r)
    (heven : r%2=0) (hm1 : orbit N a (r/2) ≠ N-1) :
    recoverFactor N a r = some (Nat.gcd (orbit N a (r/2)-1) N) := by
  have hd := nontrivial_factor_of_order hN h heven hm1
  simp [recoverFactor, h.positive, h.period, heven, powMod_eq_orbit, hd.1, hd.2.1]

#print axioms nontrivial_factor_of_order

end Shor
