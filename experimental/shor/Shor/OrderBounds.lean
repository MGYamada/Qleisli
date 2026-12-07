import Shor.Recovery
namespace Shor

private theorem removeOne (x : Nat) (ys : List Nat) (h : x ∈ ys) :
    ∃ zs : List Nat, zs.length + 1 = ys.length ∧ ∀ z ∈ ys, z ≠ x → z ∈ zs := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with eq | ht
    · subst y
      exact ⟨ys,rfl,fun z hz hn => (List.mem_cons.mp hz).resolve_left hn⟩
    · obtain ⟨zs,hl,hz⟩ := ih ht
      refine ⟨y::zs, by simp only [List.length_cons, hl], ?_⟩
      intro z hm hn
      exact List.mem_cons.mpr ((List.mem_cons.mp hm).imp_right fun hh => hz z hh hn)

theorem length_subset {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨zs,hl,hz⟩ := removeOne x ys (hs List.mem_cons_self)
    have hsub : xs ⊆ zs := by
      intro z hm
      apply hz z (hs (List.mem_cons_of_mem _ hm))
      intro he
      exact hx (he ▸ hm)
    rw [List.length_cons, ← hl]
    exact Nat.succ_le_succ (ih ht hsub)

private theorem collision {N a i j : Nat} (hN : 1 < N) (ha : a.Coprime N)
    (hij : i < j) (he : orbit N a i = orbit N a j) :
    orbit N a (j-i) = 1 := by
  have hp : 0 < a := by
    by_cases h : a = 0
    · rw [h, Nat.coprime_zero_left] at ha
      omega
    · omega
  have hd : N ∣ a^i * (a^(j-i) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  have hk := (ha.pow_left i).symm.dvd_of_dvd_mul_left hd
  have hx : 1 ≤ a^(j-i) := Nat.pow_pos hp
  unfold orbit
  calc
    _ = (1 + (a^(j-i)-1)) % N := by rw [Nat.add_sub_of_le hx]
    _ = 1 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hk, Nat.add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hN]

private theorem bounded_search (N a k : Nat) :
    (∃ r, IsOrder N a r ∧ r ≤ k) ∨ (∀ i, 0 < i → i ≤ k → orbit N a i ≠ 1) := by
  induction k with
  | zero => exact .inr (fun i hi he => by omega)
  | succ k ih =>
    rcases ih with ⟨r,hr,hle⟩ | none
    · exact .inl ⟨r,hr,by omega⟩
    · by_cases he : orbit N a (k+1) = 1
      · exact .inl ⟨k+1,⟨by omega,he,fun i hi hlt => none i hi (by omega)⟩,Nat.le_refl _⟩
      · refine .inr (fun i hi hle => ?_)
        by_cases ht : i = k+1
        · exact ht ▸ he
        · exact none i hi (by omega)

theorem range_unique (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have h := List.mem_range.mp ha
    have hb' := List.mem_singleton.mp hb
    exact fun he => (Nat.ne_of_lt h) (he.trans hb')

/-- A unit has a least positive order strictly below N. The proof uses
cancellation and a finite counting argument on nonzero residues. -/
theorem exists_order_lt {N a : Nat} (hN : 1 < N) (ha : a.Coprime N) :
    ∃ r, IsOrder N a r ∧ r < N := by
  rcases bounded_search N a (N-1) with ⟨r,hr,hle⟩ | none
  · exact ⟨r,hr,by omega⟩
  · have distinct : ∀ i < N, ∀ j < N, i ≠ j → orbit N a i ≠ orbit N a j := by
      intro i hi j hj hne he
      by_cases h : i < j
      · exact none (j-i) (by omega) (by omega) (collision hN ha h he)
      · exact none (i-j) (by omega) (by omega) (collision hN ha (by omega) he.symm)
    have hnodup : ((List.range N).map (orbit N a)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun hi hj => distinct _ (List.mem_range.mp hi) _
        (List.mem_range.mp hj)) (range_unique N)
    have hz : 0 ∉ (List.range N).map (orbit N a) := by
      intro he
      obtain ⟨i,_,hi⟩ := List.mem_map.mp he
      have hd : N ∣ a^i := Nat.dvd_of_mod_eq_zero hi
      have := (ha.pow_left i).symm.eq_one_of_dvd hd
      omega
    have hs : 0 :: (List.range N).map (orbit N a) ⊆ List.range N := by
      intro z h
      apply List.mem_range.mpr
      rcases List.mem_cons.mp h with he | hm
      · omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
        exact Nat.mod_lt _ (by omega)
    have hbad := length_subset (List.nodup_cons.mpr ⟨hz,hnodup⟩) hs
    simp only [List.length_cons, List.length_map, List.length_range] at hbad
    exact False.elim (by omega)

theorem order_bounds {N r Q : Nat} (hr : 0 < r) (hlt : r < N) (hQ : N^2 ≤ Q) :
    r^2 < Q ∧ 2*r ≤ Q := by
  rw [Nat.pow_two] at hQ ⊢
  have h1 := Nat.mul_lt_mul_of_pos_right hlt hr
  have h2 := Nat.mul_le_mul_left N (Nat.le_of_lt hlt)
  have h3 := Nat.mul_le_mul_right r (show 2 ≤ N by omega)
  exact ⟨Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hQ), Nat.le_trans h3 (Nat.le_trans h2 hQ)⟩

theorem order_finding_near {N a Q : Nat} (hN : 1 < N) (ha : a.Coprime N)
    (hQ : N^2 ≤ Q) :
    ∃ r, IsOrder N a r ∧ r < N ∧
      ∀ d, d.Coprime r → postprocess N a Q (yNear Q r d) = r := by
  obtain ⟨r,h,hl⟩ := exists_order_lt hN ha
  exact ⟨r,h,hl,fun d hc => postprocess_good h hc (yNear_error Q r d h.positive)
    (order_bounds h.positive hl hQ).1⟩

#print axioms exists_order_lt
#print axioms order_finding_near
end Shor
