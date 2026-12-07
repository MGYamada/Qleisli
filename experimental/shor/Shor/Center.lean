import Init
namespace Shor

/-- Twice the distance to the center of the L equally spaced points. -/
def distance2 (L j : Nat) := (2*j+1-L) + (L-(2*j+1))
def centerSum2 (L : Nat) := ((List.range L).map (distance2 L)).sum

theorem center_step (L : Nat) : centerSum2 (L+2) = (L+1) + centerSum2 L + (L+1) := by
  have h : distance2 (L+2) ∘ Nat.succ = distance2 L := by
    funext j
    simp only [Function.comp_apply, distance2]
    omega
  unfold centerSum2
  rw [List.range_succ, List.range_succ_eq_map, List.map_append, List.map_cons,
    List.map_map, h, List.sum_append, List.sum_cons, List.map_singleton, List.sum_singleton]
  rw [show distance2 (L+2) 0 = L+1 by unfold distance2; omega,
      show distance2 (L+2) (L+1) = L+1 by unfold distance2; omega]

/-- The integer form of sum |j-(L-1)/2| ≤ L²/4, with no rounding loss. -/
theorem sum_abs_sub_center (L : Nat) : 2*centerSum2 L ≤ L*L := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have ht := ih k (by omega)
      rw [center_step, Nat.add_mul, Nat.mul_add k]
      omega

#print axioms sum_abs_sub_center
end Shor
