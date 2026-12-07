import Shor.Success

/-! Integer Legendre criterion. Euclid emits the exact numerator/denominator pair,
and the second projection is the original executable denominator generator. -/
namespace Shor

def cfPairs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _, _, _, _ => []
  | k+1, n, b, c, p, s, q =>
    if b = 0 then [] else
      let f := n/b * p + c
      let g := n/b * q + s
      (f,g) :: cfPairs k b (n%b) p f q g

theorem cfPairs_den (k n b c p s q : Nat) :
    (cfPairs k n b c p s q).map Prod.snd = cfDenominators k n b s q := by
  induction k generalizing n b c p s q with
  | zero => rfl
  | succ k ih =>
    by_cases h : b = 0
    · simp [cfPairs, cfDenominators, h]
    · simp only [cfPairs, cfDenominators, h, ↓reduceIte, List.map_cons, ih]

/-- Small error forces the next Euclidean divisor to exceed the error.
Q = b*s + n*q and r = u*s + v*q, where q is the preceding denominator. -/
private theorem error_lt_divisor {n b s q u v Q r E : Nat}
    (hu : 0 < u) (hq : q ≤ r) (hq0 : b*s+n*q = Q) (hr : u*s+v*q = r)
    (he : n*u ≤ b*v+E) (hsmall : 2*E*r < Q) : E < b := by
  have h : u*Q ≤ b*r + E*q := by
    rw [← hq0, ← hr]
    calc
      _ = b*(u*s) + (n*u)*q := by simp only [Nat.mul_add]; ac_rfl
      _ ≤ b*(u*s) + (b*v+E)*q := Nat.add_le_add_left (Nat.mul_le_mul_right q he) _
      _ = _ := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  by_cases hb : b ≤ E
  · have h1 := Nat.mul_le_mul_right r hb
    have h2 := Nat.mul_le_mul_left E hq
    have h3 := Nat.le_mul_of_pos_left Q hu
    rw [Nat.mul_assoc] at hsmall
    omega
  · omega

/-- Target coordinates in two consecutive convergents are (u,v).
The update (u,v) ↦ (v - (n/b)*u, u) cannot cross zero while the
Legendre bound holds. At zero, coprimality forces the multiplier to be 1. -/
private theorem hit (k : Nat) {n b c p s q u v Q r D E : Nat}
    (hb : 0 < b) (hf : b < k) (hu : 0 < u) (hc : u.Coprime v)
    (hq : q ≤ r) (hQ : b*s+n*q = Q) (hr : u*s+v*q = r) (hD : u*c+v*p = D)
    (he : n*u ≤ b*v+E) (he' : b*v ≤ n*u+E) (hsmall : 2*E*r < Q) :
    (D,r) ∈ cfPairs k n b c p s q := by
  induction k generalizing n b c p s q u v with
  | zero => omega
  | succ k ih =>
    have hEb := error_lt_divisor hu hq hQ hr he hsmall
    let a := n/b
    let m := n%b
    have hm : m < b := Nat.mod_lt _ hb
    have hn : b*a + m = n := Nat.div_add_mod n b
    have hn' : b*(a*u) + m*u = n*u := by rw [← Nat.mul_assoc, ← Nat.add_mul, hn]
    have hle : a*u ≤ v := by
      by_cases hl : v < a*u
      · have h := Nat.mul_le_mul_left b hl
        rw [Nat.mul_succ] at h
        omega
      · omega
    let t := v - a*u
    have hv : t + a*u = v := Nat.sub_add_cancel hle
    have hv' : b*t + b*(a*u) = b*v := by rw [← Nat.mul_add, hv]
    have next (x y : Nat) : t*y + u*(a*y+x) = u*x + v*y := by
      rw [← hv]
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    have hnext := (next s q).trans hr
    have hnum := (next c p).trans hD
    rw [cfPairs, ite_eq_right (Nat.ne_of_gt hb), List.mem_cons]
    by_cases ht : t = 0
    · have huv : u ∣ v := ⟨a, by rw [Nat.mul_comm]; omega⟩
      have h1 := hc.eq_one_of_dvd huv
      rw [ht, h1, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at hnext hnum
      exact Or.inl (Prod.ext hnum.symm hnext.symm)
    · have ht0 : 0 < t := by omega
      have hm0 : 0 < m := by
        have hbt := Nat.le_mul_of_pos_right b ht0
        by_cases hz : m = 0
        · rw [hz, Nat.zero_mul] at hn'
          omega
        · omega
      have hcop : t.Coprime u := by
        apply Nat.Coprime.symm
        change Nat.gcd u t = 1
        rw [← Nat.gcd_add_mul_right_right u t a, hv]
        exact hc
      have hnew : a*q+s ≤ r := by
        have := Nat.le_mul_of_pos_left (a*q+s) hu
        omega
      have hQ' : m*q + b*(a*q+s) = Q := by
        calc
          _ = b*s + (b*a+m)*q := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
          _ = Q := by rw [hn, hQ]
      exact Or.inr (ih (b := m) hm0 (by omega) ht0 hcop hnew hQ' hnext hnum (by omega) (by omega))

theorem legendre_nat {y Q d r E : Nat} (hr : 0 < r) (hc : d.Coprime r)
    (he : y*r ≤ Q*d+E) (he' : Q*d ≤ y*r+E) (hsmall : 2*E*r < Q) :
    (d,r) ∈ cfPairs (Q+1) y Q 0 1 1 0 :=
  hit (Q+1) (u := r) (v := d) (by omega) (by omega) hr hc.symm (by omega)
    (by simp) (by simp) (by simp) he he' hsmall

#print axioms legendre_nat
end Shor
