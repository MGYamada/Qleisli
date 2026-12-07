import Shor.GateArith
namespace Shor.Gates

variable {n N : Nat}

/-- With the control on, a padded input cannot produce a clean pair (b,f),
regardless of the initial ancillas. No inverse hypothesis is needed. -/
theorem inPlaceG_dirty (c d : Nat) (hN : N ≤ 2^n) (hn : 0 < N)
    (x : Word n) (hx : N ≤ x.val) (z : Cell n) (y : Word n) :
    (inPlaceG n N c d true).run (x,z) ≠ (y,cell n 0 false) := by
  intro he
  have hh := congrArg (cmult n N d true).run he
  simp only [inPlaceG, Rev.seq, Rev.inv, Rev.right, cmult_apply d y true hN hn, ite_true] at hh
  have h := congrArg (fun w : State n => w.2.1.val) hh
  change x.val = (word n ((0+d*(y.val%2^n))%N)).val at h
  have ht := Nat.mod_lt (0+d*(y.val%2^n)) hn
  rw [word_small (Nat.lt_of_lt_of_le ht hN)] at h
  omega

/-- Exponent bits are read without being changed. Each branch is a full
permutation even if its input is outside the arithmetic specification. -/
def modExpG (n N a inv k : Nat) : Nat → Rev (State n)
  | 0 => Rev.id _
  | i+1 => modExpG n N a inv k i >>>>
    inPlaceG n N (a^(2^i)) (inv^(2^i)) (k.testBit i)

theorem invPower {a inv : Nat} (h : inv*a%N = 1) (j : Nat) :
    inv^j*a^j%N = 1 := by
  have hone : 1%N = 1 := by rw [← h, Nat.mod_mod]
  rw [← Nat.mul_pow, Nat.pow_mod, h, Nat.one_pow, hone]

theorem modExpG_low {a inv x : Nat} (m k : Nat) (hN : N ≤ 2^n) (hx : x < N)
    (hi : inv*a%N = 1) :
    (modExpG n N a inv k m).run (state n x 0 false) =
      state n (a^(k%2^m)*x%N) 0 false := by
  induction m with
  | zero => simp [modExpG, Rev.id, Nat.mod_one, Nat.mod_eq_of_lt hx]
  | succ i ih =>
    simp only [modExpG, Rev.seq, ih]
    have hpos : 0 < N := by omega
    rw [inPlaceG_apply _ hN (Nat.mod_lt _ hpos) (invPower hi _), bit_step]
    cases k.testBit i
    · simp
    · simp only [ite_true, Bool.toNat_true, Nat.mul_one, Nat.pow_add, Nat.mul_mod_mod]
      rw [Nat.mul_comm (a^(k%2^i)) (a^(2^i)), Nat.mul_assoc]

theorem modExpG_apply {a inv x k m : Nat} (hN : N ≤ 2^n) (hx : x < N)
    (hi : inv*a%N = 1) (hk : k < 2^m) :
    (modExpG n N a inv k m).run (state n x 0 false) =
      state n (a^k*x%N) 0 false := by
  rw [modExpG_low m k hN hx hi, Nat.mod_eq_of_lt hk]

/-- A single finite permutation, including the exponent register. -/
abbrev Reg (m n : Nat) := Fin (2^m) × State n
def fullExp (m n N a inv : Nat) : Rev (Reg m n) where
  run z := (z.1,(modExpG n N a inv z.1.val m).run z.2)
  back z := (z.1,(modExpG n N a inv z.1.val m).back z.2)
  left z := by simp only [Rev.left]
  right z := by simp only [Rev.right]

theorem fullExp_orbit {a inv m : Nat} (hN : N ≤ 2^n) (hn : 1 < N)
    (hi : inv*a%N = 1) (k : Fin (2^m)) :
    (fullExp m n N a inv).run (k,state n 1 0 false) =
      (k,state n (orbit N a k.val) 0 false) := by
  unfold fullExp
  simp only [modExpG_apply hN hn hi k.isLt, Nat.mul_one, orbit]

theorem inverse_of_order {a r : Nat} (h : IsOrder N a r) :
    a^(r-1)*a%N = 1 := by
  rw [← Nat.pow_succ, show (r-1).succ = r by have := h.positive; omega]
  exact h.period

theorem gate_orbit {a : Nat} (m : Nat) (hN : N ≤ 2^n) (hn : 1 < N) (ha : a.Coprime N) :
    ∃ inv, inv*a%N = 1 ∧ ∀ k : Fin (2^m),
      (fullExp m n N a inv).run (k,state n 1 0 false) =
        (k,state n (orbit N a k.val) 0 false) := by
  obtain ⟨r,h,_⟩ := exists_order_lt hn ha
  exact ⟨_,inverse_of_order h,fullExp_orbit hN hn (inverse_of_order h)⟩

#print axioms inPlaceG_dirty
#print axioms modExpG_apply
#print axioms fullExp
#print axioms gate_orbit
end Shor.Gates
