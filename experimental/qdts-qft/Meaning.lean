/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Fourier
import QPTL.DyadicCyclotomic

/-! Proof-only complex interpretation. Multiply the literal H and controlled
phase entries on the unique history of a requested output. -/
namespace QDTS.Fourier
open QleisliKernel.Interference Triangular QPTL.DyadicCyclotomic
noncomputable section

def turn (n t : ℕ) : ℂ := phaseEvaluation ⟨t, n⟩

theorem turn_exp (n t : ℕ) :
    turn n t = Complex.exp (2 * Real.pi * Complex.I * t / 2^n) := by
  unfold turn phaseEvaluation
  congr 1
  ring

theorem turn_mem (n t : ℕ) : turn n t ∈ rInfinity := by
  rw [turn, phaseEvaluation_atLevel _ n (Nat.le_succ _)]
  exact rInfinity.pow_mem (Algebra.subset_adjoin (Set.mem_range_self n)) _

@[simp] theorem turn_zero (n : ℕ) : turn n 0 = 1 := by simp [turn_exp]

theorem turn_add (n a b : ℕ) : turn n (a + b) = turn n a * turn n b := by
  simp only [turn_exp, Nat.cast_add, mul_add, add_div, Complex.exp_add]

theorem turn_double (n t : ℕ) : turn (n+1) (2*t) = turn n t := by
  rw [turn_exp, turn_exp, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  field_simp

theorem turn_mod (n t : ℕ) : turn n (t % 2^n) = turn n t := by
  have period (k : ℕ) : turn n (2^n * k) = 1 := by
    rw [turn_exp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (2^n * k) / 2^n =
      k * (2 * Real.pi * Complex.I) by field_simp]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  conv => rhs; rw [← Nat.mod_add_div t (2^n), turn_add, period, mul_one]

def hScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

def evalWeight (n : ℕ) (w : Weight) : ℂ := hScale ^ w.count * turn n w.ticks

def factor (x : Bits) (z : Bool) (p : Nat × Nat) : ℂ :=
  if x p.1 && z then turn p.2 1 else 1

def product {n : Nat} (b : Body n) (x z : Bits) : ℂ :=
  match b with
  | .empty => 1
  | .stage (j := j) r rest =>
    (hScale * if x j && z 0 then -1 else 1) *
    (r.gates.map (factor x (z 0))).prod * product rest x (tail z)

theorem diagonal (j : ℕ) (x : Bits) (z : Bool) (ps : List (Nat × Nat))
    (valid : ∀ p ∈ ps, p.2 ≤ j+1) :
    turn (j+1) (z.toNat * (ps.map (rotation j x)).sum) =
      (ps.map (factor x z)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have fit := valid p (by simp)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, turn_add, List.prod_cons]
    rw [ih (fun a h => valid a (by simp [h]))]
    congr 1
    cases hz : z <;> cases hx : x p.1 <;>
      simp [factor, rotation, QleisliKernel.RInfScalar.Phase.numeratorAtLevel, hx]
    rw [turn, turn, phaseEvaluation_atLevel _ j (Nat.le_refl _),
      phaseEvaluation_atLevel _ j fit]
    simp [QPTL.RInfScalar.Phase.numeratorAtLevel]

theorem sign (j : ℕ) (a b : Bool) :
    turn (j+1) (b.toNat * (a.toNat * 2^j)) = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp
  rw [turn_exp, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  convert Complex.exp_pi_mul_I using 2
  field_simp

theorem product_eq {n : ℕ} (b : Body n) (x z : Bits) :
    product b x z = evalWeight n (Triangular.run b x z) := by
  induction b generalizing z with
  | empty => simp [product, evalWeight, Triangular.run]
  | @stage j r rest ih =>
    simp only [product, Triangular.run, evalWeight, pow_succ, Nat.mul_add,
      turn_add, turn_double, sign, diagonal j x (z 0) r.gates (fun p hp => (r.bounds p hp).2.2)]
    rw [ih, evalWeight]
    ring

def coefficient (n : ℕ) (c : QRIF n) (x y : Bits) : ℂ :=
  product c.body x (history n c.mirror y)

theorem coefficient_eq (n : ℕ) (c : QRIF n) (x y : Bits) :
    coefficient n c x y = evalWeight n (denote n c x y) := by
  simp only [coefficient, product_eq, denote, evalWeight, turn_mod]

/-- Every history reaching the requested output has the computed product,
and the chosen history reaches it. Uniqueness is on the n used bits. -/
theorem path_coefficient (n : ℕ) (c : QRIF n) (x y : Bits) :
    (∀ i < n, readout n c.mirror (history n c.mirror y) i = y i) ∧
    ∀ z, (∀ i < n, readout n c.mirror z i = y i) →
      product c.body x z = coefficient n c x y := by
  refine ⟨(unique_history n c.mirror y _).mpr (fun _ _ => rfl), ?_⟩
  intro z reaches
  rw [coefficient, product_eq, product_eq, run_congr c.body x x z _ (fun _ _ => rfl)
    ((unique_history n c.mirror y z).mp reaches)]

theorem scale_pow (n : ℕ) : hScale ^ n = (Real.sqrt (2^n) : ℂ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
      mul_inv, hScale]

theorem fourier_entry (n : ℕ) (x y : Bits) :
    coefficient n (qft n) x y =
      Complex.exp (2 * Real.pi * Complex.I * value n x * value n y / 2^n) /
        (Real.sqrt (2^n) : ℂ) := by
  rw [coefficient_eq, exact_fourier n x y]
  simp only [evalWeight, reference, scale_pow, turn_mod]
  rw [turn_exp, Nat.cast_mul, ← mul_assoc, mul_comm, ← div_eq_mul_inv]

/-- Recover the H coefficient from the eighth root and a dyadic scalar. -/
theorem scale_mem : hScale ∈ rInfinity := by
  have half : (1/2 : ℂ) ∈ rInfinity := by
    have h := rInfinity.algebraMap_mem (QPTL.DyadicCyclotomic.coefficient 1 1)
    change coefficientToComplex _ ∈ rInfinity at h
    simpa [coefficientToComplex, QPTL.DyadicCyclotomic.coefficient] using h
  have i : Complex.I ∈ rInfinity := by
    have h := turn_mem 2 1
    rw [turn_exp, show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / 2^2 =
      Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I] at h
    exact h
  have eighth : turn 3 1 = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
    rw [turn_exp, show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / 2^3 =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have identity : hScale = turn 3 1 * (1 - Complex.I) * (1/2) := by
    have square : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [eighth, hScale, inv_eq_of_mul_eq_one_right]
    linear_combination (1 / 2 : ℂ) * square -
      (Real.sqrt 2 : ℂ)^2 / 4 * Complex.I_sq
  rw [identity]
  exact rInfinity.mul_mem (rInfinity.mul_mem (turn_mem 3 1)
    (rInfinity.sub_mem rInfinity.one_mem i)) half

theorem coefficient_mem (n : ℕ) (c : QRIF n) (x y : Bits) :
    coefficient n c x y ∈ rInfinity := by
  rw [coefficient_eq, evalWeight]
  exact rInfinity.mul_mem (rInfinity.pow_mem scale_mem _) (turn_mem _ _)

/-- The conjugate transpose has negative phase, with no normalization change. -/
theorem adjoint_entry (n : ℕ) (x y : Bits) :
    star (coefficient n (qft n) y x) =
      Complex.exp (-(2 * Real.pi * Complex.I * value n x * value n y / 2^n)) /
        (Real.sqrt (2^n) : ℂ) := by
  rw [fourier_entry, Complex.star_def, map_div₀, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat,
    Complex.conj_natCast, Complex.conj_I]
  congr 2
  ring

theorem fourier2048 (x y : Bits) :
    coefficient 2048 (qft 2048) x y =
      Complex.exp (2 * Real.pi * Complex.I * value 2048 x * value 2048 y / 2^2048) /
        (Real.sqrt (2^2048) : ℂ) :=
  fourier_entry 2048 x y

#print axioms fourier_entry
#print axioms fourier2048
#print axioms path_coefficient
#print axioms coefficient_mem
#print axioms adjoint_entry
end
end QDTS.Fourier
