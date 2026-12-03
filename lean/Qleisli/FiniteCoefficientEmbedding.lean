import Qleisli.HierarchicalOperators
import Qleisli.Semantics.Exact
import QleisliKernel.CoefficientParadigm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact denotation of the legacy finite coordinate bridge before sparse wire limits.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace Qleisli.FiniteCoefficientEmbedding
open QleisliKernel
open HierarchicalOperators (phase)

noncomputable def termValue (term : RInfScalar.Term) : ℂ :=
  (term.coefficient.numerator : ℂ) / (2 : ℂ) ^ term.coefficient.exponent *
    phase term.phase.numerator term.phase.exponent

private theorem phase_eighth : phase 1 3 = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 1 / (2 : ℂ)^3 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem phase_quarter : phase 1 2 = Complex.I := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 1 / (2 : ℂ)^2 =
      (↑(Real.pi / 2) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem phase_three_eighths : phase 3 3 = (Real.sqrt 2 : ℂ) / 2 * (-1 + Complex.I) := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 3 / (2 : ℂ)^3 =
      (↑(Real.pi - Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem rational_eq (c : QleisliKernel.Semantics.Exact.Coefficient) :
    (Qleisli.Semantics.Exact.rational c : ℂ) = (c.numerator : ℂ) / (2 : ℂ)^c.exponent := by
  unfold Qleisli.Semantics.Exact.rational
  push_cast
  rfl

private theorem aligned_value (c : QleisliKernel.Semantics.Exact.Coefficient) (k : Nat)
    (bound : c.exponent ≤ k) :
    (↑(c.numerator * (2 : Int)^(k-c.exponent)) : ℂ) / (2 : ℂ)^k =
      (Qleisli.Semantics.Exact.rational c : ℂ) := by
  have power : (2 : ℂ)^k = 2^c.exponent * 2^(k-c.exponent) := by
    rw [← pow_add, Nat.add_sub_of_le bound]
  rw [rational_eq, power]
  push_cast
  field_simp

/-- The existing finite carrier and its four sparse-basis terms have the same
complex denotation for every coordinate tuple. This is independent of the
executable sparse wire capacity and preserves the entire complex value. -/
theorem legacy_basis_denotation (s : QleisliKernel.Semantics.Exact.Scalar) :
    ((RInfScalar.legacyBasisTerms (CoefficientParadigm.finiteCoordinates s)).map termValue).sum =
      Qleisli.Semantics.Exact.scalar s := by
  let k := max s.b.exponent s.d.exponent
  let b := s.b.numerator * (2 : Int)^(k-s.b.exponent)
  let d := s.d.numerator * (2 : Int)^(k-s.d.exponent)
  change (s.a.numerator : ℂ) / (2 : ℂ)^s.a.exponent * phase 0 0 +
    ((↑(b+d) : ℂ) / (2 : ℂ)^k * phase 1 3 +
    ((s.c.numerator : ℂ) / (2 : ℂ)^s.c.exponent * phase 1 2 +
    ((↑(d-b) : ℂ) / (2 : ℂ)^k * phase 3 3 + 0))) = _
  have hb : (b : ℂ) / (2 : ℂ)^k = (Qleisli.Semantics.Exact.rational s.b : ℂ) :=
    aligned_value s.b k (Nat.le_max_left _ _)
  have hd : (d : ℂ) / (2 : ℂ)^k = (Qleisli.Semantics.Exact.rational s.d : ℂ) :=
    aligned_value s.d k (Nat.le_max_right _ _)
  have hp : phase 0 0 = 1 := by simp [phase]
  push_cast
  rw [hp, phase_eighth, phase_quarter, phase_three_eighths, add_div, sub_div, hb, hd,
    ← rational_eq, ← rational_eq]
  unfold Qleisli.Semantics.Exact.scalar
  ring

#print axioms legacy_basis_denotation

end Qleisli.FiniteCoefficientEmbedding
