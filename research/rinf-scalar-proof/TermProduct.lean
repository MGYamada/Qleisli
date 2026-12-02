import PhaseProduct

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

open QleisliKernel

private theorem coefficient_product_bound (left right : I64) :
    (left.val * right.val).natAbs ≤ 2 ^ 126 := by
  have magnitude (word : I64) : word.val.natAbs ≤ 2 ^ 63 := by
    have fits : -((2 : Int) ^ 63) ≤ word.val ∧ word.val < (2 : Int) ^ 63 := word.hBounds
    omega
  rw [Int.natAbs_mul]
  calc
    _ ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul (magnitude _) (magnitude _)
    _ = 2 ^ 126 := by decide

private def signedProduct (left right : I64) (negative : Bool) : Result I128 := do
  let product ← core.convert.num.FromI128I64.from left * core.convert.num.FromI128I64.from right
  if negative then -. product else .ok product

private theorem exact_signed_product (left right : I64) (negative : Bool) :
    signedProduct left right negative ⦃ number =>
      number.val = if negative then -(left.val * right.val) else left.val * right.val ⦄ := by
  unfold signedProduct
  have bound := coefficient_product_bound left right
  have minimum : I128.min ≤ (core.convert.num.FromI128I64.from left).val *
      (core.convert.num.FromI128I64.from right).val := by
    rw [I128.min_eq, core.convert.num.FromI128I64.from_val_eq, core.convert.num.FromI128I64.from_val_eq]
    omega
  have maximum : (core.convert.num.FromI128I64.from left).val *
      (core.convert.num.FromI128I64.from right).val ≤ I128.max := by
    rw [I128.max_eq, core.convert.num.FromI128I64.from_val_eq, core.convert.num.FromI128I64.from_val_eq]
    omega
  apply spec_bind (I128.mul_spec minimum maximum)
  intro product calculated
  have exactProduct : product.val = left.val * right.val := by
    simpa only [core.convert.num.FromI128I64.from_val_eq] using calculated
  cases negative with
  | false => simp only [Bool.false_eq_true, ite_false, spec_ok, exactProduct]
  | true =>
    simp only [ite_true]
    have notMinimum : product.val ≠ IScalar.min .I128 := by
      rw [exactProduct, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      omega
    apply spec_mono (HNeg.hNeg.step product notMinimum)
    intro number negated
    rw [negated, exactProduct]

abbrev TermProductAnswer := core.result.Result (Option Term) ScalarError

def toKernelTermProductResult : TermProductAnswer → Except RInfScalar.Error (Option RInfScalar.Term)
  | .Ok term => .ok (term.map toKernelTerm)
  | .Err error => .error (toKernelError error)

private def finishProductTerm (phase : Phase) (numerator : I128) (exponent : U32) : Result TermProductAnswer := do
  let result ← finish_coefficient numerator exponent
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue value =>
    match value with
    | none => .ok (.Ok none)
    | some coefficient =>
      if coefficient.exponent > MAX_EXPONENT then .ok (.Err .Capacity)
      else .ok (.Ok (some ⟨phase, coefficient⟩))
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option Term) (core.convert.FromSame ScalarError) residual

private theorem finish_product_term_agrees (phase : Phase) (numerator : I128) (exponent : U32) :
    finishProductTerm phase numerator exponent ⦃ result =>
      ((RInfScalar.normalizedCoefficientReference numerator.val exponent.val).bind
        (RInfScalar.termFromProductCoefficient (toKernelPhase phase))) = toKernelTermProductResult result ⦄ := by
  have within : -((2 : Int) ^ 127) ≤ numerator.val ∧ numerator.val < (2 : Int) ^ 127 := numerator.hBounds
  have bound : numerator.val.natAbs < 2 ^ 128 := by omega
  unfold finishProductTerm
  apply spec_bind (extracted_normalize_coefficient numerator exponent)
  intro outcome observed
  have kernel := normalized_coefficients_agree numerator.val exponent.val observed
    (RInfScalar.normalizedCoefficientReference_spec numerator.val exponent.val bound)
  rw [kernel]
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelCoefficientResult, toKernelTermProductResult, Except.bind]
  | Ok value =>
    cases value with
    | none =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, toKernelCoefficientResult,
        toKernelTermProductResult, RInfScalar.termFromProductCoefficient, Except.bind]
    | some coefficient =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, toKernelCoefficientResult,
        Option.map_some, Except.bind, RInfScalar.termFromProductCoefficient]
      have maximum : MAX_EXPONENT.val = 1000000 := by cbv
      change _ ⦃ result =>
        (if 1000000 < coefficient.exponent.val then .error .capacity
          else .ok (some ⟨toKernelPhase phase, toKernelCoefficient coefficient⟩)) =
        toKernelTermProductResult result ⦄
      by_cases full : MAX_EXPONENT < coefficient.exponent
      · have fullValue : 1000000 < coefficient.exponent.val := by
          change MAX_EXPONENT.val < coefficient.exponent.val at full
          simpa only [maximum] using full
        rw [ite_eq_left full, ite_eq_left fullValue, spec_ok]
        rfl
      · have fits : ¬ 1000000 < coefficient.exponent.val := by
          change ¬ MAX_EXPONENT.val < coefficient.exponent.val at full
          simpa only [maximum] using full
        rw [ite_eq_right full, ite_eq_right fits, spec_ok]
        rfl

private theorem term_product_coefficient_agrees (phase : Phase) (left right : Coefficient) (negative : Bool)
    (leftBound : left.exponent.val ≤ 1000000) (rightBound : right.exponent.val ≤ 1000000) :
    (do
      let numerator ← signedProduct left.numerator right.numerator negative
      let exponent ← left.exponent + right.exponent
      finishProductTerm phase numerator exponent) ⦃ result =>
        ((RInfScalar.normalizedCoefficientReference
          (if negative then -(left.numerator.val * right.numerator.val)
            else left.numerator.val * right.numerator.val)
          (left.exponent.val + right.exponent.val)).bind
          (RInfScalar.termFromProductCoefficient (toKernelPhase phase))) = toKernelTermProductResult result ⦄ := by
  apply spec_bind (exact_signed_product left.numerator right.numerator negative)
  intro numerator exactNumerator
  have fits : left.exponent.val + right.exponent.val ≤ U32.max := by
    rw [U32.max_eq]
    omega
  apply spec_bind (U32.add_spec fits)
  intro exponent exactExponent
  have agreed := finish_product_term_agrees phase numerator exponent
  rw [exactNumerator, exactExponent] at agreed
  exact agreed

/-- A bounded term pair multiplies identically in the extracted Rust and production Lean implementations. -/
theorem extracted_term_product_agrees (left right : Term)
    (leftBound : left.coefficient.exponent.val ≤ 1000000)
    (rightBound : right.coefficient.exponent.val ≤ 1000000) :
    left.checked_mul right ⦃ result =>
      RInfScalar.termProductReference (toKernelTerm left) (toKernelTerm right) = toKernelTermProductResult result ⦄ := by
  unfold Term.checked_mul RInfScalar.termProductReference
  apply spec_bind (extracted_phase_product_agrees left.phase right.phase)
  intro result phaseResult
  change _ ⦃ result =>
    (RInfScalar.phaseProductReference (toKernelPhase left.phase) (toKernelPhase right.phase)).bind _ =
      toKernelTermProductResult result ⦄
  rw [← phaseResult]
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelPhaseResult, toKernelTermProductResult, Except.bind]
  | Ok value =>
    rcases value with ⟨phase, negative⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, toKernelPhaseResult, Except.bind]
    change (do
      let wideLeft ← lift (core.convert.num.FromI128I64.from left.coefficient.numerator)
      let wideRight ← lift (core.convert.num.FromI128I64.from right.coefficient.numerator)
      let product ← wideLeft * wideRight
      let numerator ← if negative then -. product else .ok product
      let exponent ← left.coefficient.exponent + right.coefficient.exponent
      finishProductTerm phase numerator exponent) ⦃ _ ⦄
    simpa only [signedProduct, lift, Std.bind_ok, Std.bind_assoc, toKernelTerm, toKernelCoefficient,
      Bind.bind, Except.bind] using
        term_product_coefficient_agrees phase left.coefficient right.coefficient negative leftBound rightBound

#print axioms extracted_term_product_agrees

end RInfScalarResearch
