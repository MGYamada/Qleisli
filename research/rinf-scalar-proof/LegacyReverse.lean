import LegacyReversePack
import LegacyReverseSupport

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP QleisliKernel

namespace RInfScalarResearch

private def wideCoefficient (pair : DenominatorPair) : RInfScalar.Coefficient :=
  ⟨pair.1.val, pair.2.val⟩

/-- The sparse storage bounds needed by the inverse before computing the legacy dyadics. -/
structure LegacyInverseInput (value : RInfScalar.Coefficient) : Prop where
  numerator : FitsCoefficient value.numerator
  exponent : value.exponent ≤ 1000000
  canonical : value.Canonical

def toKernelLegacyInverseResult :
    core.result.Result (Option RustScalar.contract.exact.Exact) ScalarError →
      Except RInfScalar.Error (Option RInfScalar.LegacyCoordinates)
  | .Ok value => .ok (value.map toKernelLegacy)
  | .Err error => .error (toKernelError error)

private theorem legacy_inverse_raw (a u c v : RInfScalar.Coefficient) :
    let exponent := max u.exponent v.exponent
    let uAligned := u.numerator * (2 : Int) ^ (exponent - u.exponent)
    let vAligned := v.numerator * (2 : Int) ^ (exponent - v.exponent)
    RInfScalar.legacyInverseCoordinates a u c v =
      ⟨a, ⟨uAligned - vAligned, exponent + 1⟩, c, ⟨vAligned + uAligned, exponent + 1⟩⟩ := by
  dsimp only [RInfScalar.legacyInverseCoordinates]
  congr 2
  exact Int.add_comm _ _

private theorem inverse_alignment_conditions (u v : RInfScalar.Coefficient) :
    let exponent := max u.exponent v.exponent
    let uShift := exponent - u.exponent
    let vShift := exponent - v.exponent
    let left := v.numerator * (2 : Int) ^ vShift
    let right := u.numerator * (2 : Int) ^ uShift
    LegacyAlignmentFits v.numerator v.exponent u.numerator u.exponent ↔
      (vShift < 127 ∧ FitsLegacyNumerator left) ∧
      (uShift < 127 ∧ FitsLegacyNumerator right) ∧
      (FitsLegacyNumerator (left + right) ∧ FitsLegacyNumerator (right - left)) := by
  dsimp only [LegacyAlignmentFits]
  rw [max_comm v.exponent u.exponent]

private theorem legacy_inverse_capacity (a u c v : RInfScalar.Coefficient)
    (uValid : LegacyInverseInput u) (vValid : LegacyInverseInput v)
    (clear : ¬ (u.exponent ≠ v.exponent ∧ 126 ≤ max u.exponent v.exponent))
    (cannotAlign : ¬ LegacyAlignmentFits v.numerator v.exponent u.numerator u.exponent) :
    RInfScalar.legacyInverseReference a u c v = .error .capacity := by
  let exponent := max u.exponent v.exponent
  let left := v.numerator * (2 : Int) ^ (exponent - v.exponent)
  let right := u.numerator * (2 : Int) ^ (exponent - u.exponent)
  -- Equal scales need no shift, and the sum and difference of two signed 64-bit words fit.
  have unequal : u.exponent ≠ v.exponent := by
    intro same
    apply cannotAlign
    apply (inverse_alignment_conditions u v).mpr
    simp only [same, max_self, Nat.sub_self, pow_zero, mul_one]
    have ⟨uLow, uHigh⟩ := uValid.numerator
    have ⟨vLow, vHigh⟩ := vValid.numerator
    simp only [FitsLegacyNumerator, I128.min_eq, I128.max_eq]
    exact ⟨⟨by decide, by constructor <;> omega⟩, ⟨by decide, by constructor <;> omega⟩,
      ⟨by constructor <;> omega, by constructor <;> omega⟩⟩
  have belowLimit : exponent < 126 := by omega
  -- If both changed coordinates fit, their sum and difference bound each aligned input.
  have tooWide : ¬ (FitsLegacyNumerator (left + right) ∧ FitsLegacyNumerator (right - left)) := by
    intro fits
    apply cannotAlign
    apply (inverse_alignment_conditions u v).mpr
    change (exponent - v.exponent < 127 ∧ FitsLegacyNumerator left) ∧
      (exponent - u.exponent < 127 ∧ FitsLegacyNumerator right) ∧ _
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fits⟩
    all_goals
      obtain ⟨⟨sumLow, sumHigh⟩, ⟨diffLow, diffHigh⟩⟩ := fits
      simp only [I128.min_eq, I128.max_eq] at sumLow sumHigh diffLow diffHigh
      simp only [FitsLegacyNumerator, I128.min_eq, I128.max_eq]
      constructor <;> omega
  have adjustedCanonical :=
    aligned_legacy_basis_canonical v u vValid.canonical uValid.canonical (fun together => unequal together.1.symm)
  rw [max_comm v.exponent u.exponent] at adjustedCanonical
  have exponentPositive : exponent ≠ 0 := by
    have uLe : u.exponent ≤ exponent := le_max_left _ _
    have vLe : v.exponent ≤ exponent := le_max_right _ _
    omega
  have sumCanonical : (⟨left + right, exponent + 1⟩ : RInfScalar.Coefficient).Canonical :=
    Or.inr (adjustedCanonical.1.resolve_left exponentPositive)
  have differenceCanonical : (⟨right - left, exponent + 1⟩ : RInfScalar.Coefficient).Canonical :=
    Or.inr (adjustedCanonical.2.resolve_left exponentPositive)
  have reject (coordinate : RInfScalar.Coefficient) (canonical : coordinate.Canonical)
      (wide : ¬ FitsLegacyNumerator coordinate.numerator) :
      RInfScalar.legacyCoordinate coordinate.numerator coordinate.exponent = .error .capacity := by
    apply RInfScalar.legacyCoordinate_capacity_of_canonical coordinate canonical
    intro ⟨lower, upper⟩
    apply wide
    simp only [FitsLegacyNumerator, I128.min_eq, I128.max_eq]
    omega
  rw [RInfScalar.legacyInverseReference_of_clear _ _ _ _ clear, legacy_inverse_raw]
  change (⟨a, ⟨right - left, exponent + 1⟩, c, ⟨left + right, exponent + 1⟩⟩ :
    RInfScalar.LegacyCoordinates).mapM (fun value => RInfScalar.legacyCoordinate value.numerator value.exponent) = _
  unfold RInfScalar.LegacyCoordinates.mapM
  cases aResult : RInfScalar.legacyCoordinate a.numerator a.exponent with
  | error error =>
    have same := RInfScalar.legacyCoordinate_error _ _ _ aResult
    simp [aResult, same, Bind.bind, Except.bind]
  | ok aValue =>
    by_cases differenceFits : FitsLegacyNumerator (right - left)
    · have wideSum := reject ⟨left + right, exponent + 1⟩ sumCanonical
        (fun fits => tooWide ⟨fits, differenceFits⟩)
      dsimp only at wideSum
      simp only [aResult, wideSum, Bind.bind, Except.bind]
      cases differenceResult : RInfScalar.legacyCoordinate (right - left) (exponent + 1) with
      | error error =>
        rw [RInfScalar.legacyCoordinate_error _ _ _ differenceResult]
      | ok differenceValue =>
        cases cResult : RInfScalar.legacyCoordinate c.numerator c.exponent with
        | error error => rw [RInfScalar.legacyCoordinate_error _ _ _ cResult]
        | ok cValue => rfl
    · have wideDifference := reject ⟨right - left, exponent + 1⟩ differenceCanonical differenceFits
      dsimp only at wideDifference
      simp [aResult, wideDifference, Bind.bind, Except.bind]

/-- The actual Rust inverse arithmetic and Lean agree on both exact coordinates and capacity. -/
theorem extracted_legacy_inverse_basis_agrees (a u c v : DenominatorPair)
    (uValid : LegacyInverseInput (wideCoefficient u))
    (vValid : LegacyInverseInput (wideCoefficient v)) :
    SparseScalar.from_legacy_inverse_basis a u c v ⦃ answer =>
      (RInfScalar.legacyInverseReference (wideCoefficient a) (wideCoefficient u)
        (wideCoefficient c) (wideCoefficient v)).map some = toKernelLegacyInverseResult answer ⦄ := by
  obtain ⟨u, uExponent⟩ := u
  obtain ⟨v, vExponent⟩ := v
  let uInput : RInfScalar.Coefficient := ⟨u.val, uExponent.val⟩
  let vInput : RInfScalar.Coefficient := ⟨v.val, vExponent.val⟩
  let exponent := core.cmp.impls.OrdU32.max uExponent vExponent
  have exponentValue : exponent.val = max uExponent.val vExponent.val :=
    core.cmp.impls.OrdU32.max_val _ _
  have uWithin : uExponent.val ≤ exponent.val := exponentValue.symm ▸ le_max_left _ _
  have vWithin : vExponent.val ≤ exponent.val := exponentValue.symm ▸ le_max_right _ _
  have upper : exponent.val ≤ 1000000 := exponentValue.symm ▸ max_le uValid.exponent vValid.exponent
  have denominatorLimit : RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val = 126 := by cbv
  have difference : (uExponent != vExponent) = true ↔ uExponent.val ≠ vExponent.val := by
    rw [bne_iff_ne]
    exact (UScalar.eq_equiv _ _).not
  unfold SparseScalar.from_legacy_inverse_basis
  simp only [lift, Std.bind_ok]
  change (if (uExponent != vExponent) = true then _ else _) ⦃ answer =>
    (RInfScalar.legacyInverseReference (wideCoefficient a) uInput (wideCoefficient c) vInput).map some =
      toKernelLegacyInverseResult answer ⦄
  split
  case' isTrue different =>
    split
    case isTrue high =>
      have expected := RInfScalar.legacyInverseReference_of_guard (wideCoefficient a) uInput
        (wideCoefficient c) vInput ⟨difference.mp different, by
          change RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val ≤ exponent.val at high
          rwa [denominatorLimit, exponentValue] at high⟩
      change Result.ok (.Err .Capacity) ⦃ answer =>
        (RInfScalar.legacyInverseReference (wideCoefficient a) uInput (wideCoefficient c) vInput).map some =
          toKernelLegacyInverseResult answer ⦄
      rw [spec_ok, expected]
      rfl
    case' isFalse low =>
      have clear : ¬ (uInput.exponent ≠ vInput.exponent ∧ 126 ≤ max uInput.exponent vInput.exponent) := by
        intro ⟨_, limit⟩
        apply low
        change RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val ≤ exponent.val
        rw [denominatorLimit, exponentValue]
        exact limit
  case' isFalse same =>
    have clear : ¬ (uInput.exponent ≠ vInput.exponent ∧ 126 ≤ max uInput.exponent vInput.exponent) :=
      fun bad => same (difference.mpr bad.1)
  all_goals
    have capacity (bad : ¬ LegacyAlignmentFits v.val vExponent.val u.val uExponent.val) :
        RInfScalar.legacyInverseReference (wideCoefficient a) uInput (wideCoefficient c) vInput =
          .error .capacity := legacy_inverse_capacity _ _ _ _ uValid vValid clear bad
    apply spec_bind (U32.sub_spec (x := exponent) (y := uExponent) uWithin)
    intro uShift shiftU
    have uScale : uShift.val = max uExponent.val vExponent.val - uExponent.val := by
      rw [← exponentValue]
      exact shiftU.1
    apply spec_bind (extracted_legacy_alignment u uShift)
    intro uAnswer uChecked
    split at uChecked
    next =>
      obtain ⟨alignedU, rfl, uValue⟩ := uChecked
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply spec_bind (U32.sub_spec (x := exponent) (y := vExponent) vWithin)
      intro vShift shiftV
      have vScale : vShift.val = max uExponent.val vExponent.val - vExponent.val := by
        rw [← exponentValue]
        exact shiftV.1
      apply spec_bind (extracted_legacy_alignment v vShift)
      intro vAnswer vChecked
      split at vChecked
      next =>
        obtain ⟨alignedV, rfl, vValue⟩ := vChecked
        simp only [Std.bind_ok]
        apply spec_bind (extracted_legacy_sum_and_difference alignedV alignedU)
        intro result checked
        split at checked
        next =>
          obtain ⟨sum, differenceValue, rfl, sumExact, differenceExact⟩ := checked
          simp only [Std.bind_ok]
          apply spec_bind (U32.add_spec (x := exponent) (y := 1#u32) (by scalar_tac))
          intro outputExponent added
          have outputScale : outputExponent.val = max uExponent.val vExponent.val + 1 := by
            have one : (1#u32 : U32).val = 1 := by decide
            rw [added, exponentValue, one]
          have sameRaw : RInfScalar.legacyInverseCoordinates (wideCoefficient a) uInput (wideCoefficient c) vInput =
              ⟨wideCoefficient a, wideCoefficient (differenceValue, outputExponent),
                wideCoefficient c, wideCoefficient (sum, outputExponent)⟩ := by
            rw [legacy_inverse_raw]
            change (⟨wideCoefficient a,
              ⟨u.val * (2 : Int) ^ (max uExponent.val vExponent.val - uExponent.val) -
                v.val * (2 : Int) ^ (max uExponent.val vExponent.val - vExponent.val),
                max uExponent.val vExponent.val + 1⟩,
              wideCoefficient c,
              ⟨v.val * (2 : Int) ^ (max uExponent.val vExponent.val - vExponent.val) +
                u.val * (2 : Int) ^ (max uExponent.val vExponent.val - uExponent.val),
                max uExponent.val vExponent.val + 1⟩⟩ : RInfScalar.LegacyCoordinates) =
              ⟨wideCoefficient a, ⟨differenceValue.val, outputExponent.val⟩,
                wideCoefficient c, ⟨sum.val, outputExponent.val⟩⟩
            rw [outputScale, differenceExact, sumExact, uValue, vValue, uScale, vScale]
          have native : RInfScalar.legacyInverseReference (wideCoefficient a) uInput (wideCoefficient c) vInput =
              kernelLegacyCoordinates a (differenceValue, outputExponent) c (sum, outputExponent) := by
            rw [RInfScalar.legacyInverseReference_of_clear _ _ _ _ clear, sameRaw]
            rfl
          apply spec_bind (extracted_legacy_pack_agrees a (differenceValue, outputExponent) c (sum, outputExponent))
          intro assembled same
          have expected := native.trans same
          cases assembled <;>
            simp [expected, spec_ok, toKernelLegacyResult, toKernelLegacyInverseResult, toKernelError, Except.map]
        next =>
          rename_i failed
          have notFits : ¬ LegacyAlignmentFits v.val vExponent.val u.val uExponent.val := by
            intro allFit
            apply failed
            rw [uValue, vValue, uScale, vScale]
            exact (inverse_alignment_conditions uInput vInput |>.mp allFit).2.2
          rw [checked]
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, spec_ok, capacity notFits, toKernelLegacyInverseResult, toKernelError, Except.map]
      next =>
        rename_i failed
        have notFits : ¬ LegacyAlignmentFits v.val vExponent.val u.val uExponent.val := by
          intro allFit
          apply failed
          rw [vScale]
          exact (inverse_alignment_conditions uInput vInput |>.mp allFit).1
        rw [vChecked]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, spec_ok, capacity notFits, toKernelLegacyInverseResult, toKernelError, Except.map]
    next =>
      rename_i failed
      have notFits : ¬ LegacyAlignmentFits v.val vExponent.val u.val uExponent.val := by
        intro allFit
        apply failed
        rw [uScale]
        exact (inverse_alignment_conditions uInput vInput |>.mp allFit).2.1
      rw [uChecked]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok, capacity notFits, toKernelLegacyInverseResult, toKernelError, Except.map]

private theorem extracted_legacy_array_coordinate (coordinates : LegacyBasisArray) (slot : Usize)
    (within : slot.val < 4) :
    Array.index_usize coordinates slot ⦃ result =>
      wideCoefficient result = legacyArrayCoefficient coordinates ⟨slot.val, within⟩ ⦄ := by
  have inside : slot.val < coordinates.val.length := by
    rw [coordinates.property]
    exact within
  apply spec_mono (Array.index_usize_spec coordinates slot inside)
  intro result read
  unfold legacyArrayCoefficient
  rw [List.getElem?_eq_getElem inside, ← read]
  rfl

private theorem basis_lookup_legacy_input (rust : SparseScalar) (kernel : RInfScalar.Scalar)
    (mapped : kernel.terms = rust.val.map toKernelTerm) (canonical : kernel.Canonical)
    (exponents : ∀ term ∈ rust.val, term.coefficient.exponent.val ≤ 1000000) (index : Fin 4) :
    LegacyInverseInput (RInfScalar.legacyBasisCoefficient kernel.terms index) := by
  unfold RInfScalar.legacyBasisCoefficient
  cases found : kernel.terms.find? (fun term => term.phase == RInfScalar.legacyPhases[index.val]) with
  | none =>
    exact ⟨⟨by decide, by decide⟩, by decide, Or.inl rfl⟩
  | some written =>
    have member := List.mem_of_find?_eq_some found
    have valid := (RInfScalar.Coefficient.valid_parts written.coefficient (canonical.validTerms _ member).2).2
    rw [mapped] at member
    obtain ⟨original, inRust, rfl⟩ := List.mem_map.mp member
    exact ⟨original.coefficient.numerator.hBounds, exponents original inRust, valid⟩

/-- The public inverses agree on every corresponding canonical scalar with bounded coefficient exponents. -/
theorem extracted_checked_to_legacy_agrees (rust : SparseScalar) (kernel : RInfScalar.Scalar)
    (mapped : kernel.terms = rust.val.map toKernelTerm) (canonical : kernel.Canonical)
    (exponents : ∀ term ∈ rust.val, term.coefficient.exponent.val ≤ 1000000) :
    SparseScalar.checked_to_legacy rust ⦃ answer =>
      RInfScalar.checkedToLegacy kernel = toKernelLegacyInverseResult answer ⦄ := by
  unfold SparseScalar.checked_to_legacy
  apply spec_bind (extracted_legacy_basis_scan rust kernel mapped)
  intro scanned matched
  cases scanned with
  | none =>
    rw [spec_ok]
    exact (RInfScalar.checkedToLegacy_none_iff kernel).mpr matched
  | some coordinates =>
    have same := matched.2 canonical.increasing
    apply spec_bind (extracted_legacy_array_coordinate coordinates 0#usize (by decide))
    intro a readA
    apply spec_bind (extracted_legacy_array_coordinate coordinates 1#usize (by decide))
    intro u readU
    apply spec_bind (extracted_legacy_array_coordinate coordinates 2#usize (by decide))
    intro c readC
    apply spec_bind (extracted_legacy_array_coordinate coordinates 3#usize (by decide))
    intro v readV
    have atA : wideCoefficient a = RInfScalar.legacyBasisCoefficient kernel.terms 0 :=
      readA.trans (same 0)
    have atU : wideCoefficient u = RInfScalar.legacyBasisCoefficient kernel.terms 1 :=
      readU.trans (same 1)
    have atC : wideCoefficient c = RInfScalar.legacyBasisCoefficient kernel.terms 2 :=
      readC.trans (same 2)
    have atV : wideCoefficient v = RInfScalar.legacyBasisCoefficient kernel.terms 3 :=
      readV.trans (same 3)
    have uValid : LegacyInverseInput (wideCoefficient u) :=
      atU.symm ▸ basis_lookup_legacy_input rust kernel mapped canonical exponents 1
    have vValid : LegacyInverseInput (wideCoefficient v) :=
      atV.symm ▸ basis_lookup_legacy_input rust kernel mapped canonical exponents 3
    rw [RInfScalar.checkedToLegacy_supported kernel matched.1]
    dsimp only
    rw [← atA, ← atU, ← atC, ← atV]
    exact extracted_legacy_inverse_basis_agrees a u c v uValid vValid

#print axioms extracted_checked_to_legacy_agrees
#print axioms extracted_legacy_inverse_basis_agrees
#print axioms legacy_inverse_capacity

end RInfScalarResearch
