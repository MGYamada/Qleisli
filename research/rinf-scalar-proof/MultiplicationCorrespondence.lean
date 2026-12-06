import ProductAccumulation
import TermProduct

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel

private abbrev ProductAnswer := core.result.Result SparseScalar ScalarError

private def kernelArray (terms : Vec Term) : Array RInfScalar.Term :=
  (terms.val.map toKernelTerm).toArray

private def arrayAnswer : ProductAnswer → Except RInfScalar.Error (Array RInfScalar.Term)
  | .Ok terms => .ok (kernelArray terms)
  | .Err error => .error (toKernelError error)

private def supportFits : ProductAnswer → Prop
  | .Ok terms => terms.length ≤ MAX_TERMS.val
  | .Err _ => True

private def exponentsFit (terms : List Term) : Prop :=
  ∀ term ∈ terms, term.coefficient.exponent.val ≤ 1000000

private theorem arrayAnswer_terms (answer : ProductAnswer) :
    (arrayAnswer answer).map Array.toList = toKernelResult answer := by
  cases answer <;> rfl

private theorem kernelArray_size (terms : Vec Term) : (kernelArray terms).size = terms.length := by
  simp [kernelArray, Vec.length]

private theorem support_limit : MAX_TERMS.val = RInfScalar.maxTerms := by cbv

private theorem array_answer_reflected (kernel : Except RInfScalar.Error (Array RInfScalar.Term))
    (answer : ProductAnswer) (observed : kernel.map Array.toList = toKernelAccumulationResult answer) :
    kernel = arrayAnswer answer := by
  have lifted := congrArg (Except.map List.toArray) observed
  cases kernel <;> cases answer <;>
    simp_all [Except.map, toKernelAccumulationResult, arrayAnswer, kernelArray]
  exact Array.toList_inj.mp observed

private theorem accumulation_array_answer (terms : Vec Term) (product : Term)
    (fits : terms.length ≤ MAX_TERMS.val) :
    accumulate_product terms product ⦃ answer =>
      RInfScalar.accumulateProduct (kernelArray terms) (toKernelTerm product) =
        arrayAnswer answer ∧ supportFits answer ⦄ := by
  apply spec_mono (extracted_accumulate_product_agrees terms product fits)
  intro answer observed
  have related : RInfScalar.accumulateProduct (kernelArray terms) (toKernelTerm product) =
      arrayAnswer answer := array_answer_reflected _ answer observed
  refine ⟨related, ?_⟩
  cases answer with
  | Err error => trivial
  | Ok result =>
    have bound : (kernelArray terms).size ≤ RInfScalar.maxTerms := by
      simpa only [kernelArray_size, ← support_limit] using fits
    have next := RInfScalar.accumulateProduct_support_bound (kernelArray terms)
      (kernelArray result) (toKernelTerm product) bound related
    simpa only [supportFits, kernelArray_size, support_limit] using next

private theorem row_loop_agrees (remaining : Nat) (terms : Vec Term) (left : Term)
    (right : Slice Term) (index : Usize) (within : index.val ≤ right.length)
    (distance : right.length - index.val = remaining) (fits : terms.length ≤ MAX_TERMS.val)
    (leftFits : left.coefficient.exponent.val ≤ 1000000) (rightFits : exponentsFit right.val) :
    multiply_row_loop terms left right index ⦃ answer =>
      RInfScalar.multiplyRowReference (kernelArray terms) (toKernelTerm left)
        ((right.val.drop index.val).map toKernelTerm) = arrayAnswer answer ∧ supportFits answer ⦄ := by
  induction remaining generalizing terms index with
  | zero =>
    have exhausted : right.length ≤ index.val := by omega
    have closed : ¬ index < Slice.len right := by
      change ¬ index.val < (Slice.len right).val
      rw [Slice.len_val]
      omega
    unfold multiply_row_loop
    rw [loop.eq_def]
    simp [multiply_row_loop.body, closed, List.drop_eq_nil_iff.2 exhausted,
      RInfScalar.multiplyRowReference_nil, arrayAnswer, supportFits, fits]
  | succ remaining ih =>
    have available : index.val < right.length := by omega
    have openRange : index < Slice.len right := by
      change index.val < (Slice.len right).val
      rwa [Slice.len_val]
    have machineBound : right.length ≤ Usize.max := right.property
    have continueRow (next : Vec Term) (nextFits : next.length ≤ MAX_TERMS.val) :
        (do
          let cursor ← index + 1#usize
          multiply_row_loop next left right cursor) ⦃ answer =>
            RInfScalar.multiplyRowReference (kernelArray next) (toKernelTerm left)
              ((right.val.drop (index.val + 1)).map toKernelTerm) = arrayAnswer answer ∧
              supportFits answer ⦄ := by
      apply spec_bind (advance_index index (by omega))
      intro cursor advanced
      simpa only [advanced] using
        ih next cursor (by omega) (by omega) nextFits
    unfold multiply_row_loop
    rw [loop.eq_def]
    dsimp only
    unfold multiply_row_loop.body
    rw [ite_eq_left openRange]
    simp only [Std.bind_assoc]
    apply spec_bind (Slice.index_usize_spec right index available)
    intro current found
    have currentFits : current.coefficient.exponent.val ≤ 1000000 :=
      rightFits current (found ▸ List.getElem_mem available)
    apply spec_bind (extracted_term_product_agrees left current leftFits currentFits)
    intro pair matched
    rw [List.drop_eq_getElem_cons available, ← found, List.map_cons,
      RInfScalar.multiplyRowReference_cons, matched]
    cases pair with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, toKernelTermProductResult, arrayAnswer, supportFits]
    | Ok term =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases term with
      | none =>
        simp only [toKernelTermProductResult, Option.map_none, Std.bind_assoc, Std.bind_ok]
        change (do
          let cursor ← index + 1#usize
          multiply_row_loop terms left right cursor) ⦃ _ ⦄
        exact continueRow terms fits
      | some product =>
        simp only [toKernelTermProductResult, Option.map_some, Std.bind_assoc]
        apply spec_bind (accumulation_array_answer terms product fits)
        intro combined result
        rw [result.1]
        cases combined with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, arrayAnswer, supportFits]
        | Ok next =>
          simp only [arrayAnswer, Std.bind_ok, Std.bind_assoc]
          change (do
            let cursor ← index + 1#usize
            multiply_row_loop next left right cursor) ⦃ _ ⦄
          exact continueRow next result.2

private theorem row_agrees (terms : Vec Term) (left : Term) (right : Slice Term)
    (fits : terms.length ≤ MAX_TERMS.val) (leftFits : left.coefficient.exponent.val ≤ 1000000)
    (rightFits : exponentsFit right.val) :
    multiply_row terms left right ⦃ answer =>
      RInfScalar.multiplyRowReference (kernelArray terms) (toKernelTerm left)
        (right.val.map toKernelTerm) = arrayAnswer answer ∧ supportFits answer ⦄ := by
  have row := row_loop_agrees right.length terms left right 0#usize (by scalar_tac)
    (by scalar_tac) fits leftFits rightFits
  simpa only [multiply_row, UScalar.ofNatCore_val_eq, List.drop_zero] using row

private theorem supports_loop_agrees (remaining : Nat) (terms left right : Vec Term) (index : Usize)
    (within : index.val ≤ left.length) (distance : left.length - index.val = remaining)
    (fits : terms.length ≤ MAX_TERMS.val) (leftFits : exponentsFit left.val)
    (rightFits : exponentsFit right.val) :
    SparseScalar.checked_mul_loop left right terms index ⦃ answer =>
      RInfScalar.multiplySupportsReference (kernelArray terms) (right.val.map toKernelTerm)
        ((left.val.drop index.val).map toKernelTerm) = arrayAnswer answer ∧ supportFits answer ⦄ := by
  induction remaining generalizing terms index with
  | zero =>
    have exhausted : left.length ≤ index.val := by omega
    have closed : ¬ index < Vec.len left := by
      change ¬ index.val < (Vec.len left).val
      rw [Vec.len_val]
      omega
    unfold SparseScalar.checked_mul_loop
    rw [loop.eq_def]
    simp [SparseScalar.checked_mul_loop.body, closed, List.drop_eq_nil_iff.2 exhausted,
      RInfScalar.multiplySupportsReference_nil, arrayAnswer, supportFits, fits]
  | succ remaining ih =>
    have available : index.val < left.length := by omega
    have openRange : index < Vec.len left := by
      change index.val < (Vec.len left).val
      rwa [Vec.len_val]
    have machineBound : left.length ≤ Usize.max := left.property
    unfold SparseScalar.checked_mul_loop
    rw [loop.eq_def]
    dsimp only
    unfold SparseScalar.checked_mul_loop.body
    rw [ite_eq_left openRange, Vec.index_slice_index]
    simp only [Std.bind_assoc]
    apply spec_bind (Vec.index_usize_spec left index available)
    intro current found
    have currentFits : current.coefficient.exponent.val ≤ 1000000 :=
      leftFits current (found ▸ List.getElem_mem available)
    apply spec_bind (row_agrees terms current (Vec.deref right) fits currentFits
      (by simpa [Vec.deref] using rightFits))
    intro row matched
    rw [List.drop_eq_getElem_cons available, ← found, List.map_cons, RInfScalar.multiplySupportsReference_cons]
    have rightTerms : ((Vec.deref right).val.map toKernelTerm) = right.val.map toKernelTerm := by
      simp [Vec.deref]
    rw [rightTerms] at matched
    rw [matched.1]
    cases row with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, arrayAnswer, supportFits]
    | Ok next =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, arrayAnswer, Std.bind_ok, Std.bind_assoc]
      apply spec_bind (advance_index index (by omega))
      intro cursor advanced
      change SparseScalar.checked_mul_loop left right next cursor ⦃ _ ⦄
      simpa only [advanced, arrayAnswer] using ih next cursor (by omega) (by omega) matched.2

private theorem vector_empty_agrees (terms : Vec Term) :
    Vec.is_empty terms = .ok (terms.val.map toKernelTerm).isEmpty := by
  cases termsList : terms.val <;> simp [Vec.is_empty, Vec.length, termsList]

/-- The checked sparse product matches production Lean on both mapped operand supports. -/
theorem extracted_and_kernel_checked_mul (left right : SparseScalar) (kernelLeft kernelRight : RInfScalar.Scalar)
    (leftMapped : kernelLeft.terms = left.val.map toKernelTerm)
    (rightMapped : kernelRight.terms = right.val.map toKernelTerm)
    (leftFits : exponentsFit left.val) (rightFits : exponentsFit right.val) :
    SparseScalar.checked_mul left right ⦃ answer =>
      (RInfScalar.checkedMul kernelLeft kernelRight).map RInfScalar.Scalar.terms = toKernelResult answer ⦄ := by
  unfold SparseScalar.checked_mul
  rw [RInfScalar.checkedMul_terms, leftMapped, rightMapped, vector_empty_agrees, Std.bind_ok]
  cases leftEmpty : (left.val.map toKernelTerm).isEmpty with
  | true =>
    simp [SparseScalar.zero, toKernelResult]
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [vector_empty_agrees, Std.bind_ok]
    cases rightEmpty : (right.val.map toKernelTerm).isEmpty with
    | true =>
      simp [SparseScalar.zero, toKernelResult]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have positive : 0 < right.length := by
        cases terms : right.val with
        | nil => simp [terms] at rightEmpty
        | cons head tail => simp [Vec.length, terms]
      apply spec_bind (Usize.div_spec MAX_PRODUCT_PAIRS (y := Vec.len right) (by
        rw [Vec.len_val]
        omega))
      intro quota divided
      have limit : MAX_PRODUCT_PAIRS.val = RInfScalar.maxProductPairs := by cbv
      have quotaValue : quota.val = RInfScalar.maxProductPairs / right.length := by
        simpa only [Vec.len_val, limit] using divided
      have guard : quota < Vec.len left ↔
          RInfScalar.maxProductPairs < (left.val.map toKernelTerm).length * (right.val.map toKernelTerm).length := by
        rw [UScalar.lt_equiv, quotaValue, Vec.len_val, Nat.div_lt_iff_lt_mul positive]
        simp only [List.length_map, Vec.length]
      by_cases tooMany : quota < Vec.len left
      · rw [ite_eq_left tooMany, ite_eq_left (guard.1 tooMany)]
        simp [toKernelResult, toKernelError]
      · rw [ite_eq_right tooMany, ite_eq_right (fun over => tooMany (guard.2 over))]
        have traversed := supports_loop_agrees left.length (Vec.new Term) left right 0#usize
          (by scalar_tac) (by scalar_tac) (by simp [Vec.length]) leftFits rightFits
        apply spec_mono traversed
        intro answer matched
        have computed : RInfScalar.multiplySupportsReference #[] (right.val.map toKernelTerm)
            (left.val.map toKernelTerm) = arrayAnswer answer := by
          simpa only [kernelArray, Vec.from_val, List.map_nil, UScalar.ofNatCore_val_eq, List.drop_zero] using
            matched.1
        rw [computed, arrayAnswer_terms]

#print axioms extracted_and_kernel_checked_mul

private def rawKernelTerm (raw : RawTerm) : RInfScalar.Term :=
  ⟨⟨raw.phase_numerator.val, raw.phase_exponent.val⟩,
    ⟨raw.coefficient_numerator.val, raw.coefficient_exponent.val⟩⟩

private def basisAnswer : core.result.Result (Option Phase) ScalarError →
    Except RInfScalar.Error (Option RInfScalar.Phase)
  | .Ok phase => .ok (phase.map toKernelPhase)
  | .Err error => .error (toKernelError error)

private theorem basis_normalization_agrees (raw : Phase) :
    Phase.normalize_basis raw ⦃ answer =>
      RInfScalar.normalizeBasisReference (toKernelPhase raw) = basisAnswer answer ⦄ := by
  unfold Phase.normalize_basis
  by_cases machineZero : raw.numerator = 0#u64
  · simp [machineZero, toKernelPhase, basisAnswer, RInfScalar.normalizeBasisReference, Phase.ZERO]
    rfl
  · rw [ite_eq_right machineZero]
    let widened := UScalar.hcast .I128 raw.numerator
    have machineBound : raw.numerator.val < 2 ^ 64 := by scalar_tac
    have cast : widened.val = (raw.numerator.val : Int) := by
      rw [UScalar.hcast_val_eq]
      change Int.bmod (raw.numerator.val : Int) (2 ^ 128) = _
      apply Int.bmod_eq_of_le <;> omega
    have nonzero : raw.numerator.val ≠ 0 := by scalar_tac
    have widenedNonzero : widened.val ≠ 0 := by rw [cast]; omega
    simp only [lift, Std.bind_ok]
    apply spec_bind (extracted_normalize_denominator (widened, raw.exponent) widenedNonzero)
    intro reduced ⟨⟨shift, exponent, scaled⟩, canonical⟩
    simp only at exponent scaled
    rw [cast] at scaled
    have positive : 0 < reduced.1.val := by
      have power : 0 < (2 : Int) ^ shift := Int.pow_pos (by decide)
      have productPositive : 0 < reduced.1.val * (2 : Int) ^ shift := by rw [scaled]; omega
      exact Int.pos_of_mul_pos_left productPositive (by omega)
    have numeratorFits : reduced.1.val < (2 : Int) ^ 64 := by
      have small : reduced.1.val ≤ (raw.numerator.val : Int) :=
        Int.le_of_dvd (by omega) ⟨(2 : Int) ^ shift, scaled.symm⟩
      omega
    let phase : Phase := ⟨IScalar.hcast .U64 reduced.1, reduced.2⟩
    have rawCast : phase.numerator.val = reduced.1.val.toNat := by
      change (IScalar.hcast .U64 reduced.1).val = _
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (Int.le_of_lt positive)]
      exact numeratorFits
    have valueEq : toKernelPhase phase = ⟨reduced.1.val.toNat, reduced.2.val⟩ := by
      change RInfScalar.Phase.mk phase.numerator.val phase.exponent.val = _
      rw [rawCast]
    have observes := RInfScalar.normalizeBasisReference_of_reduction (toKernelPhase raw)
      ⟨reduced.1.val, reduced.2.val⟩ nonzero machineBound ⟨shift, exponent, scaled⟩ canonical
    have related : RInfScalar.normalizeBasisReference (toKernelPhase raw) =
        (if !(toKernelPhase phase).valid then .ok none
          else if reduced.2.val > 1000000 then .error .capacity else .ok (some (toKernelPhase phase))) := by
      simp only [valueEq]
      exact observes
    change (do
      let valid ← Phase.valid phase
      if valid then
        if reduced.2 > MAX_EXPONENT then Result.ok (core.result.Result.Err ScalarError.Capacity)
        else Result.ok (core.result.Result.Ok (some phase))
      else Result.ok (core.result.Result.Ok none)) ⦃ _ ⦄
    apply spec_bind (extracted_phase_valid phase)
    intro valid checked
    have sameValid : (toKernelPhase phase).valid = valid := by
      exact Bool.eq_iff_iff.mpr ((RInfScalar.Phase.valid_iff (toKernelPhase phase)).trans checked.symm)
    rw [related, sameValid]
    have maxExponent : MAX_EXPONENT.val = 1000000 := by cbv
    cases valid with
    | false => simp [basisAnswer]
    | true =>
      simp only [ite_true, UScalar.lt_equiv, maxExponent, Bool.not_true, Bool.false_eq_true, ite_false]
      split <;> exact (spec_ok _).mpr rfl

private abbrev NormalizationAnswer := core.result.Result (Option SparseScalar) ScalarError

private def normalizationAnswer : NormalizationAnswer → Except RInfScalar.Error (Option (Array RInfScalar.Term))
  | .Ok terms => .ok (terms.map kernelArray)
  | .Err error => .error (toKernelError error)

private def normalizationFits : NormalizationAnswer → Prop
  | .Ok (some terms) => terms.length ≤ MAX_TERMS.val
  | _ => True

private theorem normalization_step_agrees (terms : Vec Term) (raw : RawTerm)
    (fits : terms.length ≤ MAX_TERMS.val) :
    normalize_support_step terms raw ⦃ answer =>
      RInfScalar.normalizeSupportStep (kernelArray terms) (rawKernelTerm raw) =
        normalizationAnswer answer ∧ normalizationFits answer ⦄ := by
  unfold normalize_support_step
  apply spec_bind (basis_normalization_agrees ⟨raw.phase_numerator, raw.phase_exponent⟩)
  intro basis matched
  simp only [RInfScalar.normalizeSupportStep, rawKernelTerm, ← show
    toKernelPhase ⟨raw.phase_numerator, raw.phase_exponent⟩ =
      ⟨raw.phase_numerator.val, raw.phase_exponent.val⟩ from rfl, matched]
  cases basis with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, basisAnswer, normalizationAnswer, normalizationFits]
  | Ok optional =>
    cases optional with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch, basisAnswer, normalizationAnswer, normalizationFits]
    | some phase =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, basisAnswer, Option.map_some]
      have rawFits : ¬ (raw.coefficient_numerator.val < -((2 : Int) ^ 127) ∨
          (2 : Int) ^ 127 ≤ raw.coefficient_numerator.val) := by scalar_tac
      have magnitude : raw.coefficient_numerator.val.natAbs < 2 ^ 128 := by omega
      apply spec_bind (extracted_normalize_coefficient raw.coefficient_numerator raw.coefficient_exponent)
      intro coeff reduced
      have agrees := normalized_coefficients_agree _ _ reduced
        (RInfScalar.normalizedCoefficientReference_spec _ _ magnitude)
      simp only [rawFits, ite_false, agrees]
      cases coeff with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, toKernelCoefficientResult, normalizationAnswer, normalizationFits]
      | Ok coefficient =>
        cases coefficient with
        | none =>
          simp [toKernelCoefficientResult, normalizationAnswer, normalizationFits, fits]
        | some coefficient =>
          have maxExponent : MAX_EXPONENT.val = 1000000 := by cbv
          simp only [Std.bind_ok, toKernelCoefficientResult, Option.map_some]
          let product : Term := ⟨phase, coefficient⟩
          by_cases large : coefficient.exponent > MAX_EXPONENT
          · rw [ite_eq_left large]
            have bound : coefficient.exponent.val > 1000000 := by
              simpa only [UScalar.lt_equiv, maxExponent] using large
            apply (spec_ok _).mpr
            change ((if coefficient.exponent.val > 1000000 then .error .capacity
              else (RInfScalar.accumulateProduct (kernelArray terms) (toKernelTerm product)).map some) =
                Except.error RInfScalar.Error.capacity) ∧ True
            simp [bound]
          · rw [ite_eq_right large]
            have bound : ¬ coefficient.exponent.val > 1000000 := by
              simpa only [UScalar.lt_equiv, maxExponent] using large
            apply spec_bind (accumulation_array_answer terms product fits)
            intro answer observed
            have step : ((if coefficient.exponent.val > 1000000 then .error .capacity
              else (RInfScalar.accumulateProduct (kernelArray terms) (toKernelTerm product)).map some) :
                Except RInfScalar.Error (Option (Array RInfScalar.Term))) = (arrayAnswer answer).map some := by
              simp only [bound, ite_false, observed.1]
            change (do
              let branch ← core.result.Result.Insts.CoreOpsTry.branch answer
              match branch with
              | .Continue next => Result.ok (core.result.Result.Ok (some next))
              | .Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option (Vec Term)) (core.convert.FromSame ScalarError) residual) ⦃ result =>
                (if coefficient.exponent.val > 1000000 then .error .capacity
                  else (RInfScalar.accumulateProduct (kernelArray terms) (toKernelTerm product)).map some) =
                    normalizationAnswer result ∧ normalizationFits result ⦄
            rw [step]
            cases answer <;>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, normalizationAnswer, normalizationFits, arrayAnswer,
                Except.map, supportFits] at observed ⊢
            exact observed.2

private theorem normalization_loop_agrees (raw : Slice RawTerm) (remaining : Nat)
    (terms : Vec Term) (index : Usize) (within : index.val ≤ raw.length)
    (distance : raw.length - index.val = remaining) (fits : terms.length ≤ MAX_TERMS.val) :
    SparseScalar.checked_normalize_loop raw terms index ⦃ answer =>
      RInfScalar.normalizeSupportFrom (kernelArray terms) ((raw.val.drop index.val).map rawKernelTerm) =
        normalizationAnswer answer ⦄ := by
  induction remaining generalizing terms index with
  | zero =>
    have exhausted : raw.length ≤ index.val := by omega
    have closed : ¬ index < Slice.len raw := by
      change ¬ index.val < (Slice.len raw).val
      rw [Slice.len_val]
      omega
    unfold SparseScalar.checked_normalize_loop
    rw [loop.eq_def]
    simp [SparseScalar.checked_normalize_loop.body, closed, List.drop_eq_nil_iff.2 exhausted,
      RInfScalar.normalizeSupportFrom_nil, normalizationAnswer]
  | succ remaining ih =>
    have available : index.val < raw.length := by omega
    have openRange : index < Slice.len raw := by
      change index.val < (Slice.len raw).val
      rwa [Slice.len_val]
    have machineBound : raw.length ≤ Usize.max := raw.property
    unfold SparseScalar.checked_normalize_loop
    rw [loop.eq_def]
    dsimp only
    unfold SparseScalar.checked_normalize_loop.body
    rw [ite_eq_left openRange]
    simp only [Std.bind_assoc]
    apply spec_bind (Slice.index_usize_spec raw index available)
    intro current found
    apply spec_bind (normalization_step_agrees terms current fits)
    intro answer observed
    rw [List.drop_eq_getElem_cons available, ← found, List.map_cons, RInfScalar.normalizeSupportFrom_cons, observed.1]
    cases answer with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, normalizationAnswer]
    | Ok optional =>
      cases optional with
      | none => simp [core.result.Result.Insts.CoreOpsTry.branch, normalizationAnswer]
      | some next =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc,
          normalizationAnswer, Option.map_some]
        change (do
          let cursor ← index + 1#usize
          SparseScalar.checked_normalize_loop raw next cursor) ⦃ _ ⦄
        apply spec_bind (advance_index index (by omega))
        intro cursor advanced
        change SparseScalar.checked_normalize_loop raw next cursor ⦃ answer =>
          RInfScalar.normalizeSupportFrom (kernelArray next) ((raw.val.drop (index.val + 1)).map rawKernelTerm) =
            normalizationAnswer answer ⦄
        simpa only [advanced] using ih next cursor (by omega) (by omega) observed.2

/-- The extracted Rust normalizer and the production Lean normalizer return identical terms or errors. -/
theorem extracted_and_kernel_checked_normalize (raw : Slice RawTerm) :
    SparseScalar.checked_normalize raw ⦃ answer =>
      (RInfScalar.checkedNormalize (raw.val.map rawKernelTerm)).map (Option.map RInfScalar.Scalar.terms) =
        (normalizationAnswer answer).map (Option.map Array.toList) ⦄ := by
  unfold SparseScalar.checked_normalize RInfScalar.checkedNormalize
  have limit : MAX_NORMALIZE_TERMS.val = RInfScalar.maxNormalizeTerms := by cbv
  by_cases large : Slice.len raw > MAX_NORMALIZE_TERMS
  · have oversized : (raw.val.map rawKernelTerm).length > RInfScalar.maxNormalizeTerms := by
      simpa only [List.length_map, UScalar.lt_equiv, Slice.len_val, limit] using large
    simp only [large, oversized, ite_true]
    exact (spec_ok _).mpr rfl
  · have bounded : ¬ (raw.val.map rawKernelTerm).length > RInfScalar.maxNormalizeTerms := by
      simpa only [List.length_map, UScalar.lt_equiv, Slice.len_val, limit] using large
    simp only [large, bounded, ite_false]
    apply spec_mono (normalization_loop_agrees raw raw.length (Vec.new Term) 0#usize
      (by scalar_tac) (by scalar_tac) (by cbv))
    intro answer matched
    change RInfScalar.normalizeSupportFrom #[] (raw.val.map rawKernelTerm) = normalizationAnswer answer at matched
    rw [matched]
    cases answer with
    | Err error => rfl
    | Ok terms => cases terms <;> rfl

#print axioms extracted_and_kernel_checked_normalize

end RInfScalarResearch
