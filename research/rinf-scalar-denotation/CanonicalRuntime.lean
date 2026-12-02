/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QleisliKernel.RInfScalar
import QPTL.RInfCanonical

/-! Compare the actual production scalar with the QPTL exact coefficient model. -/
namespace RInfScalarDenotation

set_option autoImplicit false

open QleisliKernel.RInfScalar QPTL.DyadicCyclotomic

private def asPhase (phase : Phase) : QPTL.RInfScalar.Phase :=
  ⟨phase.numerator, phase.exponent⟩

private def asCoefficient (coefficient : Coefficient) : QPTL.RInfScalar.Coefficient :=
  ⟨coefficient.numerator, coefficient.exponent⟩

private def asTerm (term : Term) : QPTL.RInfScalar.Term :=
  ⟨asPhase term.phase, asCoefficient term.coefficient⟩

private theorem asTerm_injective : Function.Injective asTerm := by
  intro left right equal
  obtain ⟨⟨leftPhase, leftPhaseExponent⟩, ⟨leftNumerator, leftExponent⟩⟩ := left
  obtain ⟨⟨rightPhase, rightPhaseExponent⟩, ⟨rightNumerator, rightExponent⟩⟩ := right
  simpa [asTerm, asPhase, asCoefficient] using equal

private def asScalar (scalar : Scalar) (canonical : scalar.Canonical) : QPTL.RInfScalar.Scalar := by
  refine QPTL.RInfScalar.ofTerms (scalar.terms.map asTerm) ?_ ?_
  · apply List.all_eq_true.mpr
    intro term member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    simpa only [Bool.and_eq_true] using canonical.validTerms original found
  · rw [List.pairwise_map]
    exact canonical.increasing

private theorem asScalar_terms (scalar : Scalar) (canonical : scalar.Canonical) :
    (asScalar scalar canonical).terms = scalar.terms.map asTerm := rfl

private theorem asScalar_canonical (scalar : Scalar) (canonical : scalar.Canonical) :
    (asScalar scalar canonical).Canonical := by
  unfold asScalar
  apply QPTL.RInfScalar.ofTerms_canonical

private noncomputable def coefficientEvaluation (value : Coefficient) : ℂ :=
  coefficientToComplex (coefficient value.numerator value.exponent)

private noncomputable def termEvaluation (term : Term) : ℂ :=
  coefficientEvaluation term.coefficient * phaseEvaluation (asPhase term.phase)

private noncomputable def evaluateTerms (terms : List Term) : ℂ :=
  (terms.map termEvaluation).sum

/-- The fixed complex evaluation of the terms stored by the production Lean scalar. -/
noncomputable def evaluation (scalar : Scalar) : ℂ := evaluateTerms scalar.terms

theorem evaluation_zero : evaluation zero = 0 := rfl
theorem evaluation_one : evaluation one = 1 := by
  simp [evaluation, evaluateTerms, termEvaluation, coefficientEvaluation, one_terms,
    asPhase, phaseEvaluation, coefficientToComplex, coefficient]

private theorem evaluateTerms_cons (term : Term) (terms : List Term) :
    evaluateTerms (term :: terms) = termEvaluation term + evaluateTerms terms := rfl

private theorem evaluateTerms_append (left right : List Term) :
    evaluateTerms (left ++ right) = evaluateTerms left + evaluateTerms right := by
  simp [evaluateTerms, List.sum_append]

private theorem coefficientEvaluation_eq (value : Coefficient) :
    coefficientEvaluation value = (value.numerator : ℂ) / (2 : ℂ) ^ value.exponent := by
  simp [coefficientEvaluation, coefficientToComplex, coefficient]

private theorem two_pow_ne_zero (exponent : Nat) : (2 : ℂ) ^ exponent ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private theorem coefficientEvaluation_aligned (value : Coefficient) (exponent : Nat)
    (fits : value.exponent ≤ exponent) :
    coefficientEvaluation value =
      ((value.numerator : ℂ) * (2 : ℂ) ^ (exponent - value.exponent)) / (2 : ℂ) ^ exponent := by
  rw [coefficientEvaluation_eq]
  apply (div_eq_div_iff (two_pow_ne_zero _) (two_pow_ne_zero _)).2
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel fits]

private theorem termNeg_evaluation (term result : Term) (negated : termNegReference term = .ok result) :
    termEvaluation result = -termEvaluation term := by
  obtain ⟨phase, exponent, numerator⟩ := termNegReference_coordinates negated
  simp [termEvaluation, coefficientEvaluation_eq, phase, exponent, numerator, neg_div]

private theorem negatedTerms_evaluation (terms result : List Term)
    (negated : terms.mapM termNegReference = .ok result) :
    evaluateTerms result = -evaluateTerms terms := by
  induction terms generalizing result with
  | nil =>
    have empty : [] = result := Except.ok.inj negated
    simp [← empty, evaluateTerms]
  | cons term terms ih =>
    cases head : termNegReference term with
    | error error => simp [List.mapM_cons, head, bind, Except.bind] at negated
    | ok flipped =>
      cases tail : terms.mapM termNegReference with
      | error error => simp [List.mapM_cons, head, tail, bind, Except.bind] at negated
      | ok rest =>
        simp [List.mapM_cons, head, tail, bind, Except.bind, pure, Except.pure] at negated
        subst result
        rw [evaluateTerms_cons, evaluateTerms_cons, termNeg_evaluation _ _ head, ih _ tail, neg_add]

/-- Successful production sign reversal denotes complex negation. -/
theorem checkedNeg_evaluation (scalar result : Scalar) (negated : checkedNeg scalar = .ok result) :
    evaluation result = -evaluation scalar := by
  have terms := checkedNeg_terms scalar
  rw [negated] at terms
  exact negatedTerms_evaluation scalar.terms result.terms terms.symm

private theorem addedCoefficient_evaluation (left right : Coefficient) (result : Option Coefficient)
    (added : coefficientAddReference left right = .ok result) :
    result.elim 0 coefficientEvaluation = coefficientEvaluation left + coefficientEvaluation right := by
  let exponent := max left.exponent right.exponent
  let aligned (value : Coefficient) : ℂ :=
    (value.numerator : ℂ) * (2 : ℂ) ^ (exponent - value.exponent)
  rw [coefficientEvaluation_aligned left exponent (le_max_left _ _),
    coefficientEvaluation_aligned right exponent (le_max_right _ _), ← add_div]
  change result.elim 0 coefficientEvaluation = (aligned left + aligned right) / (2 : ℂ) ^ exponent
  have value := coefficientAddReference_value left right result added
  cases result with
  | none =>
    have sum : aligned left + aligned right = 0 := by
      dsimp [aligned, exponent]
      exact_mod_cast value
    simp [sum]
  | some coefficient =>
    obtain ⟨shift, hexponent, numerator⟩ := value
    have fits : coefficient.exponent ≤ exponent := by omega
    have sum : aligned coefficient = aligned left + aligned right := by
      have offset : exponent - coefficient.exponent = shift := by omega
      simp only [aligned, offset]
      dsimp [exponent]
      exact_mod_cast numerator
    change coefficientEvaluation coefficient = _
    rw [coefficientEvaluation_aligned coefficient exponent fits]
    change aligned coefficient / (2 : ℂ) ^ exponent = _
    rw [sum]

private theorem phaseEvaluation_eq_of_compare_eq (left right : Phase)
    (same : compare (left.numerator * 2 ^ right.exponent)
      (right.numerator * 2 ^ left.exponent) = .eq) :
    phaseEvaluation (asPhase left) = phaseEvaluation (asPhase right) := by
  have fractions : (left.numerator : ℂ) / (2 : ℂ) ^ left.exponent =
      (right.numerator : ℂ) / (2 : ℂ) ^ right.exponent :=
    (div_eq_div_iff (two_pow_ne_zero _) (two_pow_ne_zero _)).2 (by
      exact_mod_cast Nat.compare_eq_eq.mp same)
  simp only [phaseEvaluation, asPhase, fractions]

private theorem evaluateTerms_coefficient (phase : Phase) (value : Option Coefficient) :
    evaluateTerms (value.toList.map (Term.mk phase)) =
      value.elim 0 coefficientEvaluation * phaseEvaluation (asPhase phase) := by
  cases value <;> simp [evaluateTerms, termEvaluation]

private theorem mergedTerms_evaluation (fuel : Nat) (left right result : List Term)
    (merged : mergeReference fuel left right = .ok result) :
    evaluateTerms result = evaluateTerms left + evaluateTerms right := by
  induction fuel generalizing left right result with
  | zero =>
    have terms : left ++ right = result := Except.ok.inj merged
    simpa only [← terms] using evaluateTerms_append left right
  | succ fuel ih =>
    cases left with
    | nil =>
      have terms : right = result := Except.ok.inj merged
      simp [← terms, evaluateTerms]
    | cons a as =>
      cases right with
      | nil =>
        have terms : a :: as = result := Except.ok.inj merged
        simp [← terms, evaluateTerms]
      | cons b bs =>
        cases order : compare (a.phase.numerator * 2 ^ b.phase.exponent)
            (b.phase.numerator * 2 ^ a.phase.exponent) with
        | lt =>
          cases tail : mergeReference fuel as (b :: bs) with
          | error error => simp [mergeReference, order, tail, Except.map] at merged
          | ok terms =>
            simp [mergeReference, order, tail, Except.map] at merged
            subst result
            rw [evaluateTerms_cons a terms, ih _ _ _ tail, evaluateTerms_cons a as, add_assoc]
        | gt =>
          cases tail : mergeReference fuel (a :: as) bs with
          | error error => simp [mergeReference, order, tail, Except.map] at merged
          | ok terms =>
            simp [mergeReference, order, tail, Except.map] at merged
            subst result
            rw [evaluateTerms_cons, ih _ _ _ tail, evaluateTerms_cons b bs]
            ring
        | eq =>
          cases addition : coefficientAddReference a.coefficient b.coefficient with
          | error error => simp [mergeReference, order, addition, bind, Except.bind] at merged
          | ok coefficient =>
            cases tail : mergeReference fuel as bs with
            | error error => simp [mergeReference, order, addition, tail, bind, Except.bind] at merged
            | ok terms =>
              simp [mergeReference, order, addition, tail, bind, Except.bind, pure, Except.pure] at merged
              subst result
              rw [evaluateTerms_append, evaluateTerms_coefficient, ih _ _ _ tail,
                addedCoefficient_evaluation _ _ _ addition, evaluateTerms_cons, evaluateTerms_cons]
              simp only [termEvaluation, ← phaseEvaluation_eq_of_compare_eq _ _ order]
              ring

/-- Successful production sparse addition denotes complex addition. -/
theorem checkedAdd_evaluation (left right result : Scalar)
    (added : checkedAdd left right = .ok result) :
    evaluation result = evaluation left + evaluation right := by
  have computed := checkedAdd_eq_reference left right
  rw [added] at computed
  cases reference : mergeReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [reference, Except.map, bind, Except.bind] at computed
  | ok terms =>
    by_cases limit : terms.length > 4096
    · simp [reference, limit, Except.map, bind, Except.bind] at computed
    · simp [reference, limit, Except.map, bind, Except.bind] at computed
      change evaluateTerms result.terms = _
      rw [computed]
      exact mergedTerms_evaluation _ _ _ _ reference

private theorem subtractedCoefficient_evaluation (left right : Coefficient) (result : Option Coefficient)
    (subtracted : coefficientSubReference left right = .ok result) :
    result.elim 0 coefficientEvaluation = coefficientEvaluation left - coefficientEvaluation right := by
  rw [coefficientSubReference_eq_add_neg] at subtracted
  have evaluated := addedCoefficient_evaluation _ _ _ subtracted
  simpa [coefficientEvaluation_eq, neg_div, sub_eq_add_neg] using evaluated

private theorem subtractedTerms_evaluation (fuel : Nat) (left right result : List Term)
    (subtracted : subtractReference fuel left right = .ok result) :
    evaluateTerms result = evaluateTerms left - evaluateTerms right := by
  induction fuel generalizing left right result with
  | zero =>
    cases negated : right.mapM termNegReference with
    | error error => simp [subtractReference, negated, Except.map] at subtracted
    | ok negative =>
      simp [subtractReference, negated, Except.map] at subtracted
      subst result
      rw [evaluateTerms_append, negatedTerms_evaluation _ _ negated, sub_eq_add_neg]
  | succ fuel ih =>
    cases left with
    | nil =>
      simpa [evaluateTerms] using negatedTerms_evaluation right result subtracted
    | cons a as =>
      cases right with
      | nil =>
        have terms : a :: as = result := Except.ok.inj subtracted
        simp [← terms, evaluateTerms]
      | cons b bs =>
        cases order : compare (a.phase.numerator * 2 ^ b.phase.exponent)
            (b.phase.numerator * 2 ^ a.phase.exponent) with
        | lt =>
          cases tail : subtractReference fuel as (b :: bs) with
          | error error => simp [subtractReference, order, tail, Except.map] at subtracted
          | ok terms =>
            simp [subtractReference, order, tail, Except.map] at subtracted
            subst result
            rw [evaluateTerms_cons a terms, ih _ _ _ tail, evaluateTerms_cons a as, add_sub_assoc]
        | gt =>
          cases negated : termNegReference b with
          | error error => simp [subtractReference, order, negated, bind, Except.bind] at subtracted
          | ok negative =>
            cases tail : subtractReference fuel (a :: as) bs with
            | error error => simp [subtractReference, order, negated, tail, bind, Except.bind, Except.map] at subtracted
            | ok terms =>
              simp [subtractReference, order, negated, tail, bind, Except.bind, Except.map] at subtracted
              subst result
              rw [evaluateTerms_cons negative terms, termNeg_evaluation _ _ negated, ih _ _ _ tail,
                evaluateTerms_cons b bs]
              ring
        | eq =>
          cases difference : coefficientSubReference a.coefficient b.coefficient with
          | error error => simp [subtractReference, order, difference, bind, Except.bind] at subtracted
          | ok coefficient =>
            cases tail : subtractReference fuel as bs with
            | error error =>
              simp [subtractReference, order, difference, tail, bind, Except.bind] at subtracted
            | ok terms =>
              simp [subtractReference, order, difference, tail, bind, Except.bind, pure, Except.pure] at subtracted
              subst result
              rw [evaluateTerms_append, evaluateTerms_coefficient, ih _ _ _ tail,
                subtractedCoefficient_evaluation _ _ _ difference, evaluateTerms_cons, evaluateTerms_cons]
              simp only [termEvaluation, ← phaseEvaluation_eq_of_compare_eq _ _ order]
              ring

/-- Successful production sparse subtraction denotes complex subtraction. -/
theorem checkedSub_evaluation (left right result : Scalar)
    (subtracted : checkedSub left right = .ok result) :
    evaluation result = evaluation left - evaluation right := by
  have computed := checkedSub_eq_reference left right
  rw [subtracted] at computed
  cases reference : subtractReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [reference, Except.map, Except.bind] at computed
  | ok terms =>
    by_cases limit : terms.length > maxTerms
    · simp [reference, limit, Except.map, Except.bind] at computed
    · simp [reference, limit, Except.map, Except.bind] at computed
      change evaluateTerms result.terms = _
      rw [computed]
      exact subtractedTerms_evaluation _ _ _ _ reference

private noncomputable def dyadicPhase (numerator : Int) (exponent : Nat) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((numerator : ℂ) / (2 : ℂ) ^ exponent))

private theorem dyadicPhase_integer (numerator : Int) : dyadicPhase numerator 0 = 1 := by
  simpa [dyadicPhase, mul_comm] using Complex.exp_int_mul_two_pi_mul_I numerator

private theorem exp_half_turns (turns : Int) :
    Complex.exp ((turns : ℂ) * (Real.pi * Complex.I)) =
      if turns % 2 != 0 then -1 else 1 := by
  have split : (turns : ℂ) = ((turns / 2 : Int) : ℂ) * 2 + ((turns % 2 : Int) : ℂ) := by
    exact_mod_cast (Int.emod_add_ediv_mul turns 2).symm.trans (Int.add_comm _ _)
  rw [show (turns : ℂ) * (Real.pi * Complex.I) =
      ((turns / 2 : Int) : ℂ) * (2 * Real.pi * Complex.I) +
        ((turns % 2 : Int) : ℂ) * (Real.pi * Complex.I) by rw [split]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  by_cases even : turns % 2 = 0
  · simp [even]
  · have odd : turns % 2 = 1 := by omega
    simp [odd, Complex.exp_pi_mul_I]

private theorem dyadicPhase_half_turns (numerator : Int) (exponent : Nat) (positive : exponent ≠ 0) :
    let half := (2 : Int) ^ (exponent - 1)
    dyadicPhase numerator exponent = (if (numerator / half) % 2 != 0 then -1 else 1) *
      dyadicPhase (numerator % half) exponent := by
  let half := (2 : Int) ^ (exponent - 1)
  have halfValue : (half : ℂ) / (2 : ℂ) ^ exponent = 1 / 2 := by
    have scaled : (2 : ℂ) ^ exponent = (2 : ℂ) ^ (exponent - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr positive)]
    rw [scaled]
    simp only [half, Int.cast_pow, Int.cast_ofNat]
    field_simp [two_pow_ne_zero]
  have split : (numerator : ℂ) = ((numerator % half : Int) : ℂ) +
      ((numerator / half : Int) : ℂ) * (half : ℂ) := by
    exact_mod_cast (Int.emod_add_ediv_mul numerator half).symm
  change dyadicPhase numerator exponent = _
  unfold dyadicPhase
  rw [show 2 * Real.pi * Complex.I * ((numerator : ℂ) / (2 : ℂ) ^ exponent) =
      ((numerator / half : Int) : ℂ) * (Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (((numerator % half : Int) : ℂ) / (2 : ℂ) ^ exponent) by
    rw [split, add_div, mul_div_assoc, halfValue]
    ring, Complex.exp_add, exp_half_turns]

private theorem phaseFromRemainder_evaluation (remainder exponent : Nat) (negative : Bool)
    (phase : Phase) (sign : Bool)
    (stored : phaseFromRemainder remainder exponent negative = .ok (phase, sign)) :
    dyadicPhase remainder exponent = phaseEvaluation (asPhase phase) ∧ sign = negative := by
  unfold phaseFromRemainder at stored
  split at stored
  · contradiction
  · have coordinates := Except.ok.inj stored
    have phaseEq := congrArg Prod.fst coordinates
    have signEq := congrArg Prod.snd coordinates
    simp only at phaseEq signEq
    subst phase
    refine ⟨?_, signEq.symm⟩
    by_cases zero : remainder = 0
    · simp [zero, phase_zero_coordinates, dyadicPhase, phaseEvaluation, asPhase]
    · simp [zero, dyadicPhase, phaseEvaluation, asPhase]

private theorem phaseReductionSpec_evaluation (numerator : Int) (exponent : Nat)
    (phase : Phase) (negative : Bool)
    (reduced : phaseReductionSpec numerator exponent = .ok (phase, negative)) :
    dyadicPhase numerator exponent = (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  unfold phaseReductionSpec at reduced
  split at reduced
  · rename_i integer
    have stored : (Except.ok (⟨0, 0⟩, false) : Except Error (Phase × Bool)) = .ok (phase, negative) := reduced
    obtain ⟨rfl, rfl⟩ : (⟨0, 0⟩ : Phase) = phase ∧ false = negative := by
      simpa only [Except.ok.injEq, Prod.mk.injEq] using stored
    simp [integer, dyadicPhase_integer, phaseEvaluation, asPhase]
  · rename_i fractional
    split at reduced
    · contradiction
    · split at reduced
      · let half := (2 : Int) ^ (exponent - 1)
        obtain ⟨evaluation, sign⟩ := phaseFromRemainder_evaluation
          (numerator % half).toNat exponent ((numerator / half) % 2 != 0) phase negative reduced
        have halfNonzero : half ≠ 0 := pow_ne_zero _ (by decide)
        rw [Int.toNat_of_nonneg (Int.emod_nonneg numerator halfNonzero)] at evaluation
        exact (dyadicPhase_half_turns numerator exponent fractional).trans (by rw [evaluation, sign])
      · split at reduced
        · contradiction
        · rename_i nonnegative
          obtain ⟨evaluation, rfl⟩ := phaseFromRemainder_evaluation numerator.toNat
            exponent false phase negative reduced
          rw [Int.toNat_of_nonneg (show 0 ≤ numerator by omega)] at evaluation
          simpa using evaluation

private theorem phaseReduction_evaluation (numerator : Int) (exponent : Nat)
    (phase : Phase) (negative : Bool)
    (reduced : phaseReductionReference numerator exponent = .ok (phase, negative)) :
    dyadicPhase numerator exponent = (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  obtain ⟨normalized, ⟨shift, hexponent, hvalue⟩, answer⟩ :=
    phaseReductionReference_normalized numerator exponent phase negative reduced
  have fraction : (normalized.numerator : ℂ) / (2 : ℂ) ^ normalized.exponent =
      (numerator : ℂ) / (2 : ℂ) ^ exponent := by
    have fits : normalized.exponent ≤ exponent := by omega
    have offset : exponent - normalized.exponent = shift := by omega
    rw [← coefficientEvaluation_eq normalized, coefficientEvaluation_aligned normalized exponent fits, offset]
    have cast : (normalized.numerator : ℂ) * (2 : ℂ) ^ shift = (numerator : ℂ) := by
      exact_mod_cast hvalue
    rw [cast]
  calc
    dyadicPhase numerator exponent = dyadicPhase normalized.numerator normalized.exponent := by
      unfold dyadicPhase
      rw [fraction]
    _ = _ := phaseReductionSpec_evaluation _ _ phase negative answer

/-- Successful signed phase construction denotes the exact complex root at that dyadic coordinate. -/
theorem checkedPhase_evaluation (numerator : Int) (exponent : Nat) (result : Scalar)
    (created : checkedPhase numerator exponent = .ok result) :
    evaluation result = Complex.exp (2 * Real.pi * Complex.I * ((numerator : ℂ) / (2 : ℂ) ^ exponent)) := by
  have terms := checkedPhase_terms numerator exponent
  rw [created] at terms
  cases reduced : phaseReductionReference numerator exponent with
  | error error => simp [reduced, Except.map] at terms
  | ok answer =>
    obtain ⟨phase, negative⟩ := answer
    simp [reduced, Except.map] at terms
    change evaluateTerms result.terms = dyadicPhase numerator exponent
    rw [terms, phaseReduction_evaluation _ _ _ _ reduced]
    cases negative <;> simp [evaluateTerms, termEvaluation, coefficientEvaluation_eq]

private theorem conjugate_dyadicPhase (numerator : Int) (exponent : Nat) :
    (starRingEnd ℂ) (dyadicPhase numerator exponent) = dyadicPhase (-numerator) exponent := by
  unfold dyadicPhase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat, neg_div]

private theorem conjugate_coefficientEvaluation (value : Coefficient) :
    (starRingEnd ℂ) (coefficientEvaluation value) = coefficientEvaluation value := by
  simp [coefficientEvaluation_eq, map_div₀, map_ofNat]

private theorem termConj_evaluation (term result : Term) (conjugated : termConjReference term = .ok result) :
    termEvaluation result = (starRingEnd ℂ) (termEvaluation term) := by
  rw [termConjReference_reduction] at conjugated
  let numerator : Int := -Int.ofNat term.phase.numerator
  change (phaseReductionReference numerator term.phase.exponent).bind _ = .ok result at conjugated
  cases reduced : phaseReductionReference numerator term.phase.exponent with
  | error error =>
    rw [reduced] at conjugated
    contradiction
  | ok answer =>
    rw [reduced] at conjugated
    obtain ⟨phase, negative⟩ := answer
    have signed := phaseReduction_evaluation (-Int.ofNat term.phase.numerator) _ _ _ reduced
    rw [← conjugate_dyadicPhase] at signed
    have meaning : (starRingEnd ℂ) (phaseEvaluation (asPhase term.phase)) =
        (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
      simpa only [phaseEvaluation, asPhase, dyadicPhase, Int.cast_ofNat] using signed
    have reflected : (starRingEnd ℂ) (termEvaluation term) =
        (if negative then -1 else 1) * termEvaluation { term with phase } := by
      simp only [termEvaluation, map_mul, conjugate_coefficientEvaluation, meaning]
      ring
    cases negative with
    | false =>
      change Except.ok ({ term with phase } : Term) = .ok result at conjugated
      have same := Except.ok.inj conjugated
      subst result
      simp [reflected]
    | true =>
      change termNegReference { term with phase } = .ok result at conjugated
      rw [termNeg_evaluation _ _ conjugated]
      simp [reflected]

private theorem conjugatedTerms_evaluation (terms result : List Term)
    (conjugated : terms.mapM termConjReference = .ok result) :
    evaluateTerms result = (starRingEnd ℂ) (evaluateTerms terms) := by
  induction terms generalizing result with
  | nil =>
    have empty : [] = result := Except.ok.inj conjugated
    simp [← empty, evaluateTerms]
  | cons term terms ih =>
    cases head : termConjReference term with
    | error error => simp [List.mapM_cons, head, bind, Except.bind] at conjugated
    | ok reflected =>
      cases tail : terms.mapM termConjReference with
      | error error => simp [List.mapM_cons, head, tail, bind, Except.bind] at conjugated
      | ok rest =>
        simp [List.mapM_cons, head, tail, bind, Except.bind, pure, Except.pure] at conjugated
        subst result
        simp only [evaluateTerms_cons, termConj_evaluation _ _ head, ih _ tail, map_add]

private theorem evaluateTerms_reverse (terms : List Term) :
    evaluateTerms terms.reverse = evaluateTerms terms := by
  rw [evaluateTerms, List.map_reverse, List.sum_reverse]
  rfl

/-- Successful production conjugation denotes complex conjugation. -/
theorem checkedConj_evaluation (scalar result : Scalar) (conjugated : checkedConj scalar = .ok result) :
    evaluation result = (starRingEnd ℂ) (evaluation scalar) := by
  have computed := checkedConj_terms scalar
  rw [conjugated] at computed
  change evaluateTerms result.terms = (starRingEnd ℂ) (evaluateTerms scalar.terms)
  cases terms : scalar.terms with
  | nil =>
    simp [terms, Except.map] at computed
    simp [computed, evaluateTerms]
  | cons first rest =>
    by_cases zero : first.phase.numerator = 0
    · cases tail : rest.reverse.mapM termConjReference with
      | error error => simp [terms, zero, tail, Except.map] at computed
      | ok reflected =>
        simp [terms, zero, tail, Except.map] at computed
        have real : (starRingEnd ℂ) (termEvaluation first) = termEvaluation first := by
          simp [termEvaluation, phaseEvaluation, asPhase, zero, conjugate_coefficientEvaluation]
        rw [computed, evaluateTerms_cons first reflected, evaluateTerms_cons first rest, map_add, real,
          conjugatedTerms_evaluation _ _ tail, evaluateTerms_reverse]
    · simp only [terms, zero, if_false, Except.map] at computed
      rw [← evaluateTerms_reverse (first :: rest)]
      exact conjugatedTerms_evaluation _ _ computed.symm

private theorem evaluation_asScalar (scalar : Scalar) (canonical : scalar.Canonical) :
    scalarEvaluation (asScalar scalar canonical) = evaluation scalar := by
  unfold scalarEvaluation evaluation evaluateTerms
  rw [asScalar_terms, List.map_map]
  rfl

/-- On canonical inputs, complex evaluation reflects the actual production term list. -/
theorem evaluation_eq_iff_terms (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    evaluation left = evaluation right ↔ left.terms = right.terms := by
  rw [← evaluation_asScalar left leftCanonical, ← evaluation_asScalar right rightCanonical,
    scalarEvaluation_eq_iff_terms _ _ (asScalar_canonical left leftCanonical) (asScalar_canonical right rightCanonical),
    asScalar_terms, asScalar_terms]
  exact (List.map_injective_iff.mpr asTerm_injective).eq_iff

/-- Successful wire reads inherit exact complex equality of their stored terms. -/
theorem decoded_evaluation_eq_iff_terms (leftWire rightWire : String) (left right : Scalar)
    (leftDecoded : decode leftWire = .ok left) (rightDecoded : decode rightWire = .ok right) :
    evaluation left = evaluation right ↔ left.terms = right.terms :=
  evaluation_eq_iff_terms left right
    (decode_canonical leftWire left leftDecoded) (decode_canonical rightWire right rightDecoded)

#print axioms evaluation_eq_iff_terms
#print axioms decoded_evaluation_eq_iff_terms
#print axioms evaluation_one
#print axioms checkedNeg_evaluation
#print axioms checkedAdd_evaluation
#print axioms checkedSub_evaluation
#print axioms checkedPhase_evaluation
#print axioms checkedConj_evaluation

end RInfScalarDenotation
