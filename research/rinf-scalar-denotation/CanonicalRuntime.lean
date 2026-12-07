/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QleisliKernel.RInfScalar
import QPTL.RInfCanonical
import ScalarModel

/-! Compare the actual production scalar with the QPTL exact coefficient model. -/
namespace RInfScalarDenotation

set_option autoImplicit false

open QleisliKernel.RInfScalar QPTL.DyadicCyclotomic

deriving instance ReflBEq, LawfulBEq for Phase, Coefficient, Term, Scalar

def asPhase (phase : Phase) : QPTL.RInfScalar.Phase :=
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

private def asTerms (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true)
    (ordered : terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) : QPTL.RInfScalar.Scalar := by
  refine QPTL.RInfScalar.ofTerms (terms.map asTerm) ?_ ?_
  · apply List.all_eq_true.mpr
    intro term member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    change (original.phase.valid && original.coefficient.valid) = true
    simpa only [Bool.and_eq_true] using valid original found
  · rw [List.pairwise_map]
    exact ordered

private def asScalar (scalar : Scalar) (canonical : scalar.Canonical) : QPTL.RInfScalar.Scalar :=
  asTerms scalar.terms canonical.validTerms canonical.increasing

private theorem asScalar_terms (scalar : Scalar) (canonical : scalar.Canonical) :
    (asScalar scalar canonical).terms = scalar.terms.map asTerm := rfl

/-- Embed a production dyadic coefficient in the fixed complex field. -/
noncomputable def coefficientEvaluation (value : Coefficient) : ℂ :=
  coefficientToComplex (coefficient value.numerator value.exponent)

noncomputable def termEvaluation (term : Term) : ℂ :=
  coefficientEvaluation term.coefficient * phaseEvaluation (asPhase term.phase)

noncomputable def evaluateTerms (terms : List Term) : ℂ :=
  (terms.map termEvaluation).sum

/-- The fixed complex evaluation of the terms stored by the production Lean scalar. -/
noncomputable def evaluation (scalar : Scalar) : ℂ := evaluateTerms scalar.terms

theorem evaluation_zero : evaluation zero = 0 := rfl
theorem evaluation_one : evaluation one = 1 := by
  simp [evaluation, evaluateTerms, termEvaluation, coefficientEvaluation, one_terms,
    asPhase, phaseEvaluation, coefficientToComplex, coefficient]

theorem evaluateTerms_cons (term : Term) (terms : List Term) :
    evaluateTerms (term :: terms) = termEvaluation term + evaluateTerms terms := rfl

private theorem evaluateTerms_append (left right : List Term) :
    evaluateTerms (left ++ right) = evaluateTerms left + evaluateTerms right := by
  simp [evaluateTerms, List.sum_append]

theorem coefficientEvaluation_eq (value : Coefficient) :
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
          | error error => simp [mergeReference_succ, order, tail, Except.map] at merged
          | ok terms =>
            simp [mergeReference_succ, order, tail, Except.map] at merged
            subst result
            rw [evaluateTerms_cons a terms, ih _ _ _ tail, evaluateTerms_cons a as, add_assoc]
        | gt =>
          cases tail : mergeReference fuel (a :: as) bs with
          | error error => simp [mergeReference_succ, order, tail, Except.map] at merged
          | ok terms =>
            simp [mergeReference_succ, order, tail, Except.map] at merged
            subst result
            rw [evaluateTerms_cons, ih _ _ _ tail, evaluateTerms_cons b bs]
            ring
        | eq =>
          cases addition : coefficientAddReference a.coefficient b.coefficient with
          | error error => simp [mergeReference_succ, order, addition, bind, Except.bind] at merged
          | ok coefficient =>
            cases tail : mergeReference fuel as bs with
            | error error => simp [mergeReference_succ, order, addition, tail, bind, Except.bind] at merged
            | ok terms =>
              simp [mergeReference_succ, order, addition, tail, bind, Except.bind, pure, Except.pure] at merged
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
    | error error => simp [subtractReference_zero, negated, Except.map] at subtracted
    | ok negative =>
      simp [subtractReference_zero, negated, Except.map] at subtracted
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
          | error error => simp [subtractReference_succ, order, tail, Except.map] at subtracted
          | ok terms =>
            simp [subtractReference_succ, order, tail, Except.map] at subtracted
            subst result
            rw [evaluateTerms_cons a terms, ih _ _ _ tail, evaluateTerms_cons a as, add_sub_assoc]
        | gt =>
          cases negated : termNegReference b with
          | error error => simp [subtractReference_succ, order, negated, bind, Except.bind] at subtracted
          | ok negative =>
            cases tail : subtractReference fuel (a :: as) bs with
            | error error => simp [subtractReference_succ, order, negated, tail, bind, Except.bind, Except.map] at subtracted
            | ok terms =>
              simp [subtractReference_succ, order, negated, tail, bind, Except.bind, Except.map] at subtracted
              subst result
              rw [evaluateTerms_cons negative terms, termNeg_evaluation _ _ negated, ih _ _ _ tail,
                evaluateTerms_cons b bs]
              ring
        | eq =>
          cases difference : coefficientSubReference a.coefficient b.coefficient with
          | error error => simp [subtractReference_succ, order, difference, bind, Except.bind] at subtracted
          | ok coefficient =>
            cases tail : subtractReference fuel as bs with
            | error error =>
              simp [subtractReference_succ, order, difference, tail, bind, Except.bind] at subtracted
            | ok terms =>
              simp [subtractReference_succ, order, difference, tail, bind, Except.bind, pure, Except.pure] at subtracted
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

noncomputable def dyadicPhase (numerator : Int) (exponent : Nat) : ℂ :=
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

theorem conjugate_dyadicPhase (numerator : Int) (exponent : Nat) :
    (starRingEnd ℂ) (dyadicPhase numerator exponent) = dyadicPhase (-numerator) exponent := by
  unfold dyadicPhase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat, neg_div]

theorem conjugate_coefficientEvaluation (value : Coefficient) :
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
      simp only [phaseEvaluation, asPhase, dyadicPhase] at signed ⊢
      exact signed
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

theorem evaluateTerms_reverse (terms : List Term) :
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
    · simp only [terms, zero, ite_false, Except.map] at computed
      rw [← evaluateTerms_reverse (first :: rest)]
      exact conjugatedTerms_evaluation _ _ computed.symm

theorem dyadicPhase_add (left right : Int) (exponent : Nat) :
    dyadicPhase (left + right) exponent = dyadicPhase left exponent * dyadicPhase right exponent := by
  simp only [dyadicPhase, Int.cast_add, add_div, mul_add, Complex.exp_add]

theorem phaseEvaluation_aligned (phase : Phase) (exponent : Nat)
    (fits : phase.exponent ≤ exponent) :
    phaseEvaluation (asPhase phase) =
      dyadicPhase (Int.ofNat (phase.numerator <<< (exponent - phase.exponent))) exponent := by
  have value := coefficientEvaluation_aligned ⟨Int.ofNat phase.numerator, phase.exponent⟩ exponent fits
  rw [coefficientEvaluation_eq] at value
  have cast (numerator : Nat) : (Int.ofNat numerator : ℂ) = (numerator : ℂ) :=
    Int.cast_natCast numerator
  simpa only [phaseEvaluation, asPhase, dyadicPhase, Nat.shiftLeft_eq, cast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun turn => Complex.exp (2 * Real.pi * Complex.I * turn)) value

theorem dyadicPhase_mod (numerator : Int) (exponent : Nat) :
    dyadicPhase (numerator % (2 : Int) ^ exponent) exponent = dyadicPhase numerator exponent := by
  let turn : Int := (2 : Int) ^ exponent
  have period : dyadicPhase (numerator / turn * turn) exponent = 1 := by
    simp only [dyadicPhase, Int.cast_mul, turn, Int.cast_pow, Int.cast_ofNat,
      mul_div_cancel_right₀ _ (two_pow_ne_zero exponent)]
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I (numerator / turn)
  conv_rhs => rw [← Int.emod_add_ediv_mul numerator turn]
  rw [dyadicPhase_add, period, mul_one]

theorem dyadicPhase_half (exponent : Nat) (nonzero : exponent ≠ 0) :
    dyadicPhase ((2 : Int) ^ (exponent - 1)) exponent = -1 := by
  let half := (2 : Int) ^ (exponent - 1)
  have value := dyadicPhase_half_turns half exponent nonzero
  change dyadicPhase half exponent =
    (if (half / half) % 2 != 0 then -1 else 1) * dyadicPhase (half % half) exponent at value
  have nonzeroHalf : half ≠ 0 := pow_ne_zero _ (by decide)
  change dyadicPhase half exponent = -1
  simpa [Int.ediv_self nonzeroHalf, dyadicPhase] using value

private theorem dyadicPhase_sub_full_turns (numerator : Int) (exponent : Nat) (fits : exponent ≤ 128) :
    dyadicPhase (numerator - (2 : Int) ^ 128) exponent = dyadicPhase numerator exponent := by
  let turns : Int := (2 : Int) ^ (128 - exponent)
  have scaled : (2 : Int) ^ 128 = (2 : Int) ^ exponent * turns := by
    simp only [turns, ← pow_add, Nat.add_sub_of_le fits]
  have quotient : (((2 : Int) ^ 128 : Int) : ℂ) / (2 : ℂ) ^ exponent = (turns : ℂ) := by
    apply (div_eq_iff (two_pow_ne_zero _)).2
    rw [scaled]
    push_cast
    ring
  have period : dyadicPhase (-((2 : Int) ^ 128)) exponent = 1 := by
    unfold dyadicPhase
    rw [Int.cast_neg, neg_div, quotient, ← Int.cast_neg, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I (-turns)
  rw [sub_eq_add_neg, dyadicPhase_add, period, mul_one]

private theorem phaseProduct_evaluation (left right phase : Phase) (negative : Bool)
    (computed : phaseProductReference left right = .ok (phase, negative)) :
    phaseEvaluation (asPhase left) * phaseEvaluation (asPhase right) =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  unfold phaseProductReference at computed
  split at computed
  · rename_i zero
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj computed)
    simp [phaseEvaluation, asPhase, zero]
  · split at computed
    · rename_i zero
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj computed)
      simp [phaseEvaluation, asPhase, zero]
    · dsimp only at computed
      split at computed
      · contradiction
      · let exponent := max left.exponent right.exponent
        let numerator := (left.numerator <<< (exponent - left.exponent)) +
          (right.numerator <<< (exponent - right.exponent))
        have combined : dyadicPhase (Int.ofNat numerator) exponent =
            phaseEvaluation (asPhase left) * phaseEvaluation (asPhase right) := by
          rw [phaseEvaluation_aligned left exponent (le_max_left _ _),
            phaseEvaluation_aligned right exponent (le_max_right _ _), ← dyadicPhase_add]
          rfl
        change (if numerator < 2 ^ 127 then phaseReductionReference (Int.ofNat numerator) exponent
          else if exponent ≤ 128 then phaseReductionReference (Int.ofNat numerator - (2 : Int) ^ 128) exponent
          else .error .capacity) = .ok (phase, negative) at computed
        rw [← combined]
        split at computed
        · exact phaseReduction_evaluation _ _ phase negative computed
        · split at computed
          · rename_i fits
            rw [← dyadicPhase_sub_full_turns _ _ fits]
            exact phaseReduction_evaluation _ _ phase negative computed
          · contradiction

private theorem normalizedCoefficient_evaluation (numerator : Int) (exponent : Nat)
    (result : Option Coefficient) (computed : normalizedCoefficientReference numerator exponent = .ok result) :
    result.elim 0 coefficientEvaluation = (numerator : ℂ) / (2 : ℂ) ^ exponent := by
  have value := normalizedCoefficientReference_value numerator exponent result computed
  cases result with
  | none =>
    change numerator = 0 at value
    simp [value]
  | some coefficient =>
    obtain ⟨shift, hexponent, recovered⟩ := value
    have fits : coefficient.exponent ≤ exponent := by omega
    have offset : exponent - coefficient.exponent = shift := by omega
    have cast : (coefficient.numerator : ℂ) * (2 : ℂ) ^ shift = (numerator : ℂ) := by
      exact_mod_cast recovered
    change coefficientEvaluation coefficient = _
    rw [coefficientEvaluation_aligned coefficient exponent fits, offset, cast]

private theorem termFromProductCoefficient_evaluation (phase : Phase) (coefficient : Option Coefficient)
    (result : Option Term) (stored : termFromProductCoefficient phase coefficient = .ok result) :
    evaluateTerms result.toList = coefficient.elim 0 coefficientEvaluation * phaseEvaluation (asPhase phase) := by
  cases coefficient with
  | none =>
    have empty : none = result := Except.ok.inj stored
    simp [← empty, evaluateTerms]
  | some value =>
    simp only [termFromProductCoefficient] at stored
    split at stored
    · contradiction
    · have same := Except.ok.inj stored
      subst result
      simp [evaluateTerms, termEvaluation]

/-- A phase product with exact denotation yields the exact term product after coefficient narrowing. -/
theorem termProductCoefficient_evaluation (left right : Term) (result : Option Term)
    (phase : Phase) (negative : Bool)
    (phaseValue : phaseEvaluation (asPhase left.phase) * phaseEvaluation (asPhase right.phase) =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase))
    (computed : (normalizedCoefficientReference
      (if negative then -(left.coefficient.numerator * right.coefficient.numerator)
        else left.coefficient.numerator * right.coefficient.numerator)
      (left.coefficient.exponent + right.coefficient.exponent)).bind
        (termFromProductCoefficient phase) = .ok result) :
    evaluateTerms result.toList = termEvaluation left * termEvaluation right := by
  let exponent := left.coefficient.exponent + right.coefficient.exponent
  let product := left.coefficient.numerator * right.coefficient.numerator
  let numerator := if negative then -product else product
  change (normalizedCoefficientReference numerator exponent).bind
    (termFromProductCoefficient phase) = .ok result at computed
  cases normalized : normalizedCoefficientReference numerator exponent with
  | error error => simp [normalized, Except.bind] at computed
  | ok coefficient =>
    simp only [normalized, Except.bind] at computed
    have coefficientValue := normalizedCoefficient_evaluation numerator exponent coefficient normalized
    have productValue : (numerator : ℂ) / (2 : ℂ) ^ exponent =
        (if negative then -1 else 1) *
          (coefficientEvaluation left.coefficient * coefficientEvaluation right.coefficient) := by
      cases negative <;>
        simp [numerator, product, exponent, coefficientEvaluation_eq, pow_add, div_mul_div_comm, neg_div]
    rw [termFromProductCoefficient_evaluation _ _ _ computed, coefficientValue, productValue]
    rw [mul_comm (if negative then (-1 : ℂ) else 1), mul_assoc, ← phaseValue]
    unfold termEvaluation
    ring

private theorem termProduct_evaluation (left right : Term) (result : Option Term)
    (computed : termProductReference left right = .ok result) :
    evaluateTerms result.toList = termEvaluation left * termEvaluation right := by
  unfold termProductReference at computed
  cases phases : phaseProductReference left.phase right.phase with
  | error error => simp [phases, bind, Except.bind] at computed
  | ok answer =>
    obtain ⟨phase, negative⟩ := answer
    simp only [phases, bind, Except.bind] at computed
    exact termProductCoefficient_evaluation left right result phase negative
      (phaseProduct_evaluation _ _ _ _ phases) computed

private theorem evaluateTerms_insertIdx (terms : List Term) (term : Term) (index : Nat)
    (within : index ≤ terms.length) :
    evaluateTerms (terms.insertIdx index term) = evaluateTerms terms + termEvaluation term := by
  induction terms generalizing index with
  | nil =>
    have atStart : index = 0 := by simpa using within
    subst index
    simp [List.insertIdx_zero, evaluateTerms]
  | cons first rest ih =>
    cases index with
    | zero => simp [List.insertIdx_zero, evaluateTerms_cons, add_comm]
    | succ index =>
      have inRest : index ≤ rest.length := by simpa using within
      rw [List.insertIdx_succ_cons, evaluateTerms_cons, ih index inRest, evaluateTerms_cons, add_assoc]

private theorem evaluateTerms_at (terms : List Term) (index : Nat) (present : index < terms.length) :
    evaluateTerms terms = evaluateTerms (terms.take index) +
      (termEvaluation terms[index] + evaluateTerms (terms.drop (index + 1))) := by
  have parts : terms.take index ++ terms[index] :: terms.drop (index + 1) = terms := by
    rw [← List.drop_eq_getElem_cons present, List.take_append_drop]
  calc
    evaluateTerms terms = evaluateTerms (terms.take index ++ terms[index] :: terms.drop (index + 1)) :=
      congrArg evaluateTerms parts.symm
    _ = _ := by rw [evaluateTerms_append, evaluateTerms_cons]

private theorem accumulateProductAt_evaluation (terms result : Array Term) (term : Term) (position : Nat)
    (within : position ≤ terms.size) (accumulated : accumulateProductAt terms term position within = .ok result) :
    evaluateTerms result.toList = evaluateTerms terms.toList + termEvaluation term := by
  have inserted (success : ((if terms.size = maxTerms then .error .capacity
      else .ok (terms.insertIdx position term within)) : Except Error (Array Term)) = .ok result) :
      evaluateTerms result.toList = evaluateTerms terms.toList + termEvaluation term := by
    split at success
    · contradiction
    · have same := Except.ok.inj success
      subst result
      rw [Array.toList_insertIdx]
      exact evaluateTerms_insertIdx terms.toList term position (by simpa using within)
  unfold accumulateProductAt at accumulated
  dsimp only at accumulated
  split at accumulated
  · rename_i present
    split at accumulated
    · rename_i samePhase
      let existing := terms[position]
      have phaseValue : phaseEvaluation (asPhase existing.phase) = phaseEvaluation (asPhase term.phase) := by
        apply phaseEvaluation_eq_of_compare_eq
        rw [← phase_order_exact]
        exact samePhase
      change (coefficientAddReference existing.coefficient term.coefficient).map _ = .ok result at accumulated
      cases addition : coefficientAddReference existing.coefficient term.coefficient with
      | error error => simp [addition, Except.map] at accumulated
      | ok coefficient =>
        have combined : coefficient.elim 0 coefficientEvaluation * phaseEvaluation (asPhase existing.phase) =
            termEvaluation existing + termEvaluation term := by
          rw [addedCoefficient_evaluation _ _ _ addition]
          simp only [termEvaluation, ← phaseValue, add_mul]
        have presentInList : position < terms.toList.length := by simpa using present
        have before := evaluateTerms_at terms.toList position presentInList
        rw [Array.getElem_toList] at before
        cases coefficient with
        | none =>
          simp only [addition, Except.map] at accumulated
          have same := Except.ok.inj accumulated
          subst result
          have canceled : termEvaluation existing + termEvaluation term = 0 := by simpa using combined.symm
          rw [Array.toList_eraseIdx, List.eraseIdx_eq_take_drop_succ, before, evaluateTerms_append]
          change _ = evaluateTerms (terms.toList.take position) +
            (termEvaluation existing + evaluateTerms (terms.toList.drop (position + 1))) + termEvaluation term
          linear_combination -canceled
        | some coefficient =>
          simp only [addition, Except.map] at accumulated
          have same := Except.ok.inj accumulated
          subst result
          have replaced : termEvaluation { existing with coefficient } =
              termEvaluation existing + termEvaluation term := combined
          rw [Array.toList_set, List.set_eq_take_append_cons_drop, ite_eq_left presentInList,
            evaluateTerms_append, evaluateTerms_cons, replaced, before]
          ring
    · exact inserted accumulated
  · exact inserted accumulated

theorem accumulateProduct_evaluation (terms result : Array Term) (term : Term)
    (accumulated : accumulateProduct terms term = .ok result) :
    evaluateTerms result.toList = evaluateTerms terms.toList + termEvaluation term :=
  accumulateProductAt_evaluation terms result term _ _ accumulated

private theorem multiplyRow_evaluation (left : Term) (right : List Term) (terms result : Array Term)
    (computed : multiplyRowReference terms left right = .ok result) :
    evaluateTerms result.toList = evaluateTerms terms.toList + termEvaluation left * evaluateTerms right := by
  induction right generalizing terms result with
  | nil =>
    have same : terms = result := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases product : termProductReference left first with
    | error error => simp [multiplyRowReference_cons, product] at computed
    | ok productTerm =>
      have evaluated := termProduct_evaluation left first productTerm product
      cases productTerm with
      | none =>
        have canceled : termEvaluation left * termEvaluation first = 0 := by
          simpa [evaluateTerms] using evaluated.symm
        simp only [multiplyRowReference_cons, product] at computed
        rw [ih _ _ computed, evaluateTerms_cons, mul_add, canceled, zero_add]
      | some term =>
        cases next : accumulateProduct terms term with
        | error error => simp [multiplyRowReference_cons, product, next] at computed
        | ok updated =>
          simp only [multiplyRowReference_cons, product, next] at computed
          have meaning : termEvaluation term = termEvaluation left * termEvaluation first := by
            simpa [evaluateTerms] using evaluated
          rw [ih _ _ computed, accumulateProduct_evaluation _ _ _ next, meaning, evaluateTerms_cons]
          ring

private theorem multiplySupports_evaluation (left right : List Term) (terms result : Array Term)
    (computed : multiplySupportsReference terms right left = .ok result) :
    evaluateTerms result.toList = evaluateTerms terms.toList + evaluateTerms left * evaluateTerms right := by
  induction left generalizing terms result with
  | nil =>
    have same : terms = result := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases row : multiplyRowReference terms first right with
    | error error => simp [multiplySupportsReference_cons, row] at computed
    | ok updated =>
      simp only [multiplySupportsReference_cons, row] at computed
      rw [ih _ _ computed, multiplyRow_evaluation _ _ _ _ row, evaluateTerms_cons]
      ring

/-- Successful production sparse multiplication denotes the complex product. -/
theorem checkedMul_evaluation (left right result : Scalar) (multiplied : checkedMul left right = .ok result) :
    evaluation result = evaluation left * evaluation right := by
  have terms := checkedMul_terms left right
  rw [multiplied] at terms
  unfold evaluation
  by_cases empty : (left.terms.isEmpty || right.terms.isEmpty) = true
  · simp only [empty, ite_true, Except.map, Except.ok.injEq] at terms
    have either : left.terms.isEmpty = true ∨ right.terms.isEmpty = true := by
      simpa only [Bool.or_eq_true] using empty
    rcases either with emptyLeft | emptyRight
    · have zero : left.terms = [] := List.isEmpty_iff.mp emptyLeft
      simp [terms, zero, evaluateTerms]
    · have zero : right.terms = [] := List.isEmpty_iff.mp emptyRight
      simp [terms, zero, evaluateTerms]
  · by_cases limit : left.terms.length * right.terms.length > maxProductPairs
    · simp [empty, limit, Except.map] at terms
    · cases support : multiplySupportsReference #[] right.terms left.terms with
      | error error => simp [empty, limit, support, Except.map] at terms
      | ok product =>
        simp [empty, limit, support, Except.map] at terms
        rw [terms, multiplySupports_evaluation _ _ _ _ support]
        simp [evaluateTerms]

private theorem normalizeBasis_evaluation (raw phase : Phase)
    (computed : normalizeBasisReference raw = .ok (some phase)) :
    phaseEvaluation (asPhase phase) = phaseEvaluation (asPhase raw) := by
  obtain ⟨shift, exponent, numerator⟩ := normalizeBasisReference_value raw phase computed
  apply phaseEvaluation_eq_of_compare_eq
  apply Nat.compare_eq_eq.mpr
  rw [← exponent, Nat.add_comm phase.exponent shift, Nat.pow_add, ← Nat.mul_assoc, numerator]

private theorem normalizeSupportStep_evaluation (stored result : Array Term) (raw : Term)
    (computed : normalizeSupportStep stored raw = .ok (some result)) :
    evaluateTerms result.toList = evaluateTerms stored.toList + termEvaluation raw := by
  cases key : normalizeBasisReference raw.phase with
  | error error => simp [normalizeSupportStep, key] at computed
  | ok optional =>
    cases optional with
    | none => simp [normalizeSupportStep, key] at computed
    | some phase =>
      simp only [normalizeSupportStep, key] at computed
      by_cases narrow : raw.coefficient.numerator < -((2 : Int) ^ 127) ∨
          (2 : Int) ^ 127 ≤ raw.coefficient.numerator
      · simp only [narrow, ite_true] at computed
        cases computed
      · simp only [narrow, ite_false] at computed
        cases reduced : normalizedCoefficientReference raw.coefficient.numerator
            raw.coefficient.exponent with
        | error error => simp only [reduced] at computed; cases computed
        | ok optional =>
          cases optional with
          | none =>
            have same : stored = result := by
              simpa only [reduced, Except.ok.injEq, Option.some.injEq] using computed
            have value : coefficientEvaluation raw.coefficient = 0 := by
              rw [coefficientEvaluation_eq]
              exact (normalizedCoefficient_evaluation _ _ _ reduced).symm
            simp [← same, termEvaluation, value]
          | some coefficient =>
            simp only [reduced] at computed
            split at computed
            · cases computed
            · cases inserted : accumulateProduct stored ⟨phase, coefficient⟩ with
              | error error => simp [inserted, Except.map] at computed
              | ok next =>
                have same : next = result := by simpa [inserted, Except.map] using computed
                subst result
                have value : coefficientEvaluation coefficient = coefficientEvaluation raw.coefficient := by
                  rw [coefficientEvaluation_eq raw.coefficient]
                  exact normalizedCoefficient_evaluation _ _ _ reduced
                rw [accumulateProduct_evaluation _ _ _ inserted]
                simp [termEvaluation, value, normalizeBasis_evaluation _ _ key]

private theorem normalizeSupportFrom_evaluation (stored result : Array Term) (raw : List Term)
    (computed : normalizeSupportFrom stored raw = .ok (some result)) :
    evaluateTerms result.toList = evaluateTerms stored.toList + evaluateTerms raw := by
  induction raw generalizing stored with
  | nil =>
    have same : stored = result := by simpa only [normalizeSupportFrom_nil, Except.ok.injEq, Option.some.injEq] using computed
    simp [← same, evaluateTerms]
  | cons term rest ih =>
    cases step : normalizeSupportStep stored term with
    | error error => simp [normalizeSupportFrom_cons, step] at computed
    | ok optional =>
      cases optional with
      | none => simp [normalizeSupportFrom_cons, step] at computed
      | some next =>
        simp only [normalizeSupportFrom_cons, step] at computed
        rw [ih next computed, normalizeSupportStep_evaluation _ _ _ step, evaluateTerms_cons, add_assoc]

/-- The production raw support normalizer preserves exact complex evaluation. -/
theorem checkedNormalize_evaluation (raw : List Term) (result : Scalar)
    (computed : checkedNormalize raw = .ok (some result)) :
    evaluation result = evaluateTerms raw := by
  unfold checkedNormalize at computed
  split at computed
  · cases computed
  · cases gathered : normalizeSupportFrom #[] raw with
    | error error => simp [gathered, Except.map] at computed
    | ok optional =>
      cases optional with
      | none => simp [gathered, Except.map] at computed
      | some terms =>
        have mapped := congrArg (Except.map (Option.map Scalar.terms)) computed
        have same : terms.toList = result.terms := by simpa [gathered, Except.map] using mapped
        unfold evaluation
        rw [← same, normalizeSupportFrom_evaluation #[] terms raw gathered]
        simp [evaluateTerms]

private theorem normalizedTerms_evaluation (terms : List Term) (narrowed : List (Option Term))
    (computed : terms.mapM (fun term =>
      (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
        (Option.map (Term.mk term.phase))) = .ok narrowed) :
    evaluateTerms (narrowed.filterMap id) = evaluateTerms terms := by
  let narrow (term : Term) :=
    (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
      (Option.map (Term.mk term.phase))
  change terms.mapM narrow = .ok narrowed at computed
  induction terms generalizing narrowed with
  | nil =>
    have empty : [] = narrowed := Except.ok.inj computed
    subst narrowed
    rfl
  | cons term terms ih =>
    rw [List.mapM_cons] at computed
    cases coefficient : normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent with
    | error error =>
      have first : narrow term = .error error := by simp [narrow, coefficient, Except.map]
      simp [first, bind, Except.bind] at computed
    | ok value =>
      have first : narrow term = .ok (value.map (Term.mk term.phase)) := by
        simp [narrow, coefficient, Except.map]
      simp only [first, bind, Except.bind] at computed
      cases tail : terms.mapM narrow with
      | error error => rw [tail] at computed; contradiction
      | ok output =>
        have head : evaluateTerms (value.toList.map (Term.mk term.phase)) = termEvaluation term := by
          rw [evaluateTerms_coefficient, normalizedCoefficient_evaluation _ _ _ coefficient,
            termEvaluation, coefficientEvaluation_eq]
        have filtered : ((value.map (Term.mk term.phase)) :: output).filterMap id =
            value.toList.map (Term.mk term.phase) ++ output.filterMap id := by
          cases value <;> rfl
        rw [tail] at computed
        have combined : (value.map (Term.mk term.phase)) :: output = narrowed := Except.ok.inj computed
        subst narrowed
        rw [filtered, evaluateTerms_append, head, ih _ tail, evaluateTerms_cons]

private theorem coefficientEvaluation_sameValue (left right : Coefficient) (same : left.SameValue right) :
    coefficientEvaluation left = coefficientEvaluation right := by
  rw [coefficientEvaluation_eq, coefficientEvaluation_eq]
  apply (div_eq_div_iff (two_pow_ne_zero _) (two_pow_ne_zero _)).2
  exact_mod_cast same

/-- Evaluate legacy dyadics after their exact change of basis. -/
noncomputable def legacyBasisEvaluation (legacy : LegacyCoordinates) : ℂ :=
  coefficientEvaluation legacy.a +
    (coefficientEvaluation legacy.b + coefficientEvaluation legacy.d) * complexRoot 2 +
    coefficientEvaluation legacy.c * complexRoot 2 ^ 2 +
    (coefficientEvaluation legacy.d - coefficientEvaluation legacy.b) * complexRoot 2 ^ 3

private theorem legacyBasisEvaluation_sameValue (left right : LegacyCoordinates)
    (same : left.SameValue right) : legacyBasisEvaluation left = legacyBasisEvaluation right := by
  unfold legacyBasisEvaluation
  rw [coefficientEvaluation_sameValue _ _ same.a, coefficientEvaluation_sameValue _ _ same.b,
    coefficientEvaluation_sameValue _ _ same.c, coefficientEvaluation_sameValue _ _ same.d]

private theorem legacyPhase_evaluation (index : Fin 4) :
    phaseEvaluation (asPhase legacyPhases[index]) = complexRoot 2 ^ index.val := by
  have within : (asPhase legacyPhases[index]).exponent ≤ 2 + 1 := by
    fin_cases index <;> decide
  have power : (asPhase legacyPhases[index]).numeratorAtLevel 2 = index.val := by
    fin_cases index <;> decide
  rw [phaseEvaluation_atLevel _ _ within, power]

private theorem legacyBasisTerms_evaluation (legacy : LegacyCoordinates) :
    evaluateTerms (legacyBasisTerms legacy) = legacyBasisEvaluation legacy := by
  unfold legacyBasisEvaluation
  let exponent := max legacy.b.exponent legacy.d.exponent
  let b := legacy.b.numerator * (2 : Int) ^ (exponent - legacy.b.exponent)
  let d := legacy.d.numerator * (2 : Int) ^ (exponent - legacy.d.exponent)
  have bValue : (b : ℂ) / (2 : ℂ) ^ exponent = coefficientEvaluation legacy.b := by
    simpa only [b, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      (coefficientEvaluation_aligned legacy.b exponent (le_max_left _ _)).symm
  have dValue : (d : ℂ) / (2 : ℂ) ^ exponent = coefficientEvaluation legacy.d := by
    simpa only [d, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      (coefficientEvaluation_aligned legacy.d exponent (le_max_right _ _)).symm
  have sumValue : coefficientEvaluation ⟨b + d, exponent⟩ =
      coefficientEvaluation legacy.b + coefficientEvaluation legacy.d := by
    rw [coefficientEvaluation_eq]
    change ((b + d : Int) : ℂ) / (2 : ℂ) ^ exponent = _
    rw [Int.cast_add, add_div, bValue, dValue]
  have differenceValue : coefficientEvaluation ⟨d - b, exponent⟩ =
      coefficientEvaluation legacy.d - coefficientEvaluation legacy.b := by
    rw [coefficientEvaluation_eq]
    change ((d - b : Int) : ℂ) / (2 : ℂ) ^ exponent = _
    rw [Int.cast_sub, sub_div, dValue, bValue]
  change evaluateTerms [⟨legacyPhases[(0 : Fin 4)], legacy.a⟩,
    ⟨legacyPhases[(1 : Fin 4)], ⟨b + d, exponent⟩⟩, ⟨legacyPhases[(2 : Fin 4)], legacy.c⟩,
    ⟨legacyPhases[(3 : Fin 4)], ⟨d - b, exponent⟩⟩] = _
  have two : (2 : Fin 4).val = 2 := rfl
  have three : (3 : Fin 4).val = 3 := rfl
  simp only [evaluateTerms_cons, termEvaluation, legacyPhase_evaluation, sumValue, differenceValue,
    Fin.val_zero, Fin.val_one, two, three, pow_zero, pow_one, mul_one]
  have empty : evaluateTerms [] = 0 := rfl
  rw [empty]
  ring

/-- Successful production conversion evaluates at the four exact legacy basis coordinates. -/
theorem checkedFromLegacy_basis_evaluation (legacy : LegacyCoordinates) (result : Scalar)
    (computed : checkedFromLegacy legacy = .ok result) :
    evaluation result = legacyBasisEvaluation legacy := by
  obtain ⟨normalized, same, narrowed, converted, terms⟩ := checkedFromLegacy_terms legacy result computed
  rw [evaluation, terms, normalizedTerms_evaluation _ _ converted, legacyBasisTerms_evaluation,
    legacyBasisEvaluation_sameValue _ _ same]

private theorem legacyPhase_injective : Function.Injective (fun index : Fin 4 => legacyPhases[index]) := by
  intro left right equal
  fin_cases left <;> fin_cases right <;> (first | rfl | cases equal)

private theorem legacyBasisCoefficient_absent (terms : List Term) (index : Fin 4)
    (absent : ∀ term ∈ terms, term.phase ≠ legacyPhases[index]) :
    legacyBasisCoefficient terms index = ⟨0, 0⟩ := by
  have none : terms.find? (fun term => term.phase == legacyPhases[index]) = none :=
    List.find?_eq_none.mpr (fun term member same => absent term member (beq_iff_eq.mp same))
  unfold legacyBasisCoefficient
  rw [none]
  rfl

private theorem terms_evaluation_at_legacy_basis (terms : List Term)
    (supported : ∀ term ∈ terms, ∃ index : Fin 4, legacyPhases[index] = term.phase)
    (ordered : terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt)) :
    evaluateTerms terms =
      ∑ index : Fin 4, coefficientEvaluation (legacyBasisCoefficient terms index) * complexRoot 2 ^ index.val := by
  classical
  induction terms with
  | nil => simp [evaluateTerms, legacyBasisCoefficient, coefficientEvaluation_eq]
  | cons term rest ih =>
    obtain ⟨index, key⟩ := supported term List.mem_cons_self
    obtain ⟨before, restOrdered⟩ := List.pairwise_cons.mp ordered
    have restSupported : ∀ other ∈ rest, ∃ atIndex : Fin 4, legacyPhases[atIndex] = other.phase :=
      fun other found => supported other (List.mem_cons_of_mem _ found)
    have missing : legacyBasisCoefficient rest index = ⟨0, 0⟩ := by
      apply legacyBasisCoefficient_absent
      intro other found duplicate
      have impossible := before other found
      rw [phase_order_exact, duplicate, key] at impossible
      simp at impossible
    have lookup (atIndex : Fin 4) :
        coefficientEvaluation (legacyBasisCoefficient (term :: rest) atIndex) * complexRoot 2 ^ atIndex.val =
          (if atIndex = index then termEvaluation term else 0) +
            coefficientEvaluation (legacyBasisCoefficient rest atIndex) * complexRoot 2 ^ atIndex.val := by
      by_cases equal : atIndex = index
      · subst atIndex
        have first : legacyBasisCoefficient (term :: rest) index = term.coefficient := by
          unfold legacyBasisCoefficient
          rw [List.find?_cons_of_pos (p := fun candidate : Term => candidate.phase == legacyPhases[index])
            (a := term) (beq_iff_eq.mpr key.symm)]
          rfl
        have termValue : termEvaluation term =
            coefficientEvaluation term.coefficient * complexRoot 2 ^ index.val := by
          unfold termEvaluation
          rw [← key, legacyPhase_evaluation index]
        have zeroValue : coefficientEvaluation ⟨0, 0⟩ = 0 := by simp [coefficientEvaluation_eq]
        rw [first, missing, ite_eq_left rfl, termValue, zeroValue, zero_mul, add_zero]
      · have different : ¬(term.phase == legacyPhases[atIndex]) := by
          intro same
          apply equal
          apply legacyPhase_injective
          exact (beq_iff_eq.mp same).symm.trans key.symm
        have retained : legacyBasisCoefficient (term :: rest) atIndex = legacyBasisCoefficient rest atIndex := by
          unfold legacyBasisCoefficient
          rw [List.find?_cons_of_neg (p := fun candidate : Term => candidate.phase == legacyPhases[atIndex])
            (a := term) different]
        rw [retained, ite_eq_right equal, zero_add]
    rw [evaluateTerms_cons, ih restSupported restOrdered]
    simp [lookup, Finset.sum_add_distrib]

private theorem legacyBasisEvaluation_inverse (a u c v : Coefficient) :
    legacyBasisEvaluation (legacyInverseCoordinates a u c v) =
      coefficientEvaluation a + coefficientEvaluation u * complexRoot 2 +
      coefficientEvaluation c * complexRoot 2 ^ 2 + coefficientEvaluation v * complexRoot 2 ^ 3 := by
  let exponent := max u.exponent v.exponent
  let first := u.numerator * (2 : Int) ^ (exponent - u.exponent)
  let third := v.numerator * (2 : Int) ^ (exponent - v.exponent)
  have uValue : (first : ℂ) / (2 : ℂ) ^ exponent = coefficientEvaluation u := by
    simpa only [first, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      (coefficientEvaluation_aligned u exponent (le_max_left _ _)).symm
  have vValue : (third : ℂ) / (2 : ℂ) ^ exponent = coefficientEvaluation v := by
    simpa only [third, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      (coefficientEvaluation_aligned v exponent (le_max_right _ _)).symm
  have difference : coefficientEvaluation ⟨first - third, exponent + 1⟩ =
      (coefficientEvaluation u - coefficientEvaluation v) / 2 := by
    rw [coefficientEvaluation_eq]
    change ((first - third : Int) : ℂ) / (2 : ℂ) ^ (exponent + 1) = _
    rw [Int.cast_sub, pow_succ, ← div_div, sub_div, uValue, vValue]
  have sum : coefficientEvaluation ⟨first + third, exponent + 1⟩ =
      (coefficientEvaluation u + coefficientEvaluation v) / 2 := by
    rw [coefficientEvaluation_eq]
    change ((first + third : Int) : ℂ) / (2 : ℂ) ^ (exponent + 1) = _
    rw [Int.cast_add, pow_succ, ← div_div, add_div, uValue, vValue]
  change coefficientEvaluation a + (coefficientEvaluation ⟨first - third, exponent + 1⟩ +
    coefficientEvaluation ⟨first + third, exponent + 1⟩) * complexRoot 2 +
    coefficientEvaluation c * complexRoot 2 ^ 2 + (coefficientEvaluation ⟨first + third, exponent + 1⟩ -
    coefficientEvaluation ⟨first - third, exponent + 1⟩) * complexRoot 2 ^ 3 = _
  rw [difference, sum]
  ring

/-- Successful production inverse conversion retains the complex value of the canonical sparse list. -/
theorem checkedToLegacy_basis_evaluation (scalar : Scalar) (result : LegacyCoordinates)
    (canonical : scalar.Canonical) (computed : checkedToLegacy scalar = .ok (some result)) :
    evaluation scalar = legacyBasisEvaluation result := by
  obtain ⟨supported, same⟩ := checkedToLegacy_values scalar result computed
  have inBasis : ∀ term ∈ scalar.terms, ∃ index : Fin 4, legacyPhases[index] = term.phase := by
    intro term member
    have listed : term.phase ∈ legacyPhases.toList :=
      List.contains_iff_mem.mp (List.all_eq_true.mp supported term member)
    obtain ⟨index, within, equal⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp listed)
    exact ⟨⟨index, within⟩, equal⟩
  dsimp only at same
  rw [evaluation, terms_evaluation_at_legacy_basis _ inBasis canonical.increasing,
    legacyBasisEvaluation_sameValue _ _ same, legacyBasisEvaluation_inverse]
  simp [Fin.sum_univ_four]

private theorem evaluation_asTerms (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true)
    (ordered : terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    scalarEvaluation (asTerms terms valid ordered) = evaluateTerms terms := by
  change _ = (terms.map termEvaluation).sum
  unfold scalarEvaluation
  change ((terms.map asTerm).map _).sum = _
  rw [List.map_map]
  rfl

private theorem evaluation_asScalar (scalar : Scalar) (canonical : scalar.Canonical) :
    scalarEvaluation (asScalar scalar canonical) = evaluation scalar :=
  evaluation_asTerms scalar.terms canonical.validTerms canonical.increasing

/-- Read the production terms in a shared finite-level quotient. -/
noncomputable def atLevel (scalar : Scalar) (level : Nat) (canonical : scalar.Canonical)
    (within : ∀ term ∈ scalar.terms, term.phase.exponent ≤ level + 1) : Level level :=
  scalarAtLevel (asScalar scalar canonical) level (by
    intro term member
    rw [asScalar_terms] at member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    exact ⟨(canonical.validTerms original found).1, within original found⟩)

/-- Finite-level interpretation preserves the actual production complex evaluation. -/
theorem atLevel_evaluation (scalar : Scalar) (level : Nat) (canonical : scalar.Canonical)
    (within : ∀ term ∈ scalar.terms, term.phase.exponent ≤ level + 1) :
    complexEvaluation level (atLevel scalar level canonical within) = evaluation scalar := by
  unfold atLevel
  rw [scalarEvaluation_atLevel, evaluation_asScalar]

/-- The exact complex value determines any canonical term list, including wide phase keys. -/
theorem evaluateTerms_eq_iff (left right : List Term)
    (leftValid : ∀ term ∈ left, term.phase.valid = true ∧ term.coefficient.valid = true)
    (rightValid : ∀ term ∈ right, term.phase.valid = true ∧ term.coefficient.valid = true)
    (leftOrdered : left.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt))
    (rightOrdered : right.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    evaluateTerms left = evaluateTerms right ↔ left = right := by
  have leftCanonical : (asTerms left leftValid leftOrdered).Canonical := QPTL.RInfScalar.ofTerms_canonical _ _ _
  have rightCanonical : (asTerms right rightValid rightOrdered).Canonical := QPTL.RInfScalar.ofTerms_canonical _ _ _
  rw [← evaluation_asTerms left leftValid leftOrdered, ← evaluation_asTerms right rightValid rightOrdered,
    scalarEvaluation_eq_iff_terms _ _ leftCanonical rightCanonical]
  exact (List.map_injective_iff.mpr asTerm_injective).eq_iff

/-- On canonical inputs, complex evaluation reflects the actual production term list. -/
theorem evaluation_eq_iff_terms (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    evaluation left = evaluation right ↔ left.terms = right.terms :=
  evaluateTerms_eq_iff left.terms right.terms leftCanonical.validTerms rightCanonical.validTerms
    leftCanonical.increasing rightCanonical.increasing

/-- The production Boolean comparison decides exact complex equality on canonical scalars. -/
theorem beq_iff_evaluation_eq (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    (left == right) = true ↔ evaluation left = evaluation right := by
  rw [beq_iff_eq, evaluation_eq_iff_terms left right leftCanonical rightCanonical]
  exact ⟨congrArg Scalar.terms, by cases left; cases right; simp⟩

/-- Successful wire reads inherit exact complex equality of their stored terms. -/
theorem decoded_evaluation_eq_iff_terms (leftWire rightWire : String) (left right : Scalar)
    (leftDecoded : decode leftWire = .ok left) (rightDecoded : decode rightWire = .ok right) :
    evaluation left = evaluation right ↔ left.terms = right.terms :=
  evaluation_eq_iff_terms left right
    (decode_canonical leftWire left leftDecoded) (decode_canonical rightWire right rightDecoded)

/-- The unbounded canonical Rust model and production Lean scalar are equivalent types. -/
noncomputable def rustLeanEquiv : RInfScalarModel.CanonicalRust ≃ RInfScalarModel.CanonicalLean where
  toFun := RInfScalarModel.toKernel
  invFun := RInfScalarModel.fromKernel
  left_inv := RInfScalarModel.fromKernel_toKernel
  right_inv := RInfScalarModel.toKernel_fromKernel

/-- Evaluate the model by its exact dyadic coefficients and fixed complex phase embeddings. -/
noncomputable def rustModelEvaluation (model : RInfScalarModel.CanonicalRust) : ℂ :=
  (model.val.map fun term =>
    coefficientToComplex (coefficient term.coefficient.numerator term.coefficient.exponent) *
      phaseEvaluation ⟨term.phase.numerator, term.phase.exponent⟩).sum

/-- Both representations give the same exact complex number. -/
theorem rustLeanEquiv_evaluation (model : RInfScalarModel.CanonicalRust) :
    evaluation (rustLeanEquiv model).val = rustModelEvaluation model := by
  change evaluation (RInfScalarModel.toKernel model).val = rustModelEvaluation model
  unfold evaluation rustModelEvaluation evaluateTerms
  rw [RInfScalarModel.toKernel_terms, List.map_map]
  rfl

/-- The fixed complex embedding also reflects equality of the unbounded Rust model. -/
theorem rustModelEvaluation_eq_iff (left right : RInfScalarModel.CanonicalRust) :
    rustModelEvaluation left = rustModelEvaluation right ↔ left = right := by
  rw [← rustLeanEquiv_evaluation left, ← rustLeanEquiv_evaluation right, evaluation_eq_iff_terms
    (rustLeanEquiv left).val (rustLeanEquiv right).val (rustLeanEquiv left).property (rustLeanEquiv right).property]
  constructor
  · intro same
    exact rustLeanEquiv.injective (Subtype.ext (Scalar.eq_of_terms_eq same))
  · intro same
    exact congrArg (fun model => (rustLeanEquiv model).val.terms) same

#print axioms rustLeanEquiv
#print axioms rustLeanEquiv_evaluation
#print axioms rustModelEvaluation_eq_iff
#print axioms evaluation_eq_iff_terms
#print axioms beq_iff_evaluation_eq
#print axioms decoded_evaluation_eq_iff_terms
#print axioms evaluation_one
#print axioms atLevel_evaluation
#print axioms checkedNeg_evaluation
#print axioms checkedAdd_evaluation
#print axioms checkedSub_evaluation
#print axioms checkedPhase_evaluation
#print axioms checkedConj_evaluation
#print axioms checkedMul_evaluation
#print axioms checkedNormalize_evaluation
#print axioms checkedFromLegacy_basis_evaluation
#print axioms checkedToLegacy_basis_evaluation

end RInfScalarDenotation
