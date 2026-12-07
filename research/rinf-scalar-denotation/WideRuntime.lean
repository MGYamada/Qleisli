/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import CanonicalRuntime
import WideMerge
import WideResult
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Complex evaluation of the executable wide scalar candidate. -/
namespace RInfScalarWideDenotation

set_option autoImplicit false

open QleisliKernel.RInfScalar QPTL.DyadicCyclotomic RInfScalarDenotation

private def alignedNumerator (phase : Phase) (exponent : Nat) : Int :=
  (phase.numerator : Int) * (2 : Int) ^ (exponent - phase.exponent)

private theorem alignedEvaluation (phase : Phase) (exponent : Nat) (fits : phase.exponent ≤ exponent) :
    dyadicPhase (alignedNumerator phase exponent) exponent = phaseEvaluation (asPhase phase) := by
  rw [phaseEvaluation_aligned phase exponent fits]
  congr 1
  simp [alignedNumerator, Nat.shiftLeft_eq]

private theorem turnEvaluation (phase : Phase) (negative : Bool) (exponent : Nat)
    (fits : phase.exponent ≤ exponent) (nonzero : negative = true → exponent ≠ 0) :
    dyadicPhase (WidePhase.turnNumeratorAt (phase, negative) exponent) exponent =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  change dyadicPhase (alignedNumerator phase exponent +
    (if negative then (2 : Int) ^ (exponent - 1) else 0)) exponent = _
  rw [dyadicPhase_add, alignedEvaluation phase exponent fits]
  cases negative with
  | false => simp [dyadicPhase]
  | true => simp [dyadicPhase_half exponent (nonzero rfl)]

private theorem reductionEvaluation (numerator : Int) (exponent : Nat) (phase : Phase) (negative : Bool)
    (fits : phase.exponent ≤ exponent)
    (residue : WidePhase.turnNumeratorAt (phase, negative) exponent = numerator % (2 : Int) ^ exponent) :
    dyadicPhase numerator exponent = (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  have nonzero : negative = true → exponent ≠ 0 := by
    intro sign integer
    subst negative
    subst exponent
    simp [WidePhase.turnNumeratorAt] at residue
    omega
  rw [← dyadicPhase_mod numerator exponent, ← residue, turnEvaluation _ _ _ fits nonzero]

private theorem phaseProduct_evaluation (left right phase : Phase) (negative : Bool)
    (computed : WidePhase.phaseProduct left right = .ok (phase, negative)) :
    phaseEvaluation (asPhase left) * phaseEvaluation (asPhase right) =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  let exponent := max left.exponent right.exponent
  obtain ⟨_, fits, residue⟩ := WidePhase.phaseProduct_sound left right (phase, negative) computed
  rw [← alignedEvaluation left exponent (Nat.le_max_left _ _),
    ← alignedEvaluation right exponent (Nat.le_max_right _ _), ← dyadicPhase_add]
  exact reductionEvaluation _ _ _ _ fits residue

private theorem termProduct_evaluation (left right : Term) (result : Option Term)
    (computed : WidePhase.termProduct left right = .ok result) :
    evaluateTerms result.toList = termEvaluation left * termEvaluation right := by
  unfold WidePhase.termProduct at computed
  cases phases : WidePhase.phaseProduct left.phase right.phase with
  | error error => simp [phases, bind, Except.bind] at computed
  | ok key =>
    obtain ⟨phase, negative⟩ := key
    simp only [phases, bind, Except.bind] at computed
    exact termProductCoefficient_evaluation left right result phase negative
      (phaseProduct_evaluation _ _ _ _ phases) computed

private theorem accumulatePair_evaluation (left right : Term) (before after : Array Term × Nat)
    (computed : WidePhase.accumulatePair left before right = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + termEvaluation left * termEvaluation right := by
  unfold WidePhase.accumulatePair at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · contradiction
  · cases product : WidePhase.termProduct left right with
    | error error => simp [product] at computed
    | ok candidate =>
      have meaning := termProduct_evaluation _ _ _ product
      cases candidate with
      | none =>
        simp only [product, pure, Except.pure, Except.ok.injEq] at computed
        rw [← computed, ← meaning]
        simp [evaluateTerms]
      | some term =>
        cases inserted : accumulateProduct before.1 term with
        | error error => simp [product, inserted] at computed
        | ok stored =>
          simp only [product, inserted, pure, Except.pure, Except.ok.injEq] at computed
          rw [← computed, accumulateProduct_evaluation _ _ _ inserted, ← meaning]
          simp [evaluateTerms]

private theorem multiplyRow_evaluation (left : Term) (right : List Term) (before after : Array Term × Nat)
    (computed : right.foldlM (WidePhase.accumulatePair left) before = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + termEvaluation left * evaluateTerms right := by
  induction right generalizing before with
  | nil =>
    have same : before = after := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases pair : WidePhase.accumulatePair left before first with
    | error error => simp [List.foldlM_cons, pair, bind, Except.bind] at computed
    | ok next =>
      simp only [List.foldlM_cons, pair, bind, Except.bind] at computed
      rw [ih _ computed, accumulatePair_evaluation _ _ _ _ pair, evaluateTerms_cons]
      ring

private theorem multiplyFold_evaluation (left right : List Term) (before after : Array Term × Nat)
    (computed : left.foldlM (fun state term => right.foldlM (WidePhase.accumulatePair term) state) before = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + evaluateTerms left * evaluateTerms right := by
  induction left generalizing before with
  | nil =>
    have same : before = after := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases row : right.foldlM (WidePhase.accumulatePair first) before with
    | error error => simp [List.foldlM_cons, row, bind, Except.bind] at computed
    | ok next =>
      simp only [List.foldlM_cons, row, bind, Except.bind] at computed
      rw [ih _ computed, multiplyRow_evaluation _ _ _ _ row, evaluateTerms_cons]
      ring

/-- Evaluate the exact dyadic coefficients and phase keys carried by the wide scalar. -/
noncomputable def evaluation (scalar : WideWire.WideScalar) : ℂ := evaluateTerms scalar.terms

/-- Successful wide signed construction denotes the exact complex root. -/
theorem checkedPhase_evaluation (numerator : Int) (exponent : Nat) (result : WideWire.WideScalar)
    (computed : WidePhase.checkedPhase numerator exponent = .ok result) :
    evaluation result = dyadicPhase numerator exponent := by
  unfold WidePhase.checkedPhase at computed
  cases reduced : WidePhase.reduceSigned numerator exponent with
  | error error => simp [reduced, bind, Except.bind] at computed
  | ok key =>
    obtain ⟨phase, negative⟩ := key
    simp only [reduced, bind, Except.bind] at computed
    have terms := WideWire.checkedTerms_terms _ _ computed
    have value := reductionEvaluation numerator exponent phase negative
      (WidePhase.reduceSigned_exponent_le _ _ _ reduced) (WidePhase.reduceSigned_at_input_exponent _ _ _ reduced)
    rw [evaluation, terms, value]
    cases negative <;> simp [evaluateTerms, termEvaluation, coefficientEvaluation_eq]

private theorem reflectedPhase_evaluation (phase : Phase) (valid : phase.valid = true)
    (nonzero : phase.numerator ≠ 0) :
    (starRingEnd ℂ) (phaseEvaluation (asPhase phase)) = -phaseEvaluation (asPhase (WidePhase.reflect phase)) := by
  have exponent := (WidePhase.reflect_coordinates phase valid nonzero).1
  have residue := WidePhase.reflect_negated_turn phase valid nonzero
  have aligned : WidePhase.turnNumeratorAt (WidePhase.reflect phase, true) phase.exponent =
      (-(phase.numerator : Int)) % (2 : Int) ^ phase.exponent := by
    simpa only [WidePhase.turnNumeratorAt, WidePhase.turnNumerator, exponent, Nat.sub_self, Int.pow_zero,
      Int.mul_one, ite_true] using residue
  have value := reductionEvaluation _ _ _ _ exponent.le aligned
  rw [← conjugate_dyadicPhase] at value
  simpa only [phaseEvaluation, asPhase, dyadicPhase, Int.cast_natCast, ite_true, neg_one_mul] using value

private theorem conjugateTerm_evaluation (term : Term) (valid : term.phase.valid = true) :
    termEvaluation (WidePhase.conjugateTerm term) = (starRingEnd ℂ) (termEvaluation term) := by
  by_cases zero : term.phase.numerator = 0
  · simp [WidePhase.conjugateTerm, zero, termEvaluation, phaseEvaluation, asPhase, conjugate_coefficientEvaluation]
  · simp only [WidePhase.conjugateTerm, zero, ite_false, termEvaluation, map_mul,
      conjugate_coefficientEvaluation, reflectedPhase_evaluation term.phase valid zero]
    simp [coefficientEvaluation_eq, neg_div]

private theorem mapConjugate_evaluation (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true) :
    evaluateTerms (terms.map WidePhase.conjugateTerm) = (starRingEnd ℂ) (evaluateTerms terms) := by
  induction terms with
  | nil => simp [evaluateTerms]
  | cons first rest ih =>
    rw [List.map_cons, evaluateTerms_cons, evaluateTerms_cons, map_add,
      conjugateTerm_evaluation _ (valid first (by simp)), ih]
    intro term member
    exact valid term (List.mem_cons_of_mem first member)

private theorem conjugateTerms_evaluation (terms : List Term) (valid : ∀ term ∈ terms, term.phase.valid = true) :
    evaluateTerms (WidePhase.conjugateTerms terms) = (starRingEnd ℂ) (evaluateTerms terms) := by
  cases terms with
  | nil => simp [WidePhase.conjugateTerms, evaluateTerms]
  | cons first rest =>
    by_cases zero : first.phase.numerator = 0
    · simp only [WidePhase.conjugateTerms, zero, ite_true, evaluateTerms_cons, map_add]
      have head := conjugateTerm_evaluation first (valid first (by simp))
      rw [show WidePhase.conjugateTerm first = first by simp [WidePhase.conjugateTerm, zero]] at head
      rw [← head, mapConjugate_evaluation, evaluateTerms_reverse]
      exact fun term member => valid term (List.mem_cons_of_mem first (List.mem_reverse.mp member))
    · simp only [WidePhase.conjugateTerms, zero, ite_false]
      rw [mapConjugate_evaluation, evaluateTerms_reverse]
      exact fun term member => valid term (List.mem_reverse.mp member)

/-- Successful conjugation on valid wide phases denotes complex conjugation. -/
theorem checkedConj_evaluation (input result : WideWire.WideScalar)
    (valid : ∀ term ∈ input.terms, term.phase.valid = true)
    (computed : WidePhase.checkedConj input = .ok result) :
    evaluation result = (starRingEnd ℂ) (evaluation input) := by
  unfold evaluation
  rw [WidePhase.checkedConj_terms _ _ computed]
  exact conjugateTerms_evaluation input.terms valid

/-- Every accepted byte input provides the validity needed by conjugation. -/
theorem decoded_checkedConj_evaluation (wire : ByteArray) (input result : WideWire.WideScalar)
    (decoded : WideWire.decodeWideBytes wire = .ok input)
    (computed : WidePhase.checkedConj input = .ok result) :
    evaluation result = (starRingEnd ℂ) (evaluation input) :=
  checkedConj_evaluation input result
    (fun term member => ((WideWire.decodeWideBytes_sound _ _ decoded).2.1 term member).1) computed

/-- Successful wide decodes represent the same exact value exactly when their canonical bytes match. -/
theorem decoded_evaluation_eq_iff_bytes (leftWire rightWire : ByteArray) (left right : WideWire.WideScalar)
    (leftDecoded : WideWire.decodeWideBytes leftWire = .ok left)
    (rightDecoded : WideWire.decodeWideBytes rightWire = .ok right) :
    evaluation left = evaluation right ↔ leftWire = rightWire := by
  obtain ⟨leftBytes, leftValid, leftOrdered⟩ := WideWire.decodeWideBytes_sound _ _ leftDecoded
  obtain ⟨rightBytes, rightValid, rightOrdered⟩ := WideWire.decodeWideBytes_sound _ _ rightDecoded
  simp only [evaluation, evaluateTerms_eq_iff left.terms right.terms leftValid rightValid leftOrdered rightOrdered]
  constructor
  · intro same
    simpa only [leftBytes, rightBytes] using congrArg WideWire.encodeWideBytes (WideWire.WideScalar.eq_of_terms_eq same)
  · intro same
    rw [← same] at rightDecoded
    exact congrArg WideWire.WideScalar.terms (Except.ok.inj (leftDecoded.symm.trans rightDecoded))

/-- Successful wide multiplication, including all intermediate merges, denotes complex multiplication. -/
theorem checkedMul_evaluation (left right result : WideWire.WideScalar)
    (computed : WidePhase.checkedMul left right = .ok result) :
    evaluation result = evaluation left * evaluation right := by
  unfold WidePhase.checkedMul at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · contradiction
  · cases folded : WidePhase.multiplySupports left.terms right.terms with
    | error error => simp [folded] at computed
    | ok state =>
      simp only [folded] at computed
      have terms := WideWire.checkedTerms_terms _ _ computed
      unfold WidePhase.multiplySupports at folded
      have value := multiplyFold_evaluation _ _ _ _ folded
      simpa [evaluation, terms, evaluateTerms, termEvaluation] using value

/-- Successful wide addition denotes complex addition. -/
theorem checkedAdd_evaluation (left right result : WideWire.WideScalar)
    (computed : WideMerge.checkedAdd left right = .ok result) :
    evaluation result = evaluation left + evaluation right :=
  mergedTerms_evaluation _ _ _ _ (WideMerge.checkedAdd_terms _ _ _ computed)

/-- Successful wide subtraction denotes complex subtraction. -/
theorem checkedSub_evaluation (left right result : WideWire.WideScalar)
    (computed : WideMerge.checkedSub left right = .ok result) :
    evaluation result = evaluation left - evaluation right :=
  subtractedTerms_evaluation _ _ _ _ (WideMerge.checkedSub_terms _ _ _ computed)

/-- An accepted external phase reply reproduces the exact input root and canonical bytes. -/
theorem verifiedPhase_evaluation (numerator : Int) (exponent : Nat) (proposed : ByteArray)
    (result : WideWire.WideScalar)
    (verified : WideResult.checkOutput (WidePhase.checkedPhase numerator exponent) proposed = .ok result) :
    WideWire.encodeWideBytes result = proposed ∧ evaluation result = dyadicPhase numerator exponent := by
  obtain ⟨computed, decoded⟩ := WideResult.checkOutput_sound _ _ _ verified
  exact ⟨(WideWire.decodeWideBytes_sound _ _ decoded).1, checkedPhase_evaluation _ _ _ computed⟩

/-- An accepted external conjugation of a wire input reproduces complex conjugation and canonical bytes. -/
theorem verifiedConj_evaluation (input proposed : ByteArray) (scalar result : WideWire.WideScalar)
    (decoded : WideWire.decodeWideBytes input = .ok scalar)
    (verified : WideResult.checkOutput (WidePhase.checkedConj scalar) proposed = .ok result) :
    WideWire.encodeWideBytes result = proposed ∧ evaluation result = (starRingEnd ℂ) (evaluation scalar) := by
  obtain ⟨computed, decodedOutput⟩ := WideResult.checkOutput_sound _ _ _ verified
  exact ⟨(WideWire.decodeWideBytes_sound _ _ decodedOutput).1, decoded_checkedConj_evaluation _ _ _ decoded computed⟩

/-- An accepted external product reproduces the exact complex product and canonical bytes. -/
theorem verifiedMul_evaluation (left right result : WideWire.WideScalar) (proposed : ByteArray)
    (verified : WideResult.checkOutput (WidePhase.checkedMul left right) proposed = .ok result) :
    WideWire.encodeWideBytes result = proposed ∧ evaluation result = evaluation left * evaluation right := by
  obtain ⟨computed, decoded⟩ := WideResult.checkOutput_sound _ _ _ verified
  exact ⟨(WideWire.decodeWideBytes_sound _ _ decoded).1, checkedMul_evaluation _ _ _ computed⟩

/-- An accepted external sum reproduces the exact complex sum and canonical bytes. -/
theorem verifiedAdd_evaluation (left right result : WideWire.WideScalar) (proposed : ByteArray)
    (verified : WideResult.checkOutput (WideMerge.checkedAdd left right) proposed = .ok result) :
    WideWire.encodeWideBytes result = proposed ∧ evaluation result = evaluation left + evaluation right := by
  obtain ⟨computed, decoded⟩ := WideResult.checkOutput_sound _ _ _ verified
  exact ⟨(WideWire.decodeWideBytes_sound _ _ decoded).1, checkedAdd_evaluation _ _ _ computed⟩

/-- An accepted external difference reproduces the exact complex difference and canonical bytes. -/
theorem verifiedSub_evaluation (left right result : WideWire.WideScalar) (proposed : ByteArray)
    (verified : WideResult.checkOutput (WideMerge.checkedSub left right) proposed = .ok result) :
    WideWire.encodeWideBytes result = proposed ∧ evaluation result = evaluation left - evaluation right := by
  obtain ⟨computed, decoded⟩ := WideResult.checkOutput_sound _ _ _ verified
  exact ⟨(WideWire.decodeWideBytes_sound _ _ decoded).1, checkedSub_evaluation _ _ _ computed⟩

open Lean Elab.Command in
run_cmd do
  let theorems := #[``checkedPhase_evaluation, ``checkedConj_evaluation, ``decoded_checkedConj_evaluation,
    ``decoded_evaluation_eq_iff_bytes, ``checkedMul_evaluation, ``verifiedPhase_evaluation,
    ``verifiedConj_evaluation, ``verifiedMul_evaluation, ``checkedAdd_evaluation, ``checkedSub_evaluation,
    ``verifiedAdd_evaluation, ``verifiedSub_evaluation]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in theorems do
    for axiomName in ← collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "{theoremName} depends on forbidden axiom {axiomName}"
  logInfo m!"Audited {theorems.size} wide scalar denotation theorems"

end RInfScalarWideDenotation
