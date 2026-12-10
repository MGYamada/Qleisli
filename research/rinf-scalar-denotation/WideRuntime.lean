/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import CanonicalRuntime
import QleisliKernel.RInfScalar.PhaseComputation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Complex evaluation of the production wide scalar operations in `lean-kernel`
(`QleisliKernel.RInfScalar.Wide`). Addition and subtraction are the width-agnostic production
`checkedAdd` and `checkedSub`, whose evaluation theorems are in `CanonicalRuntime`. -/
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
    dyadicPhase (Wide.turnNumeratorAt (phase, negative) exponent) exponent =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  change dyadicPhase (alignedNumerator phase exponent +
    (if negative then (2 : Int) ^ (exponent - 1) else 0)) exponent = _
  rw [dyadicPhase_add, alignedEvaluation phase exponent fits]
  cases negative with
  | false => simp [dyadicPhase]
  | true => simp [dyadicPhase_half exponent (nonzero rfl)]

private theorem reductionEvaluation (numerator : Int) (exponent : Nat) (phase : Phase) (negative : Bool)
    (fits : phase.exponent ≤ exponent)
    (residue : Wide.turnNumeratorAt (phase, negative) exponent = numerator % (2 : Int) ^ exponent) :
    dyadicPhase numerator exponent = (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  have nonzero : negative = true → exponent ≠ 0 := by
    intro sign integer
    subst negative
    subst exponent
    simp [Wide.turnNumeratorAt] at residue
    omega
  rw [← dyadicPhase_mod numerator exponent, ← residue, turnEvaluation _ _ _ fits nonzero]

private theorem phaseProduct_evaluation (left right phase : Phase) (negative : Bool)
    (computed : Wide.phaseProduct left right = .ok (phase, negative)) :
    phaseEvaluation (asPhase left) * phaseEvaluation (asPhase right) =
      (if negative then -1 else 1) * phaseEvaluation (asPhase phase) := by
  let exponent := max left.exponent right.exponent
  obtain ⟨_, fits, residue⟩ := Wide.phaseProduct_sound left right (phase, negative) computed
  rw [← alignedEvaluation left exponent (Nat.le_max_left _ _),
    ← alignedEvaluation right exponent (Nat.le_max_right _ _), ← dyadicPhase_add]
  exact reductionEvaluation _ _ _ _ fits residue

private theorem termProduct_evaluation (left right : Term) (result : Option Term)
    (computed : Wide.termProduct left right = .ok result) :
    evaluateTerms result.toList = termEvaluation left * termEvaluation right := by
  unfold Wide.termProduct at computed
  cases phases : Wide.phaseProduct left.phase right.phase with
  | error error => simp [phases, bind, Except.bind] at computed
  | ok key =>
    obtain ⟨phase, negative⟩ := key
    simp only [phases, bind, Except.bind] at computed
    exact termProductCoefficient_evaluation left right result phase negative
      (phaseProduct_evaluation _ _ _ _ phases) computed

private theorem accumulatePair_evaluation (left right : Term) (before after : Array Term × Nat)
    (computed : Wide.accumulatePair left before right = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + termEvaluation left * termEvaluation right := by
  unfold Wide.accumulatePair at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · contradiction
  · cases product : Wide.termProduct left right with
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
    (computed : right.foldlM (Wide.accumulatePair left) before = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + termEvaluation left * evaluateTerms right := by
  induction right generalizing before with
  | nil =>
    have same : before = after := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases pair : Wide.accumulatePair left before first with
    | error error => simp [List.foldlM_cons, pair, bind, Except.bind] at computed
    | ok next =>
      simp only [List.foldlM_cons, pair, bind, Except.bind] at computed
      rw [ih _ computed, accumulatePair_evaluation _ _ _ _ pair, evaluateTerms_cons]
      ring

private theorem multiplyFold_evaluation (left right : List Term) (before after : Array Term × Nat)
    (computed : left.foldlM (fun state term => right.foldlM (Wide.accumulatePair term) state) before = .ok after) :
    evaluateTerms after.1.toList = evaluateTerms before.1.toList + evaluateTerms left * evaluateTerms right := by
  induction left generalizing before with
  | nil =>
    have same : before = after := Except.ok.inj computed
    simp [← same, evaluateTerms]
  | cons first rest ih =>
    cases row : right.foldlM (Wide.accumulatePair first) before with
    | error error => simp [List.foldlM_cons, row, bind, Except.bind] at computed
    | ok next =>
      simp only [List.foldlM_cons, row, bind, Except.bind] at computed
      rw [ih _ computed, multiplyRow_evaluation _ _ _ _ row, evaluateTerms_cons]
      ring

/-- Successful wide signed construction denotes the exact complex root. -/
theorem checkedPhase_evaluation (numerator : Int) (exponent : Nat) (result : Scalar)
    (computed : Wide.checkedPhase numerator exponent = .ok result) :
    evaluation result = dyadicPhase numerator exponent := by
  unfold Wide.checkedPhase at computed
  cases reduced : Wide.reduceSigned numerator exponent with
  | error error => simp [reduced, bind, Except.bind] at computed
  | ok key =>
    obtain ⟨phase, negative⟩ := key
    simp only [reduced, bind, Except.bind] at computed
    have terms := Wide.checkedTerms_terms _ _ computed
    have value := reductionEvaluation numerator exponent phase negative
      (Wide.reduceSigned_exponent_le _ _ _ reduced) (Wide.reduceSigned_at_input_exponent _ _ _ reduced)
    rw [evaluation, terms, value]
    cases negative <;> simp [evaluateTerms, termEvaluation, coefficientEvaluation_eq]

private theorem reflectedPhase_evaluation (phase : Phase) (valid : phase.valid = true)
    (nonzero : phase.numerator ≠ 0) :
    (starRingEnd ℂ) (phaseEvaluation (asPhase phase)) = -phaseEvaluation (asPhase (Wide.reflect phase)) := by
  have exponent := (Wide.reflect_coordinates phase valid nonzero).1
  have residue := Wide.reflect_negated_turn phase valid nonzero
  have aligned : Wide.turnNumeratorAt (Wide.reflect phase, true) phase.exponent =
      (-(phase.numerator : Int)) % (2 : Int) ^ phase.exponent := by
    simpa only [Wide.turnNumeratorAt, Wide.turnNumerator, exponent, Nat.sub_self, Int.pow_zero,
      Int.mul_one, ite_true] using residue
  have value := reductionEvaluation _ _ _ _ exponent.le aligned
  rw [← conjugate_dyadicPhase] at value
  simpa only [phaseEvaluation, asPhase, dyadicPhase, Int.cast_natCast, ite_true, neg_one_mul] using value

private theorem conjugateTerm_evaluation (term : Term) (valid : term.phase.valid = true) :
    termEvaluation (Wide.conjugateTerm term) = (starRingEnd ℂ) (termEvaluation term) := by
  by_cases zero : term.phase.numerator = 0
  · simp [Wide.conjugateTerm, zero, termEvaluation, phaseEvaluation, asPhase, conjugate_coefficientEvaluation]
  · simp only [Wide.conjugateTerm, zero, ite_false, termEvaluation, map_mul,
      conjugate_coefficientEvaluation, reflectedPhase_evaluation term.phase valid zero]
    simp [coefficientEvaluation_eq, neg_div]

private theorem mapConjugate_evaluation (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true) :
    evaluateTerms (terms.map Wide.conjugateTerm) = (starRingEnd ℂ) (evaluateTerms terms) := by
  induction terms with
  | nil => simp [evaluateTerms]
  | cons first rest ih =>
    rw [List.map_cons, evaluateTerms_cons, evaluateTerms_cons, map_add,
      conjugateTerm_evaluation _ (valid first (by simp)), ih]
    intro term member
    exact valid term (List.mem_cons_of_mem first member)

private theorem conjugateTerms_evaluation (terms : List Term) (valid : ∀ term ∈ terms, term.phase.valid = true) :
    evaluateTerms (Wide.conjugateTerms terms) = (starRingEnd ℂ) (evaluateTerms terms) := by
  cases terms with
  | nil => simp [Wide.conjugateTerms, evaluateTerms]
  | cons first rest =>
    by_cases zero : first.phase.numerator = 0
    · simp only [Wide.conjugateTerms, zero, ite_true, evaluateTerms_cons, map_add]
      have head := conjugateTerm_evaluation first (valid first (by simp))
      rw [show Wide.conjugateTerm first = first by simp [Wide.conjugateTerm, zero]] at head
      rw [← head, mapConjugate_evaluation, evaluateTerms_reverse]
      exact fun term member => valid term (List.mem_cons_of_mem first (List.mem_reverse.mp member))
    · simp only [Wide.conjugateTerms, zero, ite_false]
      rw [mapConjugate_evaluation, evaluateTerms_reverse]
      exact fun term member => valid term (List.mem_reverse.mp member)

/-- Successful conjugation on valid wide phases denotes complex conjugation. -/
theorem checkedConj_evaluation (input result : Scalar)
    (valid : ∀ term ∈ input.terms, term.phase.valid = true)
    (computed : Wide.checkedConj input = .ok result) :
    evaluation result = (starRingEnd ℂ) (evaluation input) := by
  unfold evaluation
  rw [Wide.checkedConj_terms _ _ computed]
  exact conjugateTerms_evaluation input.terms valid

/-- Every accepted wide byte input provides the validity needed by conjugation. -/
theorem decoded_checkedConj_evaluation (wire : ByteArray) (input result : Scalar)
    (decoded : Wide.decodeWideBytes wire = .ok input)
    (computed : Wide.checkedConj input = .ok result) :
    evaluation result = (starRingEnd ℂ) (evaluation input) :=
  checkedConj_evaluation input result
    (fun term member => ((Wide.decodeWideBytes_sound _ _ decoded).2.2.2 term member).phaseCanonical) computed

/-- Successful wide decodes represent the same exact value exactly when their canonical bytes match. -/
theorem decoded_evaluation_eq_iff_bytes (leftWire rightWire : ByteArray) (left right : Scalar)
    (leftDecoded : Wide.decodeWideBytes leftWire = .ok left)
    (rightDecoded : Wide.decodeWideBytes rightWire = .ok right) :
    evaluation left = evaluation right ↔ leftWire = rightWire := by
  obtain ⟨leftBytes, _, leftCanonical, _⟩ := Wide.decodeWideBytes_sound _ _ leftDecoded
  obtain ⟨rightBytes, _, rightCanonical, _⟩ := Wide.decodeWideBytes_sound _ _ rightDecoded
  rw [evaluation_eq_iff_terms left right leftCanonical rightCanonical]
  constructor
  · intro same
    simpa only [leftBytes, rightBytes] using congrArg encodeBytes (Scalar.eq_of_terms_eq same)
  · intro same
    rw [← same] at rightDecoded
    exact congrArg Scalar.terms (Except.ok.inj (leftDecoded.symm.trans rightDecoded))

/-- Successful wide multiplication, including all intermediate merges, denotes complex multiplication. -/
theorem checkedMul_evaluation (left right result : Scalar)
    (computed : Wide.checkedMul left right = .ok result) :
    evaluation result = evaluation left * evaluation right := by
  unfold Wide.checkedMul at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · contradiction
  · cases folded : Wide.multiplySupports left.terms right.terms with
    | error error => simp [folded] at computed
    | ok state =>
      simp only [folded] at computed
      have terms := Wide.checkedTerms_terms _ _ computed
      unfold Wide.multiplySupports at folded
      have value := multiplyFold_evaluation _ _ _ _ folded
      simpa [evaluation, terms, evaluateTerms, termEvaluation] using value

/-- A verified tag-3 phase proposal is the canonical encoding of the exact complex root
    that the request names. -/
theorem verifiedPhase_evaluation (request : Wide.PhaseComputation.Request)
    (result : Wide.PhaseComputation.Verified request) :
    encodeBytes result.scalar = request.proposed ∧
      evaluation result.scalar =
        dyadicPhase (if request.inverse then -(request.numerator : Int) else request.numerator)
          request.exponent :=
  ⟨result.canonicalProposal, checkedPhase_evaluation _ _ _ result.exact⟩

/-- `PhaseComputation.verify` accepts the canonical encoding of the exact phase whenever it fits
    the wire byte limit, and the scalar it returns denotes the exact complex root. Every result it
    accepts is covered by `verifiedPhase_evaluation`. -/
theorem verify_evaluation (request : Wide.PhaseComputation.Request) (scalar : Scalar)
    (computed : request.exact = .ok scalar) (proposal : request.proposed = encodeBytes scalar)
    (bytes : (encodeBytes scalar).size ≤ 256 * 1024) :
    ∃ result, Wide.PhaseComputation.verify request = .ok result ∧ result.scalar = scalar ∧
      evaluation scalar =
        dyadicPhase (if request.inverse then -(request.numerator : Int) else request.numerator)
          request.exponent :=
  let ⟨result, accepted, same⟩ :=
    Wide.PhaseComputation.verify_complete request scalar computed proposal bytes
  ⟨result, accepted, same, checkedPhase_evaluation _ _ _ computed⟩

open Lean Elab.Command in
run_cmd do
  let theorems := #[``checkedPhase_evaluation, ``checkedConj_evaluation, ``decoded_checkedConj_evaluation,
    ``decoded_evaluation_eq_iff_bytes, ``checkedMul_evaluation, ``verifiedPhase_evaluation,
    ``verify_evaluation]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in theorems do
    for axiomName in ← collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "{theoremName} depends on forbidden axiom {axiomName}"
  logInfo m!"Audited {theorems.size} wide scalar denotation theorems"

end RInfScalarWideDenotation
