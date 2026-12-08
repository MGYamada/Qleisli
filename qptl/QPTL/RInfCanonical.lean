/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.DyadicCyclotomic

/-! Faithfulness of the complex evaluation on stored canonical term lists. -/
namespace QPTL.DyadicCyclotomic

open RInfScalar

noncomputable section

private def coefficientValue (value : Coefficient) : dyadicRationals :=
  coefficient value.numerator value.exponent

private theorem coefficientValue_ne_zero (value : Coefficient) (valid : value.valid = true) :
    coefficientValue value ≠ 0 := by
  intro zero
  have rational := congrArg (fun value : dyadicRationals => (value : ℚ)) zero
  change (value.numerator : ℚ) / (2 : ℚ) ^ value.exponent = 0 at rational
  have numerator : (value.numerator : ℚ) = 0 :=
    (div_eq_zero_iff.mp rational).resolve_right (by positivity)
  exact (value.valid_parts valid).1 (by exact_mod_cast numerator)

private theorem coefficientValue_injective (left right : Coefficient)
    (leftValid : left.valid = true) (rightValid : right.valid = true)
    (equal : coefficientValue left = coefficientValue right) : left = right := by
  have rational := congrArg (fun value : dyadicRationals => (value : ℚ)) equal
  change (left.numerator : ℚ) / (2 : ℚ) ^ left.exponent =
    (right.numerator : ℚ) / (2 : ℚ) ^ right.exponent at rational
  apply (Coefficient.canonical_eq_iff_same_value left right
    (left.valid_parts leftValid).2 (right.valid_parts rightValid).2).mpr
  change left.numerator * (2 : ℤ) ^ right.exponent = right.numerator * (2 : ℤ) ^ left.exponent
  exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp rational

private def earlier (left right : Term) : Prop :=
  phaseOrder left.phase right.phase = .lt

private theorem earlier_asymmetric {a b : Term} (ordered : earlier a b) (reversed : earlier b a) : False := by
  have swapped := phaseOrder_swap a.phase b.phase
  change phaseOrder a.phase b.phase = .lt at ordered
  change phaseOrder b.phase a.phase = .lt at reversed
  rw [ordered, reversed] at swapped
  cases swapped

private theorem earlier_phase_ne {a b : Term} (ordered : earlier a b) : a.phase ≠ b.phase := by
  intro equal
  exact earlier_asymmetric ordered (by simpa [earlier, equal] using ordered)

private theorem earlier_nodup {terms : List Term} (ordered : terms.Pairwise earlier) : terms.Nodup :=
  ordered.imp fun order equal => earlier_phase_ne order (congrArg Term.phase equal)

private def valueAt (phase : Phase) (terms : List Term) : dyadicRationals := by
  classical
  exact (terms.map fun term => if term.phase = phase then coefficientValue term.coefficient else 0).sum

private theorem scalarCoordinates_apply (scalar : Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) (phase : CanonicalPhase) :
    scalarCoordinates scalar valid phase = valueAt phase.val scalar.terms := by
  classical
  unfold scalarCoordinates valueAt
  change Finsupp.applyAddHom phase _ = _
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  rw [← List.attach_map_val (l := scalar.terms)]
  apply List.map_congr_left
  intro term _
  let key : CanonicalPhase := ⟨term.val.phase, valid term.val term.property⟩
  change Finsupp.single key (coefficientValue term.val.coefficient) phase =
    if term.val.phase = phase.val then coefficientValue term.val.coefficient else 0
  rw [Finsupp.single_apply]
  by_cases same : term.val.phase = phase.val
  · rw [ite_eq_left (Subtype.ext same : key = phase), ite_eq_left same]
  · have different : key ≠ phase := fun equal => same (congrArg Subtype.val equal)
    rw [ite_eq_right different, ite_eq_right same]

private theorem valueAt_absent (phase : Phase) (terms : List Term)
    (absent : ∀ term ∈ terms, term.phase ≠ phase) : valueAt phase terms = 0 := by
  classical
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    have different := absent head List.mem_cons_self
    have rest := ih fun term member => absent term (List.mem_cons_of_mem _ member)
    simpa only [valueAt, List.map_cons, List.sum_cons, ite_eq_right different, zero_add] using rest

private theorem valueAt_present (term : Term) (terms : List Term)
    (ordered : terms.Pairwise earlier) (member : term ∈ terms) :
    valueAt term.phase terms = coefficientValue term.coefficient := by
  classical
  induction terms with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨earlierThanTail, tailOrder⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp member with equal | inTail
    · subst term
      have omitted := valueAt_absent head.phase tail fun other found =>
        (earlier_phase_ne (earlierThanTail other found)).symm
      change (if head.phase = head.phase then coefficientValue head.coefficient else 0) +
        valueAt head.phase tail = coefficientValue head.coefficient
      rw [ite_eq_left rfl, omitted, add_zero]
    · have different := earlier_phase_ne (earlierThanTail term inTail)
      simpa only [valueAt, List.map_cons, List.sum_cons, ite_eq_right different, zero_add] using ih tailOrder inTail

/-- The coordinate support counts precisely the stored canonical terms. -/
theorem scalarCoordinates_support_card (scalar : Scalar) (canonical : scalar.Canonical) :
    (scalarCoordinates scalar (fun term member => (canonical.validTerms term member).1)).support.card =
      scalar.terms.length := by
  classical
  let valid (term : Term) (member : term ∈ scalar.terms) := (canonical.validTerms term member).1
  let keys : List CanonicalPhase := scalar.terms.attach.map fun term => ⟨term.val.phase, valid term.val term.property⟩
  have distinct : keys.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    change (keys.map (fun phase => phase.val)).Nodup
    have phases : (scalar.terms.map Term.phase).Nodup :=
      List.pairwise_map.mpr (canonical.increasing.imp fun earlier => earlier_phase_ne earlier)
    simpa only [keys, List.map_map, Function.comp_def, List.attach_map_val] using phases
  have support : (scalarCoordinates scalar valid).support = keys.toFinset := by
    ext phase
    rw [Finsupp.mem_support_iff, List.mem_toFinset, List.mem_map]
    constructor
    · intro nonzero
      by_contra absent
      apply nonzero
      rw [scalarCoordinates_apply]
      exact valueAt_absent phase.val scalar.terms
        (fun term member same => absent ⟨⟨term, member⟩, by simp, Subtype.ext same⟩)
    · rintro ⟨term, _, rfl⟩
      rw [scalarCoordinates_apply, valueAt_present term.val _ canonical.increasing term.property]
      exact coefficientValue_ne_zero term.val.coefficient (canonical.validTerms term.val term.property).2
  rw [support, List.toFinset_card_of_nodup distinct]
  simp [keys]

/-- A canonical list for the factored QPE prefix has exactly the proved
    coordinate support size. -/
theorem qpeProduct_terms_length (scalar : Scalar) (canonical : scalar.Canonical)
    (level count : Nat) (fits : count ≤ level)
    (denotes : scalarEvaluation scalar =
      ∏ index ∈ Finset.range count, (1 + complexRoot level ^ (2 ^ index))) :
    scalar.terms.length = 2 ^ count := by
  let valid (term : Term) (member : term ∈ scalar.terms) := (canonical.validTerms term member).1
  rw [← scalarCoordinates_support_card scalar canonical]
  exact qpeProduct_support_card level count fits (scalarCoordinates scalar valid)
    ((scalarCoordinates_evaluate scalar valid).trans denotes)

private theorem member_from_coordinates (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (equal : scalarCoordinates left (fun term found => (leftCanonical.validTerms term found).1) =
      scalarCoordinates right (fun term found => (rightCanonical.validTerms term found).1)) :
    left.terms ⊆ right.terms := by
  intro term member
  let phase : CanonicalPhase := ⟨term.phase, (leftCanonical.validTerms term member).1⟩
  have agree : scalarCoordinates left _ phase = scalarCoordinates right _ phase :=
    congrArg (fun coordinates => coordinates phase) equal
  rw [scalarCoordinates_apply, scalarCoordinates_apply] at agree
  have leftValue := valueAt_present term left.terms leftCanonical.increasing member
  change valueAt term.phase left.terms = valueAt term.phase right.terms at agree
  have present : ∃ other ∈ right.terms, other.phase = term.phase := by
    by_contra missing
    have zero : valueAt term.phase right.terms = 0 := valueAt_absent _ _ fun other found same =>
      missing ⟨other, found, same⟩
    exact coefficientValue_ne_zero term.coefficient (leftCanonical.validTerms term member).2
      (leftValue.symm.trans (agree.trans zero))
  obtain ⟨other, found, samePhase⟩ := present
  have rightValue := valueAt_present other right.terms rightCanonical.increasing found
  rw [samePhase] at rightValue
  have sameCoefficient := coefficientValue_injective term.coefficient other.coefficient
    (leftCanonical.validTerms term member).2 (rightCanonical.validTerms other found).2
    (leftValue.symm.trans (agree.trans rightValue))
  have sameTerm : term = other := congrArg₂ Term.mk samePhase.symm sameCoefficient
  rwa [sameTerm]

/-- Complex equality is exact equality of the stored lists for canonical sparse scalars. -/
theorem scalarEvaluation_eq_iff_terms (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    scalarEvaluation left = scalarEvaluation right ↔ left.terms = right.terms := by
  constructor
  · intro evaluation
    have coordinates := (scalarEvaluation_eq_iff_sparseCoordinates left right
      (fun term member => (leftCanonical.validTerms term member).1)
      (fun term member => (rightCanonical.validTerms term member).1)).mp evaluation
    have perm : left.terms.Perm right.terms :=
      (List.perm_ext_iff_of_nodup (earlier_nodup leftCanonical.increasing)
        (earlier_nodup rightCanonical.increasing)).mpr fun _ =>
          ⟨fun member => member_from_coordinates left right leftCanonical rightCanonical coordinates member,
           fun member => member_from_coordinates right left rightCanonical leftCanonical coordinates.symm member⟩
    exact List.Perm.eq_of_pairwise
      (fun _ _ _ _ forwards backwards => (earlier_asymmetric forwards backwards).elim)
      leftCanonical.increasing rightCanonical.increasing perm
  · intro same
    unfold scalarEvaluation
    rw [same]

#print axioms qpeProduct_terms_length
#print axioms scalarEvaluation_eq_iff_terms

/-- Decide finite-level membership by testing the reduced denominator of every term. -/
def fitsLevel (scalar : Scalar) (level : Nat) : Bool :=
  scalar.terms.all fun term => term.phase.exponent ≤ level + 1

/-- The support test is equivalent to membership in the embedded finite cyclotomic ring. -/
theorem fitsLevel_iff_mem (scalar : Scalar) (level : Nat) (canonical : scalar.Canonical) :
    fitsLevel scalar level = true ↔ scalarEvaluation scalar ∈ (complexEvaluation level).range := by
  classical
  constructor
  · intro fits
    have admissible : ∀ term ∈ scalar.terms,
        term.phase.valid = true ∧ term.phase.exponent ≤ level + 1 := by
      intro term member
      exact ⟨(canonical.validTerms term member).1,
        of_decide_eq_true (List.all_eq_true.mp fits term member)⟩
    exact RingHom.mem_range.mpr
      ⟨scalarAtLevel scalar level admissible, scalarEvaluation_atLevel scalar level admissible⟩
  · intro member
    obtain ⟨value, evaluation⟩ := RingHom.mem_range.mp member
    have inSpan := complexEvaluation_mem_span_levelPhases level value
    rw [evaluation] at inSpan
    obtain ⟨coordinates, supported, sum⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination dyadicRationals).mp inSpan
    have valid term member := (canonical.validTerms term member).1
    have same : coordinates = scalarCoordinates scalar valid :=
      phaseEvaluation_dyadic_linearIndependent.finsuppLinearCombination_injective
        (sum.trans (scalarCoordinates_evaluate scalar valid).symm)
    apply List.all_eq_true.mpr
    intro term member
    let phase : CanonicalPhase := ⟨term.phase, valid term member⟩
    have nonzero : coordinates phase ≠ 0 := by
      rw [same, scalarCoordinates_apply, valueAt_present term _ canonical.increasing member]
      exact coefficientValue_ne_zero term.coefficient (canonical.validTerms term member).2
    have subset := (Finsupp.mem_supported (R := dyadicRationals) coordinates).mp supported
    exact decide_eq_true (subset (Finsupp.mem_support_iff.mpr nonzero))

#print axioms fitsLevel_iff_mem

/-- At conductor one the ring is the dyadics and every canonical phase
    must be the zero key. -/
theorem zeroPhases_iff_mem_dyadics (scalar : Scalar) (canonical : scalar.Canonical) :
    (scalar.terms.all fun term => term.phase.exponent == 0) = true ↔
      scalarEvaluation scalar ∈ coefficientToComplex.range := by
  have dyadicRange : (complexEvaluation 0).range = coefficientToComplex.range := by
    rw [complexEvaluation_range]
    have root : complexRoot 0 = -1 := by simpa using complexRoot_pow_half 0
    rw [root]
    apply le_antisymm
    · apply Subring.closure_le.mpr
      intro value member
      rcases member with coeff | minusOne
      · exact coeff
      · obtain rfl : value = (-1 : ℂ) := Set.mem_singleton_iff.mp minusOne
        exact Subring.neg_mem _ (Subring.one_mem _)
    · intro value member
      exact Subring.subset_closure (Set.mem_union_left _ member)
  rw [← dyadicRange, ← fitsLevel_iff_mem scalar 0 canonical]
  constructor
  · intro accepts
    apply List.all_eq_true.mpr
    intro term member
    have zero := beq_iff_eq.mp (List.all_eq_true.mp accepts term member)
    simp [zero]
  · intro fits
    apply List.all_eq_true.mpr
    intro term member
    have within : term.phase.exponent ≤ 1 := of_decide_eq_true (List.all_eq_true.mp fits term member)
    have valid := (Phase.valid_iff term.phase).mp (canonical.validTerms term member).1
    apply beq_iff_eq.mpr
    split at valid
    · exact valid
    · have zero : term.phase.exponent - 1 = 0 := by omega
      rw [zero, pow_zero] at valid
      omega

#print axioms zeroPhases_iff_mem_dyadics

end
end QPTL.DyadicCyclotomic
