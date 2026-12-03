import PhaseOrder
import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private abbrev WireTermAnswer := core.result.Result Term ScalarError

private def previousPhaseFits (previous : Option Phase) (phase : Phase) : Prop :=
  match previous with
  | none => True
  | some prior =>
    prior.numerator.val * 2 ^ phase.exponent.val < phase.numerator.val * 2 ^ prior.exponent.val

private instance (previous : Option Phase) (phase : Phase) : Decidable (previousPhaseFits previous phase) := by
  cases previous <;> unfold previousPhaseFits <;> infer_instance

private def wirePhaseValid (phase : Phase) : Prop :=
  if phase.numerator.val = 0 then phase.exponent.val = 0
  else phase.numerator.val % 2 = 1 ∧ phase.numerator.val < 2 ^ (phase.exponent.val - 1)

private instance (phase : Phase) : Decidable (wirePhaseValid phase) := by
  unfold wirePhaseValid
  infer_instance

def wireTermCheckModel (previous : Option Phase) (term : Term) : WireTermAnswer :=
  if 1000000 < max term.phase.exponent.val term.coefficient.exponent.val then .Err .Capacity
  else if wirePhaseValid term.phase ∧ term.coefficient.numerator.val ≠ 0 ∧
      (term.coefficient.exponent.val = 0 ∨ term.coefficient.numerator.val.tmod 2 ≠ 0) ∧
      previousPhaseFits previous term.phase then .Ok term
  else .Err .InvalidWire

/-- The row policy accepts the canonical phase, coefficient and order within the shared exponent bound. -/
theorem wireTermCheckModel_ok (previous : Option Phase) (term : Term)
    (phase : (toKernelPhase term.phase).valid = true)
    (coefficient : (toKernelTerm term).coefficient.valid = true)
    (bounds : max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000)
    (ordered : ∀ prior ∈ previous.toList,
      QleisliKernel.RInfScalar.phaseOrder (toKernelPhase prior) (toKernelPhase term.phase) = .lt) :
    wireTermCheckModel previous term = .Ok term := by
  have validPhase : wirePhaseValid term.phase :=
    (QleisliKernel.RInfScalar.Phase.valid_iff _).1 phase
  obtain ⟨nonzero, reduced⟩ := QleisliKernel.RInfScalar.Coefficient.valid_parts _ coefficient
  have sign : term.coefficient.numerator.val ≠ 0 := nonzero
  have canonical : term.coefficient.exponent.val = 0 ∨ term.coefficient.numerator.val.tmod 2 ≠ 0 := by
    rcases reduced with integer | odd
    · exact .inl integer
    · refine .inr ?_
      intro divisible
      exact odd (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_iff_tmod_eq_zero.mpr divisible))
  have validOrder : previousPhaseFits previous term.phase := by
    cases previous with
    | none => trivial
    | some prior =>
      have lt := ordered prior (by simp)
      rw [QleisliKernel.RInfScalar.phase_order_exact] at lt
      exact Nat.compare_eq_lt.mp lt
  rw [wireTermCheckModel, ite_eq_right (Nat.not_lt.mpr bounds),
    ite_eq_left ⟨validPhase, sign, canonical, validOrder⟩]

private def checkPreviousPhase (previous : Option Phase) (term : Term) : Result WireTermAnswer := do
  let unordered ← core.option.Option.is_some_and
    parse_wire_term.closure.Insts.CoreOpsFunctionFnOnceTuplePhaseBool previous term.phase
  if unordered then .ok (.Err .InvalidWire) else .ok (.Ok term)

private theorem relative_phase_order (previous : Option Phase) (phase : Phase) :
    core.option.Option.is_some_and
      parse_wire_term.closure.Insts.CoreOpsFunctionFnOnceTuplePhaseBool previous phase
      ⦃ unordered => unordered = false ↔ previousPhaseFits previous phase ⦄ := by
  cases previous with
  | none => simp [previousPhaseFits, spec_ok]
  | some prior =>
    simp only [core.option.Option.is_some_and_some,
      parse_wire_term.closure.Insts.CoreOpsFunctionFnOnceTuplePhaseBool,
      parse_wire_term.closure.Insts.CoreOpsFunctionFnOnceTuplePhaseBool.call_once,
      core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
      core.cmp.PartialOrd.ge_body,
      Phase.Insts.CoreCmpPartialOrdPhase.partial_cmp, extracted_phase_compare, Std.bind_ok,
      previousPhaseFits]
    change Std.bind (Result.ok _) _ ⦃ _ ⦄
    rw [Std.bind_ok, spec_ok]
    let first := prior.numerator.val * 2 ^ phase.exponent.val
    let second := phase.numerator.val * 2 ^ prior.exponent.val
    change decide (some (compare first second) = some .gt ∨ some (compare first second) = some .eq) =
      false ↔ first < second
    rw [← Nat.compare_eq_lt]
    cases compare first second <;> decide

private theorem check_previous_phase (previous : Option Phase) (term : Term) :
    checkPreviousPhase previous term ⦃ result =>
      result = if previousPhaseFits previous term.phase then .Ok term else .Err .InvalidWire ⦄ := by
  unfold checkPreviousPhase
  apply spec_bind (relative_phase_order previous term.phase)
  intro unordered order
  by_cases accepted : previousPhaseFits previous term.phase
  · simp [order.mpr accepted, accepted, spec_ok]
  · have rejects : unordered = true := by
      cases unordered with
      | false => exact False.elim ((order.not.mpr accepted) rfl)
      | true => rfl
    simp [rejects, accepted, spec_ok]

def checkRustWireTerm (previous : Option Phase) (term : Term) : Result WireTermAnswer := do
  let largest ← lift (core.cmp.impls.OrdU32.max term.phase.exponent term.coefficient.exponent)
  if largest > MAX_EXPONENT then .ok (.Err .Capacity)
  else
    let valid ← Phase.valid term.phase
    if valid then
      if term.coefficient.numerator = 0#i64 then .ok (.Err .InvalidWire)
      else if term.coefficient.exponent != 0#u32 then
        let remainder ← term.coefficient.numerator % 2#i64
        if remainder = 0#i64 then .ok (.Err .InvalidWire)
        else checkPreviousPhase previous term
      else checkPreviousPhase previous term
    else .ok (.Err .InvalidWire)

theorem extracted_check_rust_wire_term (previous : Option Phase) (term : Term) :
    checkRustWireTerm previous term ⦃ result => result = wireTermCheckModel previous term ⦄ := by
  unfold checkRustWireTerm wireTermCheckModel
  have maximum := core.cmp.impls.OrdU32.max_val term.phase.exponent term.coefficient.exponent
  simp only [lift, Std.bind_ok]
  have capacityTest : MAX_EXPONENT < core.cmp.impls.OrdU32.max term.phase.exponent term.coefficient.exponent ↔
      1000000 < max term.phase.exponent.val term.coefficient.exponent.val := by
    rw [UScalar.lt_equiv, maximum]
    have limit : MAX_EXPONENT.val = 1000000 := by unfold MAX_EXPONENT; decide
    rw [limit]
  by_cases over : 1000000 < max term.phase.exponent.val term.coefficient.exponent.val
  · simp [capacityTest.mpr over, over, spec_ok]
  · rw [ite_eq_right (capacityTest.not.mpr over), ite_eq_right over]
    apply spec_bind (extracted_phase_valid term.phase)
    intro flag phaseCheck
    change flag = true ↔ wirePhaseValid term.phase at phaseCheck
    by_cases phaseOK : wirePhaseValid term.phase
    · rw [ite_eq_left (phaseCheck.mpr phaseOK)]
      have numeratorZero : term.coefficient.numerator = 0#i64 ↔ term.coefficient.numerator.val = 0 := by
        rw [IScalar.eq_equiv]
        rfl
      by_cases zero : term.coefficient.numerator.val = 0
      · simp [numeratorZero.mpr zero, phaseOK, spec_ok]
      · rw [ite_eq_right (numeratorZero.not.mpr zero)]
        have exponentZero : term.coefficient.exponent = 0#u32 ↔ term.coefficient.exponent.val = 0 := by
          rw [UScalar.eq_equiv]
          rfl
        by_cases integer : term.coefficient.exponent.val = 0
        · have branch : ¬ (term.coefficient.exponent != 0#u32) = true :=
            bne_iff_ne.not.mpr (not_not_intro (exponentZero.mpr integer))
          rw [ite_eq_right branch]
          simpa [phaseOK, zero, integer] using check_previous_phase previous term
        · have branch := bne_iff_ne.mpr (exponentZero.not.mpr integer)
          rw [ite_eq_left branch]
          apply spec_bind (I64.rem_spec term.coefficient.numerator (y := 2#i64) (by decide))
          intro remainder rest
          have zeroRemainder : remainder = 0#i64 ↔ term.coefficient.numerator.val.tmod 2 = 0 := by
            rw [IScalar.eq_equiv, rest]
            rfl
          by_cases even : term.coefficient.numerator.val.tmod 2 = 0
          · simp [zeroRemainder.mpr even, phaseOK, zero, integer, even, spec_ok]
          · rw [ite_eq_right (zeroRemainder.not.mpr even)]
            simpa [phaseOK, zero, integer, even] using check_previous_phase previous term
    · rw [ite_eq_right (phaseCheck.not.mpr phaseOK)]
      simp [phaseOK, spec_ok]

#print axioms wireTermCheckModel_ok
#print axioms extracted_check_rust_wire_term

end RInfScalarResearch
