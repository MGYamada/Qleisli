import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP QleisliKernel
open alloc.vec (Vec)

namespace RInfScalarResearch

private theorem extracted_legacy_phase_equal (left right : Phase) :
    Phase.Insts.CoreCmpPartialEqPhase.eq left right = .ok (toKernelPhase left == toKernelPhase right) := by
  change (if left.numerator = right.numerator then Result.ok (decide (left.exponent = right.exponent))
      else .ok false) =
    .ok ((left.numerator.val == right.numerator.val) && (left.exponent.val == right.exponent.val))
  simp only [UScalar.eq_equiv left.numerator right.numerator, UScalar.eq_equiv left.exponent right.exponent]
  by_cases same : left.numerator.val = right.numerator.val
  · by_cases sameExponent : left.exponent.val = right.exponent.val <;> simp [same, sameExponent]
  · simp [same]

private theorem kernel_phase_beq (left right : RInfScalar.Phase) :
    (left == right) = true ↔ left = right := by
  cases left with
  | mk a b =>
    cases right with
    | mk c d =>
      change ((a == c) && (b == d)) = true ↔ _
      simp [RInfScalar.Phase.mk.injEq]

private theorem legacy_keys_mapped :
    LEGACY_PHASES.val.map toKernelPhase = RInfScalar.legacyPhases.toList := by cbv

/-- A returned slot has the same phase in Lean's basis. Absence excludes all four phases. -/
def LegacyPhaseIndex (phase : RInfScalar.Phase) (answer : Option Usize) : Prop :=
  match answer with
  | none => phase ∉ RInfScalar.legacyPhases.toList
  | some slot => slot.val < 4 ∧ RInfScalar.legacyPhases.toList[slot.val]? = some phase

/-- The extracted Rust scan finds the correct Lean basis slot or reports an outside phase. -/
theorem extracted_legacy_phase_index (phase : Phase) :
    legacy_phase_index phase ⦃ LegacyPhaseIndex (toKernelPhase phase) ⦄ := by
  let target := toKernelPhase phase
  let keys := RInfScalar.legacyPhases.toList
  have keyLength : keys.length = 4 := rfl
  have rustLength : LEGACY_PHASES.val.length = 4 := LEGACY_PHASES.property
  have sliceLength : (Slice.len (Array.to_slice LEGACY_PHASES)).val = 4 := by cbv
  unfold legacy_phase_index legacy_phase_index_loop
  apply loop.spec_decr_nat (fun index => 4 - index.val)
    (fun index => index.val ≤ 4 ∧ ∀ k : Nat, k < index.val → keys[k]? ≠ some target)
  · intro index ⟨bounded, before⟩
    unfold legacy_phase_index_loop.body
    simp only [lift, Std.bind_ok]
    by_cases available : index.val < 4
    · have guard : index < Slice.len (Array.to_slice LEGACY_PHASES) := by
        change index.val < (Slice.len (Array.to_slice LEGACY_PHASES)).val
        rw [sliceLength]
        exact available
      rw [ite_eq_left guard]
      have canRead : index.val < LEGACY_PHASES.val.length := by rwa [rustLength]
      apply spec_bind (Array.index_usize_spec LEGACY_PHASES index canRead)
      intro key atIndex
      rw [extracted_legacy_phase_equal, Std.bind_ok]
      have mapped : keys[index.val]? = some (toKernelPhase key) := by
        change RInfScalar.legacyPhases.toList[index.val]? = _
        rw [← legacy_keys_mapped, List.getElem?_map, List.getElem?_eq_getElem canRead, ← atIndex]
        rfl
      by_cases equal : (toKernelPhase key == target) = true
      · rw [ite_eq_left equal, spec_ok]
        exact ⟨available, mapped.trans (congrArg some ((kernel_phase_beq _ _).mp equal))⟩
      · rw [ite_eq_right equal]
        apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        intro next moved
        rw [spec_ok]
        have increased : next.val = index.val + 1 := by scalar_tac
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k earlier
        by_cases old : k < index.val
        · exact before k old
        · have current : k = index.val := by omega
          rw [current, mapped]
          exact fun same => equal ((kernel_phase_beq _ _).mpr (Option.some.inj same))
    · have guard : ¬ index < Slice.len (Array.to_slice LEGACY_PHASES) := by
        change ¬ index.val < (Slice.len (Array.to_slice LEGACY_PHASES)).val
        rw [sliceLength]
        exact available
      rw [ite_eq_right guard, spec_ok]
      change target ∉ keys
      intro member
      obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
      have within := (List.getElem?_eq_some_iff.mp found).1
      rw [keyLength] at within
      exact before k (by omega) found
  · constructor
    · scalar_tac
    · intro k before
      scalar_tac

private theorem legacy_phase_contains (phase : RInfScalar.Phase) :
    RInfScalar.legacyPhases.toList.contains phase = true ↔ phase ∈ RInfScalar.legacyPhases.toList := by
  let _ : LawfulBEq RInfScalar.Phase := {
    eq_of_beq := (kernel_phase_beq _ _).mp
    rfl := (kernel_phase_beq _ _).mpr rfl }
  exact List.contains_iff_mem

/-- The public Rust inverse stops at an outside phase whenever the production Lean inverse does. -/
theorem extracted_checked_to_legacy_unsupported (rust : SparseScalar) (kernel : RInfScalar.Scalar)
    (mapped : kernel.terms = rust.val.map toKernelTerm)
    (outside : RInfScalar.checkedToLegacy kernel = .ok none) :
    SparseScalar.checked_to_legacy rust = .ok (.Ok none) := by
  have unavailable := (RInfScalar.checkedToLegacy_none_iff kernel).mp outside
  obtain ⟨term, inKernel, notContained⟩ := List.all_eq_false.mp unavailable
  rw [mapped] at inKernel
  obtain ⟨outsideTerm, inRust, mappedTerm⟩ := List.mem_map.mp inKernel
  obtain ⟨badIndex, found⟩ := List.mem_iff_getElem?.mp inRust
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  have badPhase : toKernelPhase outsideTerm.phase ∉ RInfScalar.legacyPhases.toList := by
    intro member
    apply notContained
    rw [← mappedTerm]
    exact (legacy_phase_contains _).mpr member
  suffices proof : SparseScalar.checked_to_legacy rust ⦃ answer => answer = .Ok none ⦄ by
    revert proof
    cases SparseScalar.checked_to_legacy rust <;> simp
  unfold SparseScalar.checked_to_legacy SparseScalar.checked_to_legacy_loop
  apply loop.spec_decr_nat (fun (_, _, index) => rust.val.length - index.val)
    (fun (source, _, index) => source = rust ∧ index.val ≤ badIndex)
  · rintro ⟨source, coordinates, index⟩ ⟨sameSource, bounded⟩
    subst source
    unfold SparseScalar.checked_to_legacy_loop.body
    dsimp only
    have within : index.val < rust.val.length := by omega
    have guard : index < Vec.len rust := by
      change index.val < (Vec.len rust).val
      rwa [Vec.len_val]
    rw [ite_eq_left guard, Vec.index_slice_index]
    apply spec_bind (Vec.index_usize_spec rust index within)
    intro current atIndex
    apply spec_bind (extracted_legacy_phase_index current.phase)
    intro slot phaseResult
    cases slot with
    | none =>
      rw [spec_ok]
    | some slot =>
      obtain ⟨inBasis, phaseMatch⟩ := phaseResult
      have earlier : index.val < badIndex := by
        by_contra tooLate
        have atBad : index.val = badIndex := by omega
        have same : current = outsideTerm := by
          have read : rust.val[index.val]? = some current :=
            List.getElem?_eq_some_iff.mpr ⟨within, atIndex.symm⟩
          rw [atBad, found] at read
          exact (Option.some.inj read).symm
        apply badPhase
        rw [← same]
        exact List.mem_iff_getElem?.mpr ⟨slot.val, phaseMatch⟩
      simp only [lift, Std.bind_ok]
      apply spec_bind (Array.update_spec coordinates slot
        (core.convert.num.FromI128I64.from current.coefficient.numerator, current.coefficient.exponent)
        (by
          rw [Array.length, coordinates.property]
          exact inBasis))
      intro nextCoordinates _
      apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      intro next moved
      rw [spec_ok]
      have increased : next.val = index.val + 1 := by scalar_tac
      change (rust = rust ∧ next.val ≤ badIndex) ∧
        rust.val.length - next.val < rust.val.length - index.val
      exact ⟨⟨rfl, by omega⟩, by omega⟩
  · exact ⟨rfl, by scalar_tac⟩

#print axioms extracted_legacy_phase_index
#print axioms extracted_checked_to_legacy_unsupported

end RInfScalarResearch
