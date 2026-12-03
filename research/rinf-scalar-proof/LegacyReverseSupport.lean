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

private theorem legacy_keys_nodup : RInfScalar.legacyPhases.toList.Nodup := by
  change ([⟨0, 0⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩] : List RInfScalar.Phase).Nodup
  simp [List.nodup_cons, RInfScalar.Phase.mk.injEq]

private theorem legacy_key_injective (left right : Fin 4)
    (same : RInfScalar.legacyPhases[left.val] = RInfScalar.legacyPhases[right.val]) : left = right := by
  apply Fin.eq_of_val_eq
  have leftBound : left.val < RInfScalar.legacyPhases.toList.length := left.isLt
  have rightBound : right.val < RInfScalar.legacyPhases.toList.length := right.isLt
  apply (legacy_keys_nodup.getElem_inj_iff (hi := leftBound) (hj := rightBound)).mp
  simpa only [Vector.getElem_toList] using same

private theorem legacy_lookup_snoc (previous : List RInfScalar.Term) (current : RInfScalar.Term)
    (fresh : ∀ term ∈ previous, term.phase ≠ current.phase)
    (index basis : Fin 4)
    (phase : RInfScalar.legacyPhases[index.val] = current.phase) :
    RInfScalar.legacyBasisCoefficient (previous ++ [current]) basis =
      if basis = index then current.coefficient else RInfScalar.legacyBasisCoefficient previous basis := by
  unfold RInfScalar.legacyBasisCoefficient
  rw [List.find?_append]
  by_cases same : basis = index
  · subst basis
    have noneBefore : previous.find? (fun term => term.phase == RInfScalar.legacyPhases[index.val]) = none := by
      apply List.find?_eq_none.mpr
      intro term member equal
      exact fresh term member (((kernel_phase_beq _ _).mp equal).trans phase)
    have hit : (current.phase == RInfScalar.legacyPhases[index.val]) = true :=
      (kernel_phase_beq _ _).mpr phase.symm
    simp [noneBefore, hit]
  · have miss : (current.phase == RInfScalar.legacyPhases[basis.val]) = false := by
      apply Bool.eq_false_iff.mpr
      intro equal
      apply same
      exact legacy_key_injective basis index (((kernel_phase_beq _ _).mp equal).symm.trans phase.symm)
    simp [same, miss]

abbrev LegacyBasisArray := Array (I128 × U32) 4#usize

/-- The wide dyadic in a Rust slot, interpreted as a Lean coefficient. -/
def legacyArrayCoefficient (coordinates : LegacyBasisArray) (slot : Fin 4) : RInfScalar.Coefficient :=
  let pair := coordinates.val[slot.val]?.getD (0#i128, 0#u32)
  ⟨pair.1.val, pair.2.val⟩

private theorem legacy_array_update (coordinates : LegacyBasisArray) (slot : Usize) (within : slot.val < 4)
    (basis : Fin 4) (coefficient : Coefficient) :
    legacyArrayCoefficient (coordinates.set slot
      (core.convert.num.FromI128I64.from coefficient.numerator, coefficient.exponent)) basis =
      if basis = ⟨slot.val, within⟩ then toKernelCoefficient coefficient else legacyArrayCoefficient coordinates basis := by
  unfold legacyArrayCoefficient
  rw [Array.set_val_eq]
  by_cases same : basis = ⟨slot.val, within⟩
  · subst basis
    simp [within, toKernelCoefficient, core.convert.num.FromI128I64.from_val_eq]
  · have distinct : basis.val ≠ slot.val := fun equal => same (Fin.eq_of_val_eq equal)
    simp [same, Ne.symm distinct]

private abbrev legacySupported (terms : List RInfScalar.Term) : Bool :=
  terms.all (fun term => RInfScalar.legacyPhases.toList.contains term.phase)

/-- Match the full Rust scan with the production Lean support test and all four lookups. -/
def LegacyBasisScan (terms : List RInfScalar.Term) (result : Option LegacyBasisArray) : Prop :=
  match result with
  | none => legacySupported terms = false
  | some coordinates =>
    legacySupported terms = true ∧
      (terms.Pairwise (fun left right => RInfScalar.phaseOrder left.phase right.phase = .lt) →
        ∀ basis : Fin 4, legacyArrayCoefficient coordinates basis = RInfScalar.legacyBasisCoefficient terms basis)

/-- Rust matches Lean support detection and its coordinate lookups on phase-ordered terms. -/
theorem extracted_legacy_basis_scan (rust : SparseScalar) (kernel : RInfScalar.Scalar)
    (mapped : kernel.terms = rust.val.map toKernelTerm) :
    SparseScalar.legacy_basis_coordinates rust ⦃ LegacyBasisScan kernel.terms ⦄ := by
  let terms := kernel.terms
  have length : terms.length = rust.val.length := by simp [terms, mapped]
  unfold SparseScalar.legacy_basis_coordinates SparseScalar.legacy_basis_coordinates_loop
  apply loop.spec_decr_nat (fun (_, _, index) => terms.length - index.val)
    (fun (source, coordinates, index) => source = rust ∧ index.val ≤ terms.length ∧
      LegacyBasisScan (terms.take index.val) (some coordinates))
  · rintro ⟨source, coordinates, index⟩ ⟨sameSource, bounded, collected⟩
    subst source
    unfold SparseScalar.legacy_basis_coordinates_loop.body
    dsimp only
    by_cases available : index.val < terms.length
    · have within : index.val < rust.val.length := by simpa only [length] using available
      have guard : index < Vec.len rust := by
        change index.val < (Vec.len rust).val
        rwa [Vec.len_val]
      rw [ite_eq_left guard, Vec.index_slice_index]
      apply spec_bind (Vec.index_usize_spec rust index within)
      intro current atIndex
      have read : terms[index.val]'available = toKernelTerm current := by
        simp [terms, mapped, ← atIndex]
      apply spec_bind (extracted_legacy_phase_index current.phase)
      intro result classified
      cases result with
      | none =>
        rw [spec_ok]
        change legacySupported terms = false
        apply List.all_eq_false.mpr
        refine ⟨toKernelTerm current, read ▸ List.getElem_mem available, ?_⟩
        exact fun hit => classified ((legacy_phase_contains _).mp hit)
      | some slot =>
        obtain ⟨inBasis, phaseMatch⟩ := classified
        have phase : RInfScalar.legacyPhases[slot.val] = toKernelPhase current.phase := by
          obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp phaseMatch
          simpa only [Vector.getElem_toList] using same
        have supported : RInfScalar.legacyPhases.toList.contains (toKernelPhase current.phase) = true :=
          (legacy_phase_contains _).mpr (List.mem_iff_getElem?.mpr ⟨slot.val, phaseMatch⟩)
        have updatedPrefix : terms.take (index.val + 1) = terms.take index.val ++ [toKernelTerm current] := by
          rw [List.take_succ_eq_append_getElem available, read]
        simp only [lift, Std.bind_ok]
        apply spec_bind (Array.update_spec coordinates slot
          (core.convert.num.FromI128I64.from current.coefficient.numerator, current.coefficient.exponent)
          (by rw [Array.length, coordinates.property]; exact inBasis))
        intro updated revision
        apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        intro next moved
        rw [spec_ok]
        have increased : next.val = index.val + 1 := by scalar_tac
        change (rust = rust ∧ next.val ≤ terms.length ∧
          LegacyBasisScan (terms.take next.val) (some updated)) ∧
          terms.length - next.val < terms.length - index.val
        refine ⟨⟨rfl, by omega, ?_⟩, by omega⟩
        rw [increased, updatedPrefix]
        refine ⟨?_, ?_⟩
        · simp only [legacySupported, List.all_append, List.all_cons, List.all_nil,
            toKernelTerm, supported, collected.1, Bool.and_self]
        · intro sorted basis
          have fresh : ∀ term ∈ terms.take index.val, term.phase ≠ (toKernelTerm current).phase := by
            intro term found equal
            have precedes := (List.pairwise_append.mp sorted).2.2 term found (toKernelTerm current) (by simp)
            simp [equal, RInfScalar.phase_order_exact] at precedes
          rw [revision, legacy_array_update coordinates slot inBasis,
            legacy_lookup_snoc _ _ fresh ⟨slot.val, inBasis⟩ basis phase]
          split
          · rfl
          · exact collected.2 (List.pairwise_append.mp sorted).1 basis
    · have guard : ¬ index < Vec.len rust := by
        change ¬ index.val < (Vec.len rust).val
        simpa only [Vec.len_val, ← length] using available
      rw [ite_eq_right guard, spec_ok]
      have complete : terms.take index.val = terms := List.take_of_length_le (by omega)
      rw [complete] at collected
      exact collected
  · refine ⟨rfl, by scalar_tac, ?_⟩
    have zero : (0#usize).val = 0 := by decide
    rw [zero, List.take_zero]
    refine ⟨rfl, ?_⟩
    intro _ basis
    have initialTerms : (Array.repeat 4#usize (0#i128, 0#u32)).val =
        List.replicate 4 (0#i128, 0#u32) := by cbv
    have entry : (List.replicate 4 (0#i128, 0#u32))[basis.val]? = some (0#i128, 0#u32) := by
      rw [List.getElem?_replicate, ite_eq_left basis.isLt]
    unfold legacyArrayCoefficient
    rw [initialTerms, entry]
    rfl

/-- The public Rust inverse stops at an outside phase whenever the production Lean inverse does. -/
theorem extracted_checked_to_legacy_unsupported (rust : SparseScalar) (kernel : RInfScalar.Scalar)
    (mapped : kernel.terms = rust.val.map toKernelTerm)
    (outside : RInfScalar.checkedToLegacy kernel = .ok none) :
    SparseScalar.checked_to_legacy rust = .ok (.Ok none) := by
  have unsupported : legacySupported kernel.terms = false :=
    (RInfScalar.checkedToLegacy_none_iff kernel).mp outside
  suffices proof : SparseScalar.checked_to_legacy rust ⦃ answer => answer = .Ok none ⦄ by
    revert proof
    cases SparseScalar.checked_to_legacy rust <;> simp
  unfold SparseScalar.checked_to_legacy
  apply spec_bind (extracted_legacy_basis_scan rust kernel mapped)
  intro result matched
  cases result with
  | none => rw [spec_ok]
  | some coordinates =>
    have supported := matched.1
    rw [unsupported] at supported
    contradiction

#print axioms extracted_legacy_phase_index
#print axioms extracted_legacy_basis_scan
#print axioms extracted_checked_to_legacy_unsupported

end RInfScalarResearch
