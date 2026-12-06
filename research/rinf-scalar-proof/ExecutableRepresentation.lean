import SingletonAddition
import ScalarModel

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP QleisliKernel
open alloc.vec (Vec)

namespace RInfScalarResearch

/-- Exact field limits of a transportable scalar term, independently of its canonicality. -/
structure ScalarTermFits (term : RInfScalar.Term) : Prop where
  phaseNumerator : term.phase.numerator < 2 ^ 64
  phaseExponent : term.phase.exponent ≤ 1000000
  coefficientNumerator : FitsCoefficient term.coefficient.numerator
  coefficientExponent : term.coefficient.exponent ≤ 1000000

/-- Reconstruct the actual extracted Rust words from validated integer fields. -/
def toRustTerm (term : RInfScalar.Term) (fits : ScalarTermFits term) : Term :=
  ⟨⟨UScalar.ofNatCore term.phase.numerator fits.phaseNumerator,
      UScalar.ofNatCore term.phase.exponent (by
        have h := fits.phaseExponent
        change term.phase.exponent < 2 ^ 32
        omega)⟩,
    ⟨IScalar.ofIntCore term.coefficient.numerator fits.coefficientNumerator,
      UScalar.ofNatCore term.coefficient.exponent (by
        have h := fits.coefficientExponent
        change term.coefficient.exponent < 2 ^ 32
        omega)⟩⟩

/-- Converting the recovered words back preserves every field. -/
theorem toKernelTerm_toRustTerm (term : RInfScalar.Term) (fits : ScalarTermFits term) :
    toKernelTerm (toRustTerm term fits) = term := by
  cases term with
  | mk phase coefficient =>
    cases phase
    cases coefficient
    simp [toRustTerm, toKernelTerm, toKernelPhase, toKernelCoefficient,
      UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq]

/-- Equality of mapped terms reflects equality of all four extracted Rust fields. -/
theorem toKernelTerm_injective : Function.Injective toKernelTerm := by
  rintro ⟨⟨leftNumerator, leftExponent⟩, ⟨leftCoefficient, leftScale⟩⟩
    ⟨⟨rightNumerator, rightExponent⟩, ⟨rightCoefficient, rightScale⟩⟩ same
  simp only [toKernelTerm, toKernelPhase, toKernelCoefficient, RInfScalar.Term.mk.injEq,
    RInfScalar.Phase.mk.injEq, RInfScalar.Coefficient.mk.injEq] at same
  simp only [Term.mk.injEq, Phase.mk.injEq, Coefficient.mk.injEq, UScalar.eq_equiv, IScalar.eq_equiv]
  exact same

/-- Reconstructing a mapped Rust term returns exactly its original words. -/
theorem toRustTerm_toKernelTerm (term : Term) (fits : ScalarTermFits (toKernelTerm term)) :
    toRustTerm (toKernelTerm term) fits = term :=
  toKernelTerm_injective (toKernelTerm_toRustTerm _ _)

/-- Rebuild the Rust vector with the same term order and every original integer field. -/
def toRustSupport (terms : List RInfScalar.Term) (fits : ∀ term ∈ terms, ScalarTermFits term)
    (bounded : terms.length ≤ 4096) : SparseScalar :=
  Vec.from (terms.pmap toRustTerm fits) (by
    rw [List.length_pmap]
    have enough : 4096 ≤ Usize.max := by scalar_tac
    exact bounded.trans enough)

/-- The list of exact Lean fields survives construction of the Rust vector. -/
theorem toKernelSupport_toRustSupport (terms : List RInfScalar.Term)
    (fits : ∀ term ∈ terms, ScalarTermFits term) (bounded : terms.length ≤ 4096) :
    (toRustSupport terms fits bounded).val.map toKernelTerm = terms := by
  rw [toRustSupport, Vec.from_val, List.map_pmap]
  trans terms.pmap (fun term (_ : ScalarTermFits term) => term) fits
  · exact List.pmap_congr_left _ (fun term _ h _ => toKernelTerm_toRustTerm term h)
  · simp

private theorem term_list_map_injective : Function.Injective (List.map toKernelTerm) := by
  intro left right mapped
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons head tail => cases mapped
  | cons head tail ih =>
    cases right with
    | nil => cases mapped
    | cons first rest =>
      simp only [List.map_cons, List.cons.injEq] at mapped
      rw [toKernelTerm_injective mapped.1, ih mapped.2]

/-- Equality of the mapped support reflects equality of the actual Rust vectors. -/
theorem mapped_rust_support_injective :
    Function.Injective (fun scalar : SparseScalar => scalar.val.map toKernelTerm) := by
  intro left right mapped
  exact Vec.ext _ _ (term_list_map_injective mapped)

/-- Rebuilding a mapped Rust vector returns the original vector. -/
theorem toRustSupport_of_mapped (scalar : SparseScalar)
    (fits : ∀ term ∈ scalar.val.map toKernelTerm, ScalarTermFits term)
    (bounded : (scalar.val.map toKernelTerm).length ≤ 4096) :
    toRustSupport (scalar.val.map toKernelTerm) fits bounded = scalar :=
  mapped_rust_support_injective (toKernelSupport_toRustSupport _ _ _)

/-- Read the exact mathematical fields from the actual extracted machine representation. -/
def modelRustTerm (term : Term) : RInfScalarModel.Term :=
  ⟨⟨term.phase.numerator.val, term.phase.exponent.val⟩,
    ⟨term.coefficient.numerator.val, term.coefficient.exponent.val⟩⟩

@[simp] theorem model_term_toKernel (term : Term) :
    RInfScalarModel.toKernelTerm (modelRustTerm term) = toKernelTerm term := rfl

theorem extracted_model_phase_valid (phase : Phase) :
    Phase.valid phase ⦃ observed =>
      observed = true ↔
        (⟨phase.numerator.val, phase.exponent.val⟩ : RInfScalarModel.Phase).Canonical ⦄ :=
  extracted_phase_valid phase

theorem extracted_model_phase_order (left right : Phase) :
    Phase.Insts.CoreCmpOrd.cmp left right ⦃ observed =>
      observed = .lt ↔
        (⟨left.numerator.val, left.exponent.val⟩ : RInfScalarModel.Phase).Precedes
          ⟨right.numerator.val, right.exponent.val⟩ ⦄ := by
  rw [extracted_phase_compare, spec_ok, Nat.compare_eq_lt]
  rfl

/-- Invariants for an executable Rust scalar, with the word widths enforced by its type. -/
structure ExecutableRustValid (scalar : SparseScalar) : Prop where
  canonical : RInfScalarModel.CanonicalSupport (scalar.val.map modelRustTerm)
  count : scalar.val.length ≤ 4096
  exponents : ∀ term ∈ scalar.val, term.phase.exponent.val ≤ 1000000 ∧ term.coefficient.exponent.val ≤ 1000000

/-- The same storage profile on the production Lean side. -/
structure ExecutableLeanValid (scalar : RInfScalar.Scalar) : Prop where
  canonical : scalar.Canonical
  count : scalar.terms.length ≤ 4096
  fields : ∀ term ∈ scalar.terms, ScalarTermFits term

abbrev ExecutableRust := {scalar : SparseScalar // ExecutableRustValid scalar}
abbrev ExecutableLean := {scalar : RInfScalar.Scalar // ExecutableLeanValid scalar}

def executableRustModel (rust : ExecutableRust) : RInfScalarModel.CanonicalRust :=
  ⟨rust.val.val.map modelRustTerm, rust.property.canonical⟩

theorem executable_model_terms (rust : ExecutableRust) :
    (RInfScalarModel.toKernel (executableRustModel rust)).val.terms = rust.val.val.map toKernelTerm := by
  rw [RInfScalarModel.toKernel_terms]
  simp [executableRustModel, List.map_map, Function.comp_def]

/-- The total mathematical interpretation restricts to the exact executable storage profile. -/
noncomputable def toKernelScalar (rust : ExecutableRust) : ExecutableLean := by
  let lean := RInfScalarModel.toKernel (executableRustModel rust)
  have same : lean.val.terms = rust.val.val.map toKernelTerm := executable_model_terms rust
  refine ⟨lean.val, lean.property, ?_, ?_⟩
  · simpa only [same, List.length_map] using rust.property.count
  · intro term found
    rw [same] at found
    obtain ⟨raw, member, rfl⟩ := List.mem_map.mp found
    obtain ⟨phase, coefficient⟩ := rust.property.exponents raw member
    exact ⟨raw.phase.numerator.hBounds, phase, raw.coefficient.numerator.hBounds, coefficient⟩

theorem toKernelScalar_terms (rust : ExecutableRust) :
    (toKernelScalar rust).val.terms = rust.val.val.map toKernelTerm :=
  executable_model_terms rust

/-- Reify any canonical Lean scalar that fits the profile as the actual Rust vector. -/
def toRustScalar (lean : ExecutableLean) : ExecutableRust := by
  let rust := toRustSupport lean.val.terms lean.property.fields lean.property.count
  have same : rust.val.map toKernelTerm = lean.val.terms := toKernelSupport_toRustSupport _ _ _
  refine ⟨rust, ?_, ?_, ?_⟩
  · have model : rust.val.map modelRustTerm = (RInfScalarModel.fromKernel
        ⟨lean.val, lean.property.canonical⟩).val := by
      rw [RInfScalarModel.fromKernel_terms, ← same, List.map_map]
      rfl
    rw [model]
    exact (RInfScalarModel.fromKernel ⟨lean.val, lean.property.canonical⟩).property
  · have sameLength := congrArg List.length same
    rw [List.length_map] at sameLength
    exact sameLength.symm ▸ lean.property.count
  · intro term member
    have mapped : toKernelTerm term ∈ lean.val.terms := by
      rw [← same]
      exact List.mem_map.mpr ⟨term, member, rfl⟩
    have fits := lean.property.fields _ mapped
    exact ⟨fits.phaseExponent, fits.coefficientExponent⟩

theorem toRustScalar_terms (lean : ExecutableLean) :
    (toRustScalar lean).val.val.map toKernelTerm = lean.val.terms :=
  toKernelSupport_toRustSupport lean.val.terms lean.property.fields lean.property.count

theorem toKernelScalar_toRustScalar (lean : ExecutableLean) :
    toKernelScalar (toRustScalar lean) = lean := by
  apply Subtype.ext
  apply RInfScalar.Scalar.eq_of_terms_eq
  rw [toKernelScalar_terms, toRustScalar_terms]

theorem toRustScalar_toKernelScalar (rust : ExecutableRust) :
    toRustScalar (toKernelScalar rust) = rust := by
  apply Subtype.ext
  apply mapped_rust_support_injective
  exact (toRustScalar_terms (toKernelScalar rust)).trans (toKernelScalar_terms rust)

/-- Models of executed operations can use equality of the full ordered output support. -/
theorem executable_output_iff (kernel : RInfScalar.Scalar) (rust : ExecutableRust) :
    kernel = (toKernelScalar rust).val ↔ kernel.terms = rust.val.val.map toKernelTerm := by
  rw [← toKernelScalar_terms]
  exact ⟨congrArg RInfScalar.Scalar.terms, RInfScalar.Scalar.eq_of_terms_eq⟩

theorem executable_profile_limits :
    MAX_TERMS.val = RInfScalar.maxTerms ∧ MAX_EXPONENT.val = 1000000 := by cbv

theorem executable_equality_iff (left right : ExecutableRust) :
    toKernelScalar left = toKernelScalar right ↔ left = right := by
  constructor
  · intro same
    simpa only [toRustScalar_toKernelScalar] using congrArg toRustScalar same
  · exact congrArg toKernelScalar

private theorem extracted_phase_equality (left right : Phase) :
    Phase.Insts.CoreCmpPartialEqPhase.eq left right ⦃ answer => answer = true ↔ left = right ⦄ := by
  obtain ⟨leftNumerator, leftExponent⟩ := left
  obtain ⟨rightNumerator, rightExponent⟩ := right
  by_cases same : leftNumerator = rightNumerator <;>
    simp [Phase.Insts.CoreCmpPartialEqPhase.eq, spec_ok, same]

private theorem extracted_coefficient_equality (left right : Coefficient) :
    Coefficient.Insts.CoreCmpPartialEqCoefficient.eq left right ⦃
      answer => answer = true ↔ left = right ⦄ := by
  obtain ⟨leftNumerator, leftExponent⟩ := left
  obtain ⟨rightNumerator, rightExponent⟩ := right
  by_cases same : leftNumerator = rightNumerator <;>
    simp [Coefficient.Insts.CoreCmpPartialEqCoefficient.eq, spec_ok, same]

private theorem extracted_term_equality (left right : Term) :
    Term.Insts.CoreCmpPartialEqTerm.eq left right ⦃ answer => answer = true ↔ left = right ⦄ := by
  unfold Term.Insts.CoreCmpPartialEqTerm.eq
  apply spec_bind (extracted_phase_equality left.phase right.phase)
  intro same exactPhase
  by_cases matched : same = true
  · rw [ite_eq_left matched]
    apply spec_mono (extracted_coefficient_equality left.coefficient right.coefficient)
    intro answer exactCoefficient
    have phases := exactPhase.mp matched
    rw [exactCoefficient]
    cases left
    cases right
    dsimp only at phases
    simp [phases]
  · rw [ite_eq_right matched, spec_ok]
    have unequal : left ≠ right := fun equal => matched (exactPhase.mpr (congrArg Term.phase equal))
    simp [unequal]

private theorem extracted_support_equality (left right : List Term) (sameSize : left.length = right.length) :
    (left.zip right).allM (fun pair => Term.Insts.CoreCmpPartialEqTerm.eq pair.1 pair.2) ⦃
      answer => answer = true ↔ left = right ⦄ := by
  induction left generalizing right with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp sameSize.symm
    subst right
    exact (spec_ok _).mpr (by simp)
  | cons head tail ih =>
    cases right with
    | nil => simp at sameSize
    | cons first rest =>
      rw [List.zip_cons_cons, List.allM_cons]
      apply spec_bind (extracted_term_equality head first)
      intro same exactHead
      by_cases matched : same = true
      · rw [ite_eq_left matched]
        have tails : tail.length = rest.length := Nat.succ.inj sameSize
        apply spec_mono (ih rest tails)
        intro answer exactTail
        simp [exactTail, exactHead.mp matched]
      · rw [ite_eq_right matched]
        have unequal : head ≠ first := fun equal => matched (exactHead.mpr equal)
        exact (spec_ok _).mpr (by simp [unequal])

/-- Executed Rust equality decides structural equality of the complete extracted vectors. -/
theorem extracted_scalar_equality (left right : SparseScalar) :
    SparseScalar.Insts.CoreCmpPartialEqSparseScalar.eq left right ⦃
      answer => answer = true ↔ left = right ⦄ := by
  unfold SparseScalar.Insts.CoreCmpPartialEqSparseScalar.eq alloc.vec.partial_eq.PartialEqVec.eq
  by_cases sameSize : left.length = right.length
  · rw [ite_eq_left sameSize]
    apply spec_mono (extracted_support_equality left.val right.val sameSize)
    intro answer same
    exact same.trans (Vec.eq_iff left right).symm
  · rw [ite_eq_right sameSize, spec_ok]
    have unequal : left ≠ right := fun equal => sameSize (congrArg Vec.length equal)
    simp [unequal]

/-- On the executable profile Rust equality is exactly equality of the corresponding Lean scalars. -/
theorem extracted_executable_equality (left right : ExecutableRust) :
    SparseScalar.Insts.CoreCmpPartialEqSparseScalar.eq left.val right.val ⦃
      answer => answer = true ↔ toKernelScalar left = toKernelScalar right ⦄ := by
  apply spec_mono (extracted_scalar_equality left.val right.val)
  intro answer exactRust
  rw [executable_equality_iff, exactRust]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

#print axioms extracted_scalar_equality
#print axioms extracted_executable_equality
#print axioms toKernelScalar_toRustScalar
#print axioms toRustScalar_toKernelScalar
#print axioms executable_equality_iff
#print axioms executable_output_iff
#print axioms executable_profile_limits
#print axioms extracted_model_phase_valid
#print axioms extracted_model_phase_order
#print axioms toKernelSupport_toRustSupport
#print axioms mapped_rust_support_injective
#print axioms toRustSupport_of_mapped
#print axioms toKernelTerm_toRustTerm
#print axioms toKernelTerm_injective
#print axioms toRustTerm_toKernelTerm

end RInfScalarResearch
