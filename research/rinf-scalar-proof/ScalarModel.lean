import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

namespace RInfScalarModel

open QleisliKernel.RInfScalar (Scalar)

-- These are the Rust term fields before imposing machine word and vector capacities.
structure Phase where
  numerator : Nat
  exponent : Nat

structure Coefficient where
  numerator : Int
  exponent : Nat

structure Term where
  phase : Phase
  coefficient : Coefficient

def Phase.Canonical (phase : Phase) : Prop :=
  if phase.numerator = 0 then phase.exponent = 0
  else phase.numerator % 2 = 1 ∧ phase.numerator < 2 ^ (phase.exponent - 1)

def Coefficient.Canonical (coefficient : Coefficient) : Prop :=
  coefficient.numerator ≠ 0 ∧ (coefficient.exponent = 0 ∨ coefficient.numerator % 2 ≠ 0)

def Term.Canonical (term : Term) : Prop :=
  term.phase.Canonical ∧ term.coefficient.Canonical

def Phase.Precedes (left right : Phase) : Prop :=
  left.numerator * 2 ^ right.exponent < right.numerator * 2 ^ left.exponent

/-- Canonicality follows the Rust storage invariants with exact integer fields. -/
def CanonicalSupport (terms : List Term) : Prop :=
  (∀ term ∈ terms, term.Canonical) ∧ terms.Pairwise (fun left right => left.phase.Precedes right.phase)

abbrev CanonicalRust := {terms : List Term // CanonicalSupport terms}
abbrev CanonicalLean := {scalar : Scalar // scalar.Canonical}

def toKernelTerm (term : Term) : QleisliKernel.RInfScalar.Term :=
  ⟨⟨term.phase.numerator, term.phase.exponent⟩, ⟨term.coefficient.numerator, term.coefficient.exponent⟩⟩

def fromKernelTerm (term : QleisliKernel.RInfScalar.Term) : Term :=
  ⟨⟨term.phase.numerator, term.phase.exponent⟩, ⟨term.coefficient.numerator, term.coefficient.exponent⟩⟩

@[simp] theorem term_toKernel_fromKernel (term : QleisliKernel.RInfScalar.Term) :
    toKernelTerm (fromKernelTerm term) = term := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := term
  rfl

@[simp] theorem term_fromKernel_toKernel (term : Term) :
    fromKernelTerm (toKernelTerm term) = term := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := term
  rfl

@[simp] theorem term_valid_iff (term : Term) :
    ((toKernelTerm term).phase.valid = true ∧ (toKernelTerm term).coefficient.valid = true) ↔
      term.Canonical := by
  have phase : (toKernelTerm term).phase.valid = true ↔ term.phase.Canonical :=
    QleisliKernel.RInfScalar.Phase.valid_iff _
  have coefficient : (toKernelTerm term).coefficient.valid = true ↔ term.coefficient.Canonical := by
    simp [Coefficient.Canonical, toKernelTerm, QleisliKernel.RInfScalar.Coefficient.valid]
  exact and_congr phase coefficient

@[simp] theorem phase_order_iff (left right : Term) :
    QleisliKernel.RInfScalar.phaseOrder (toKernelTerm left).phase (toKernelTerm right).phase = .lt ↔
      left.phase.Precedes right.phase := by
  rw [QleisliKernel.RInfScalar.phase_order_exact, Nat.compare_eq_lt]
  rfl

private theorem canonical_support_iff (terms : List Term) :
    ((∀ term ∈ terms.map toKernelTerm, term.phase.valid = true ∧ term.coefficient.valid = true) ∧
      (terms.map toKernelTerm).Pairwise (fun left right =>
        QleisliKernel.RInfScalar.phaseOrder left.phase right.phase = .lt)) ↔ CanonicalSupport terms := by
  unfold CanonicalSupport
  rw [List.pairwise_map]
  simp only [phase_order_iff]
  constructor
  · rintro ⟨valid, ordered⟩
    exact ⟨fun term member => (term_valid_iff term).mp
      (valid _ (List.mem_map.mpr ⟨term, member, rfl⟩)), ordered⟩
  · rintro ⟨valid, ordered⟩
    refine ⟨?_, ordered⟩
    intro term member
    obtain ⟨original, inModel, rfl⟩ := List.mem_map.mp member
    exact (term_valid_iff original).mpr (valid original inModel)

private theorem realization (model : CanonicalRust) :
    ∃ scalar : Scalar, scalar.terms = model.val.map toKernelTerm ∧ scalar.Canonical := by
  have facts := (canonical_support_iff model.val).mpr model.property
  exact Scalar.exists_canonical_terms _ facts.1 facts.2

/-- Interpret any canonical abstract Rust support as the actual production Lean scalar. -/
noncomputable def toKernel (model : CanonicalRust) : CanonicalLean :=
  ⟨Classical.choose (realization model), (Classical.choose_spec (realization model)).2⟩

@[simp] theorem toKernel_terms (model : CanonicalRust) :
    (toKernel model).val.terms = model.val.map toKernelTerm :=
  (Classical.choose_spec (realization model)).1

/-- Recover the exact mathematical Rust fields from a production Lean scalar. -/
def fromKernel (scalar : CanonicalLean) : CanonicalRust := by
  refine ⟨scalar.val.terms.map fromKernelTerm, (canonical_support_iff _).mp ?_⟩
  have same : (scalar.val.terms.map fromKernelTerm).map toKernelTerm = scalar.val.terms := by
    simp [List.map_map, Function.comp_def]
  rw [same]
  exact ⟨scalar.property.validTerms, scalar.property.increasing⟩

@[simp] theorem fromKernel_terms (scalar : CanonicalLean) :
    (fromKernel scalar).val = scalar.val.terms.map fromKernelTerm := rfl

/-- The inverse recovers every original canonical Rust support. -/
@[simp] theorem fromKernel_toKernel (model : CanonicalRust) :
    fromKernel (toKernel model) = model := by
  apply Subtype.ext
  simp [List.map_map, Function.comp_def]

/-- The forward map recovers every original canonical production Lean scalar. -/
@[simp] theorem toKernel_fromKernel (scalar : CanonicalLean) :
    toKernel (fromKernel scalar) = scalar := by
  apply Subtype.ext
  apply Scalar.eq_of_terms_eq
  simp [List.map_map, Function.comp_def]

/-- The total maps preserve and reflect exact canonical equality. -/
theorem canonical_equality_iff (left right : CanonicalRust) :
    toKernel left = toKernel right ↔ left = right := by
  constructor
  · intro same
    simpa only [fromKernel_toKernel] using congrArg fromKernel same
  · exact congrArg toKernel

#print axioms fromKernel_toKernel
#print axioms toKernel_fromKernel
#print axioms canonical_equality_iff

end RInfScalarModel
