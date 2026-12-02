import Init.Omega

/-! Sparse exact coefficients for QPTL.
The marked block mirrors the production Lean coordinate definitions.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QPTL.RInfScalar

-- BEGIN QPTL RInfScalar mirror
structure Phase where
  numerator : Nat
  exponent : Nat
  deriving BEq, Repr

structure Coefficient where
  numerator : Int
  exponent : Nat
  deriving BEq, Repr

structure Term where
  phase : Phase
  coefficient : Coefficient
  deriving BEq, Repr

def phaseOrder (a b : Phase) : Ordering :=
  if a.numerator == 0 || b.numerator == 0 then compare a.numerator b.numerator
  else
    let left := (Int.ofNat a.numerator.log2) - a.exponent
    let right := (Int.ofNat b.numerator.log2) - b.exponent
    match compare left right with
    | .eq =>
      let exponent := max a.exponent b.exponent
      compare (a.numerator <<< (exponent - a.exponent)) (b.numerator <<< (exponent - b.exponent))
    | order => order

def Phase.valid (phase : Phase) : Bool :=
  if phase.numerator == 0 then phase.exponent == 0
  else phase.numerator % 2 == 1 && phase.numerator.log2 + 1 < phase.exponent

/-- The validation rule checks the exact open half-turn interval for nonzero keys. -/
theorem Phase.valid_iff (phase : Phase) :
    phase.valid = true ↔
      if phase.numerator = 0 then phase.exponent = 0
      else phase.numerator % 2 = 1 ∧ phase.numerator < 2 ^ (phase.exponent - 1) := by
  by_cases zero : phase.numerator = 0
  · simp [Phase.valid, zero]
  · have log : phase.numerator.log2 + 1 < phase.exponent ↔
        phase.numerator.log2 < phase.exponent - 1 := by omega
    simp [Phase.valid, zero, log, Nat.log2_lt zero]

private theorem Phase.valid_nonzero_exponent (phase : Phase) (valid : phase.valid = true)
    (nonzero : phase.numerator ≠ 0) : 2 ≤ phase.exponent := by
  have half := ((Phase.valid_iff phase).1 valid)
  simp only [nonzero, ite_false] at half
  have log := (Nat.log2_lt nonzero).2 half.2
  omega

/-- The numerator of a phase over the common denominator `2 ^ (level + 1)`. -/
def Phase.numeratorAtLevel (phase : Phase) (level : Nat) : Nat :=
  phase.numerator * 2 ^ (level + 1 - phase.exponent)

/-- Changing the denominator preserves the exact dyadic coordinate. -/
theorem Phase.numeratorAtLevel_value (phase : Phase) (level : Nat) (fits : phase.exponent ≤ level + 1) :
    phase.numeratorAtLevel level * 2 ^ phase.exponent = phase.numerator * 2 ^ (level + 1) := by
  rw [Phase.numeratorAtLevel, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel fits]

/-- Rescaling a canonical phase keeps its numerator strictly below the half turn. -/
theorem Phase.numeratorAtLevel_lt (phase : Phase) (level : Nat)
    (valid : phase.valid = true) (fits : phase.exponent ≤ level + 1) :
    phase.numeratorAtLevel level < 2 ^ level := by
  unfold Phase.numeratorAtLevel
  by_cases zero : phase.numerator = 0
  · simp [zero, Nat.two_pow_pos]
  have half := (Phase.valid_iff phase).1 valid
  simp only [zero, ite_false] at half
  have positive := Phase.valid_nonzero_exponent phase valid zero
  have indices : phase.exponent - 1 + (level + 1 - phase.exponent) = level := by omega
  calc
    _ < 2 ^ (phase.exponent - 1) * 2 ^ (level + 1 - phase.exponent) :=
      Nat.mul_lt_mul_of_pos_right half.2 (Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add, indices]

/-- Any finite set of canonical phases fits in a common finite-level basis. -/
theorem Phase.exists_common_level (phases : List Phase)
    (valid : ∀ phase ∈ phases, phase.valid = true) :
    ∃ level : Nat, ∀ phase ∈ phases,
      phase.exponent ≤ level + 1 ∧ phase.numeratorAtLevel level < 2 ^ level := by
  have bounded : ∃ level : Nat, ∀ phase ∈ phases, phase.exponent ≤ level + 1 := by
    clear valid
    induction phases with
    | nil => exact ⟨0, by simp⟩
    | cons head rest ih =>
      obtain ⟨tailLevel, tailBound⟩ := ih
      refine ⟨max head.exponent tailLevel, fun phase found => ?_⟩
      rcases List.mem_cons.mp found with equal | member
      · subst phase
        exact Nat.le_succ_of_le (Nat.le_max_left _ _)
      · exact Nat.le_trans (tailBound phase member) (Nat.succ_le_succ (Nat.le_max_right _ _))
  obtain ⟨level, fits⟩ := bounded
  exact ⟨level, fun phase member => ⟨fits phase member,
    Phase.numeratorAtLevel_lt phase level (valid phase member) (fits phase member)⟩⟩

def Coefficient.valid (coefficient : Coefficient) : Bool :=
  coefficient.numerator != 0 && (coefficient.exponent == 0 || coefficient.numerator % 2 != 0)

private def Phase.zero : Phase := ⟨0, 0⟩

structure Scalar where
  private mk ::
  terms : List Term
  deriving BEq, Repr

def zero : Scalar := ⟨[]⟩

private def phaseTerm (phase : Phase) (negative : Bool) : Scalar :=
  ⟨[⟨phase, ⟨if negative then -1 else 1, 0⟩⟩]⟩

def one : Scalar := phaseTerm .zero false

theorem one_terms : one.terms = [⟨⟨0, 0⟩, ⟨1, 0⟩⟩] := rfl
-- END QPTL RInfScalar mirror

/-- Construct a scalar from canonical terms in strictly increasing phase order. -/
def ofTerms (terms : List Term)
    (_canonical : terms.all (fun term => term.phase.valid && term.coefficient.valid) = true)
    (_ordered : terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt)) : Scalar :=
  ⟨terms⟩

theorem ofTerms_phase_valid (terms : List Term)
    (canonical : terms.all (fun term => term.phase.valid && term.coefficient.valid) = true)
    (ordered : terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt)) :
    ∀ term ∈ (ofTerms terms canonical ordered).terms, term.phase.valid = true := by
  intro term member
  have valid := List.all_eq_true.mp canonical term member
  simp only [Bool.and_eq_true] at valid
  exact valid.1

/-- Choose a common finite level for a sparse coefficient with canonical phases. -/
theorem Scalar.exists_common_level (scalar : Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) :
    ∃ level : Nat, ∀ term ∈ scalar.terms, term.phase.valid = true ∧ term.phase.exponent ≤ level + 1 := by
  have phasesValid : ∀ phase ∈ scalar.terms.map Term.phase, phase.valid = true := by
    intro phase member
    obtain ⟨term, found, rfl⟩ := List.mem_map.mp member
    exact valid term found
  obtain ⟨level, fits⟩ := Phase.exists_common_level (scalar.terms.map Term.phase) phasesValid
  exact ⟨level, fun term member => ⟨valid term member, (fits term.phase (List.mem_map_of_mem member)).1⟩⟩

end QPTL.RInfScalar
