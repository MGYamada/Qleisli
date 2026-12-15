/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL
import QPTLTests.Coherence
import QPTLTests.OrderedCircuit
import QPTLTests.UnitaryEquiv
import Mathlib.Tactic.NormNum

namespace QPTLTests
open CategoryTheory MonoidalCategory QPTL
open scoped QPTL Matrix

section SparsePhaseShift
open QPTL.DyadicCyclotomic

-- A sum strictly below the half turn keeps its sign.
example : halfTurnSign 2 ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := rfl

-- A sum exactly at the half turn wraps to the zero key and changes sign.
example : halfTurnSign 2 ⟨1, by decide⟩ ⟨3, by decide⟩ = -1 := rfl
example : ((⟨1, by decide⟩ : Fin (2 ^ 2)) + ⟨3, by decide⟩).val = 0 := rfl

end SparsePhaseShift

section UnitPhase
open QPTL.RInfScalar QPTL.DyadicCyclotomic

example : unitPhaseTest zero = false := rfl
example : unitPhaseTest one = true := rfl

private def reflectedPhase : Scalar :=
  ofTerms [⟨⟨2 ^ 65 - 1, 66⟩, ⟨-1, 0⟩⟩] (by decide) (by simp)

example : unitPhaseTest reflectedPhase = true := rfl

example : scalarEvaluation reflectedPhase * star (scalarEvaluation reflectedPhase) = 1 :=
  (unitPhaseTest_iff reflectedPhase (ofTerms_canonical _ _ _)).mp rfl

private def halfScalar : Scalar := ofTerms [⟨⟨0, 0⟩, ⟨1, 1⟩⟩] (by decide) (by simp)

example : unitPhaseTest halfScalar = false := rfl

example : scalarEvaluation halfScalar ∈ coefficientToComplex.range :=
  (zeroPhases_iff_mem_dyadics halfScalar (ofTerms_canonical _ _ _)).mp rfl

example : scalarEvaluation reflectedPhase ∉ coefficientToComplex.range := by
  intro member
  have accepted := (zeroPhases_iff_mem_dyadics reflectedPhase (ofTerms_canonical _ _ _)).mpr member
  change false = true at accepted
  contradiction

private def sumScalar : Scalar :=
  ofTerms [⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨1, 0⟩⟩] (by decide) (by decide)

example : unitPhaseTest sumScalar = false := rfl

end UnitPhase

section Abstract
variable {C : Type*} [Category C] [DaggerCategory C] {X Y Z : C}

example (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ≫ g)† := by qptl

example (f : X ⟶ Y) (_hf : IsIsometry f) (hu : IsUnitary f) : IsUnitary f := by
  fail_if_success (clear hu; qptl)
  exact hu

example (f : X ⟶ Y) (g : Y ⟶ Z) : ((f ≫ g)†)† = f ≫ g := by qptl

variable [MonoidalCategory C] [DaggerMonoidalCategory C]

example (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsIsometry f) (hg : IsUnitary g) (R : C) :
    IsIsometry ((f ≫ g) ⊗ₘ 𝟙 R) := by qptl

/-- A joint state may be entangled with the untouched register. -/
example {A B P Q S R : C} {f : A ⟶ B} {i : A ⟶ P} {o : B ⟶ Q} {g : P ⟶ Q}
    (sq : CommSq f i o g) (joint : S ⟶ A ⊗ R) :
    joint ≫ ((f ⊗ₘ 𝟙 R) ≫ (o ⊗ₘ 𝟙 R)) = joint ≫ ((i ⊗ₘ 𝟙 R) ≫ (g ⊗ₘ 𝟙 R)) := by
  have idSquare : CommSq (𝟙 R) (𝟙 R) (𝟙 R) (𝟙 R) := ⟨rfl⟩
  exact congrArg (joint ≫ ·) (tensor_square sq idSquare).w

/-- Clean conjugation retains the exact encoding when tensored with an
untouched reference, including on arbitrary joint inputs. -/
example {A P S R : C} {logical : A ⟶ A} {encode : A ⟶ P}
    {compute body : P ⟶ P} (unitary : IsUnitary compute)
    (useSquare : CommSq logical (encode ≫ compute) (encode ≫ compute) body)
    (joint : S ⟶ A ⊗ R) :
    joint ≫ ((logical ⊗ₘ 𝟙 R) ≫ (encode ⊗ₘ 𝟙 R)) =
      joint ≫ ((encode ⊗ₘ 𝟙 R) ≫ ((compute ≫ body ≫ compute†) ⊗ₘ 𝟙 R)) := by
  have clean := conjugate_square useSquare unitary
  have reference : CommSq (𝟙 R) (𝟙 R) (𝟙 R) (𝟙 R) := ⟨rfl⟩
  exact congrArg (joint ≫ ·) (tensor_square clean reference).w
/-- A checked reverse recovers the input encoding on the forward image,
including an arbitrary reference. -/
example {A B P Q S R : C} {logical : A ⟶ B}
    {i : A ⟶ P} {o : B ⟶ Q} {physical : P ⟶ Q}
    (square : CommSq logical i o physical) (unitary : IsUnitary physical)
    (input : S ⟶ A ⊗ R) :
    input ≫ (((logical ≫ o) ⊗ₘ 𝟙 R) ≫ (physical† ⊗ₘ 𝟙 R)) =
      input ≫ (i ⊗ₘ 𝟙 R) :=
  dilation_recover_reference square unitary input

end Abstract

section Concrete
open QPTL.FiniteMatrix

open scoped Kronecker

-- Tensor with a spectator and swap the two axes. The determinant is unchanged
-- by the layout and retains the square from the two-dimensional spectator.
example (gate : Matrix Bool Bool ℂ) :
    (Matrix.reindex (Equiv.prodComm Bool Bool) (Equiv.prodComm Bool Bool)
      (gate ⊗ₖ (1 : Matrix Bool Bool ℂ))).det = gate.det ^ 2 := by
  simpa using det_embedded gate (Equiv.prodComm Bool Bool)

-- A requested determinant of -1 is excluded by a determinant-one gate set.
example (steps : List (Matrix Unit Unit ℂ))
    (generators : ∀ gate ∈ steps, gate.det = 1) :
    steps.prod ≠ (-1 : Matrix Unit Unit ℂ) := by
  have product {a b : ℂ} (first : a = 1) (second : b = 1) : a * b = 1 := by
    rw [first, second, mul_one]
  refine exact_same_wire_obstruction (allowed := fun z : ℂ => z = (1 : ℂ))
    rfl product steps generators ?_
  rw [Matrix.det_unique]
  norm_num

-- A global minus sign on identity becomes a relative sign under control.
example : controlled (-(1 : Matrix Unit Unit ℂ)) ≠ controlled (1 : Matrix Unit Unit ℂ) := by
  simpa using controlled_phase_ne (1 : Matrix Unit Unit ℂ)
    (phase := -1) (by norm_num) (row := ()) (col := ()) (by simp)

/-- The normalized first basis vector as a rectangular matrix. -/
private noncomputable def prepare : basis Unit ⟶ basis Bool :=
  ofMatrix (fun b _ => if b then 0 else 1)

private theorem prepare_entry (b : Bool) (u : Unit) :
    matrix prepare b u = if b then 0 else 1 := rfl

example : IsIsometry prepare := by
  apply (isometry_iff _).2
  ext i j
  cases i
  cases j
  simp [prepare_entry, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single false]
  · simp
  · intro b _ hb
    cases b <;> simp_all
  · simp

example : ¬ IsUnitary prepare := by
  intro h
  have entry := congrArg (fun m : Matrix Bool Bool ℂ => m true true) ((unitary_iff _).mp h).2
  simp [prepare_entry, Matrix.mul_apply, Matrix.conjTranspose_apply] at entry

private def signed : Bool → Matrix Unit Unit ℂ := fun b _ _ => if b then -1 else 1

example :
    (Matrix.blockDiagonal' signed)ᴴ * Matrix.blockDiagonal' signed = 1 ∧
      Matrix.blockDiagonal' signed * (Matrix.blockDiagonal' signed)ᴴ = 1 := by
  apply directSum_unitary
  intro label
  cases label <;> constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [signed, Matrix.mul_apply, Matrix.conjTranspose_apply]

private def physicalSign : Bool → Matrix Bool Bool ℂ := fun b => if b then -1 else 1
private def encodeFirst : Bool → Matrix Bool Unit ℂ := fun _ row _ => if row then 0 else 1

example :
    Matrix.blockDiagonal' physicalSign * Matrix.blockDiagonal' encodeFirst =
      Matrix.blockDiagonal' encodeFirst * Matrix.blockDiagonal' signed := by
  apply directSum_intertwines
  have positive : signed false = 1 := by ext i j; cases i; cases j; simp [signed]
  have negative : signed true = -1 := by ext i j; cases i; cases j; simp [signed]
  intro label
  cases label <;> simp [physicalSign, positive, negative]

/-- The sign applies to each reference column, including joint inputs. -/
example {R : Type*} (joint : (Σ _ : Bool, Unit) → R → ℂ) (reference : R) :
    (Matrix.blockDiagonal' signed *ᵥ (fun input => joint input reference)) ⟨true, ()⟩ =
      -joint ⟨true, ()⟩ reference := by
  rw [directSum_action]
  simp [signed, Matrix.mulVec, dotProduct]

/-- The minus on just one coherent summand changes the operator. -/
example : Matrix.blockDiagonal' signed ≠ 1 := by
  intro same
  have entry := congrArg (fun m : Matrix (Σ _ : Bool, Unit) (Σ _ : Bool, Unit) ℂ =>
    m ⟨true, ()⟩ ⟨true, ()⟩) same
  norm_num [signed, Matrix.one_apply] at entry
end Concrete

section SparseSupport
open QPTL.DyadicCyclotomic QPTL.RInfScalar

example (level : Nat) : scalarEvaluation zero ∈ (complexEvaluation level).range :=
  (fitsLevel_iff_mem zero level zero_canonical).mp rfl

private def dyadicTerms : List Term := [⟨⟨0, 0⟩, ⟨-3, 2⟩⟩]

private def dyadicScalar : Scalar := ofTerms dyadicTerms (by decide) (by simp [dyadicTerms])

example : scalarEvaluation dyadicScalar ∈ (complexEvaluation 0).range :=
  (fitsLevel_iff_mem dyadicScalar 0 (ofTerms_canonical _ _ _)).mp rfl

private def wideTerms : List Term := [⟨⟨2 ^ 65 - 1, 66⟩, ⟨-1, 0⟩⟩]

private def wideScalar : Scalar := ofTerms wideTerms (by decide) (by simp [wideTerms])

example : scalarEvaluation wideScalar ∈ (complexEvaluation 65).range :=
  (fitsLevel_iff_mem wideScalar 65 (ofTerms_canonical _ _ _)).mp rfl

example : scalarEvaluation wideScalar ∉ (complexEvaluation 64).range := by
  intro member
  have fits := (fitsLevel_iff_mem wideScalar 64 (ofTerms_canonical _ _ _)).mpr member
  have refused : fitsLevel wideScalar 64 = false := rfl
  simp [refused] at fits

-- Opposite higher-level contributions cancel to the canonical dyadic scalar.
example : scalarEvaluation wideScalar + scalarEvaluation dyadicScalar -
    scalarEvaluation wideScalar ∈ (complexEvaluation 0).range := by
  have canonical := ofTerms_canonical dyadicTerms (by decide) (by simp [dyadicTerms])
  simpa only [add_comm (scalarEvaluation wideScalar), add_sub_cancel_right] using
    ((fitsLevel_iff_mem dyadicScalar 0 canonical).mp rfl)

end SparseSupport

#print axioms QPTL.isometry_of_square
#print axioms QPTL.uncompute_square
#print axioms QPTL.conjugate_square
#print axioms QPTL.tensor_square
#print axioms QPTL.FiniteMatrix.directSum_isometry
#print axioms QPTL.FiniteMatrix.directSum_unitary
#print axioms QPTL.FiniteMatrix.directSum_action
#print axioms QPTL.FiniteMatrix.directSum_intertwines
#print axioms QPTL.FiniteMatrix.directSum_intertwines_comp
end QPTLTests
