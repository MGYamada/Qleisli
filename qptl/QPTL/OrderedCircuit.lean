/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.FiniteMatrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact column-action denotation for the first finite circuit profile.
Each tensor coordinate is a pair in written (low, high) order. -/

namespace QPTL.OrderedCircuit
open scoped Matrix Kronecker

inductive Basis where
  | unit
  | bit
  | pair (low high : Basis)

noncomputable abbrev Basis.Label : Basis → Type
  | .unit => Unit
  | .bit => Fin 2
  | .pair low high => low.Label × high.Label

noncomputable instance (basis : Basis) : DecidableEq basis.Label := by
  induction basis with
  | unit => exact inferInstanceAs (DecidableEq Unit)
  | bit => exact inferInstanceAs (DecidableEq (Fin 2))
  | pair low high lowEq highEq =>
    exact @instDecidableEqProd low.Label high.Label lowEq highEq

noncomputable instance (basis : Basis) : Fintype basis.Label := by
  induction basis with
  | unit => exact inferInstanceAs (Fintype Unit)
  | bit => exact inferInstanceAs (Fintype (Fin 2))
  | pair low high lowFinite highFinite =>
    exact @instFintypeProd low.Label high.Label lowFinite highFinite

inductive Circuit : Basis → Type where
  | identity (basis : Basis) : Circuit basis
  | h : Circuit .bit
  | x : Circuit .bit
  | z : Circuit .bit
  | seq {basis : Basis} (first second : Circuit basis) : Circuit basis
  | tensor {low high : Basis} (left : Circuit low) (right : Circuit high) :
      Circuit (.pair low high)

noncomputable def hadamardEntry : ℂ :=
  Complex.ofReal (Real.sqrt 2 / 2)

/-- Rows denote output coordinates and columns denote input coordinates. -/
noncomputable def denote {basis : Basis} : Circuit basis → Matrix basis.Label basis.Label ℂ
  | .identity _ => 1
  | .h => !![hadamardEntry, hadamardEntry; hadamardEntry, -hadamardEntry]
  | .x => !![0, 1; 1, 0]
  | .z => !![1, 0; 0, -1]
  | .seq first second => denote second * denote first
  | .tensor left right => denote left ⊗ₖ denote right

theorem denote_seq {basis : Basis} (first second : Circuit basis) :
    denote (.seq first second) = denote second * denote first := rfl

theorem denote_tensor {low high : Basis} (left : Circuit low) (right : Circuit high) :
    denote (.tensor left right) = denote left ⊗ₖ denote right := rfl

theorem seq_assoc {basis : Basis} (a b c : Circuit basis) :
    denote (.seq (.seq a b) c) = denote (.seq a (.seq b c)) := by
  simp only [denote_seq, Matrix.mul_assoc]

theorem tensor_seq {low high : Basis} (a b : Circuit low) (c d : Circuit high) :
    denote (.tensor (.seq a b) (.seq c d)) = denote (.seq (.tensor a c) (.tensor b d)) := by
  simp only [denote_tensor, denote_seq, Matrix.mul_kronecker_mul]

private theorem hadamardEntry_sq : hadamardEntry * hadamardEntry = (1 / 2 : ℂ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have scaled : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, hs]
    norm_num
  rw [hadamardEntry, ← Complex.ofReal_mul, scaled, Complex.ofReal_div]
  norm_num

theorem hadamard_squared : denote (.seq .h .h) = denote (.identity .bit) := by
  change !![hadamardEntry, hadamardEntry; hadamardEntry, -hadamardEntry] *
    !![hadamardEntry, hadamardEntry; hadamardEntry, -hadamardEntry] =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, hadamardEntry_sq]

end QPTL.OrderedCircuit
