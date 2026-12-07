/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.OrderedCircuit

namespace QPTLTests
open QPTL.OrderedCircuit
open scoped Matrix Kronecker

example : denote (.seq .h .h) = denote (.identity .bit) := hadamard_squared

example :
    denote (.seq (.tensor .h (.identity .unit)) (.tensor .h (.identity .unit))) =
      denote (.tensor (.identity .bit) (.seq (.identity .unit) (.identity .unit))) := by
  rw [← tensor_seq, denote_tensor, hadamard_squared, ← denote_tensor]

-- X; Z; X; Z has an exact negative sign at (0,0).
example : denote (.seq (.seq .x .z) (.seq .x .z)) ≠ denote (.identity .bit) := by
  intro equal
  have entry := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) equal
  have normalized : (((!![1, 0; 0, -1] * !![0, 1; 1, 0]) *
    (!![1, 0; 0, -1] * !![0, 1; 1, 0])) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := entry
  have zx : (!![1, 0; 0, -1] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, 1; -1, 0] := by
    rw [Matrix.mul_fin_two]
    norm_num
  rw [zx, Matrix.mul_fin_two] at normalized
  norm_num [Matrix.one_apply] at normalized

-- The output coordinate (1,0) distinguishes operations on the two axes.
example : denote (.tensor .x (.identity .bit)) ≠ denote (.tensor (.identity .bit) .x) := by
  intro equal
  have entry := congrArg
    (fun m : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => m (1, 0) (0, 0)) equal
  change ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)) (1, 0) (0, 0) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (1, 0) (0, 0) at entry
  norm_num [Matrix.kronecker_apply, Matrix.one_apply] at entry

end QPTLTests
