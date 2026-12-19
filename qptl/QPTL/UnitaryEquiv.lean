/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.OrderedCircuit

/-! A bounded normalizer for ordered finite operator equations. No quotient by phase. -/

namespace QPTL.OrderedCircuit
open scoped Matrix Kronecker

theorem hh : denote .h * denote .h = 1 := hadamard_squared

theorem xx : denote .x * denote .x = 1 := by
  change !![0, 1; 1, 0] * !![0, 1; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem zz : denote .z * denote .z = 1 := by
  change !![1, 0; 0, -1] * !![1, 0; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

/-- Retain the signs in the exact change of basis. -/
theorem hx : denote .h * denote .x = denote .z * denote .h := by
  change !![hadamardEntry, hadamardEntry; hadamardEntry, -hadamardEntry] *
    !![0, 1; 1, 0] = (!![1, 0; 0, -1] *
    !![hadamardEntry, hadamardEntry; hadamardEntry, -hadamardEntry] : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num

theorem hz : denote .h * denote .z = denote .x * denote .h := by
  rw [← Matrix.one_mul (denote .x * denote .h), ← hh, Matrix.mul_assoc,
    ← Matrix.mul_assoc (denote .h) (denote .x), hx, Matrix.mul_assoc (denote .z),
    hh, Matrix.mul_one]

/-- Expose the basis index to the simplifier, including for nested products. -/
noncomputable def compose {b : Basis} (x y : Matrix b.Label b.Label ℂ) := x * y

noncomputable def parallel {a b : Basis} (x : Matrix a.Label a.Label ℂ)
    (y : Matrix b.Label b.Label ℂ) : Matrix (a.pair b).Label (a.pair b).Label ℂ := x ⊗ₖ y

theorem seq_eq {b : Basis} (lhs y : Circuit b) :
    denote (.seq lhs y) = compose (denote y) (denote lhs) := rfl

theorem tensor_eq {a b : Basis} (lhs : Circuit a) (y : Circuit b) :
    denote (.tensor lhs y) = parallel (denote lhs) (denote y) := rfl

theorem assoc {b : Basis} (x y z : Matrix b.Label b.Label ℂ) :
    compose (compose x y) z = compose x (compose y z) := Matrix.mul_assoc x y z

theorem parallel_mul {a b : Basis} (x y : Matrix a.Label a.Label ℂ)
    (u v : Matrix b.Label b.Label ℂ) :
    compose (parallel x u) (parallel y v) = parallel (compose x y) (compose u v) := by
  unfold compose parallel
  rw [Matrix.mul_kronecker_mul]

theorem parallel_id (a b : Basis) :
    parallel (denote (.identity a)) (denote (.identity b)) =
    denote (.identity (.pair a b)) := Matrix.one_kronecker_one

theorem left_id {b : Basis} (x : Matrix b.Label b.Label ℂ) :
    compose (denote (.identity b)) x = x := Matrix.one_mul x

theorem right_id {b : Basis} (x : Matrix b.Label b.Label ℂ) :
    compose x (denote (.identity b)) = x := Matrix.mul_one x

theorem h2 : compose (denote .h) (denote .h) = denote (.identity .bit) := hh
theorem x2 : compose (denote .x) (denote .x) = denote (.identity .bit) := xx
theorem z2 : compose (denote .z) (denote .z) = denote (.identity .bit) := zz
theorem h_x : compose (denote .h) (denote .x) = compose (denote .z) (denote .h) := hx
theorem h_z : compose (denote .h) (denote .z) = compose (denote .x) (denote .h) := hz

/-- The sign from exchanging X and Z remains part of the normal form. -/
noncomputable def negative {b : Basis} (m : Matrix b.Label b.Label ℂ) := -m

theorem z_x : compose (denote .z) (denote .x) =
    negative (compose (denote .x) (denote .z)) := by
  change !![1, 0; 0, -1] * !![0, 1; 1, 0] =
    -(!![0, 1; 1, 0] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem negative_twice {b : Basis} (m : Matrix b.Label b.Label ℂ) :
    negative (negative m) = m := neg_neg m

theorem left_negative {b : Basis} (m n : Matrix b.Label b.Label ℂ) :
    compose (negative m) n = negative (compose m n) := neg_mul m n

theorem right_negative {b : Basis} (m n : Matrix b.Label b.Label ℂ) :
    compose m (negative n) = negative (compose m n) := mul_neg m n

theorem parallel_negative_left {a b : Basis} (m : Matrix a.Label a.Label ℂ)
    (n : Matrix b.Label b.Label ℂ) :
    parallel (negative m) n = negative (parallel m n) := by
  ext i j
  exact neg_mul (m i.1 j.1) (n i.2 j.2)

theorem parallel_negative_right {a b : Basis} (m : Matrix a.Label a.Label ℂ)
    (n : Matrix b.Label b.Label ℂ) :
    parallel m (negative n) = negative (parallel m n) := by
  ext i j
  exact mul_neg (m i.1 j.1) (n i.2 j.2)

theorem tail_rule {lhs y : Circuit .bit} {z : Matrix Basis.bit.Label Basis.bit.Label ℂ}
    (p : compose (denote lhs) (denote y) = z) (t : Matrix Basis.bit.Label Basis.bit.Label ℂ) :
    compose (denote lhs) (compose (denote y) t) = compose z t := by rw [← assoc, p]

theorem equation {b : Basis} {a c : Circuit b} (proof : denote a = denote c) :
    denote a = denote c := proof

/-- Normalize an ordered circuit equation using a fixed set of proved rules. -/
macro "unitary_equiv" "(" n:num ")" : tactic => do
  if n.getNat > 4096 then Lean.Macro.throwError "unitary_equiv: step limit exceeds 4096"
  `(tactic| (apply QPTL.OrderedCircuit.equation
             solve
             | simp (config := { maxSteps := $n }) only [
                 seq_eq, tensor_eq, parallel_mul, parallel_id, left_id, right_id, assoc,
                 h2, x2, z2, h_x, h_z, tail_rule h2, tail_rule x2, tail_rule z2,
                 tail_rule h_x, tail_rule h_z, z_x, tail_rule z_x, negative_twice,
                 left_negative, right_negative, parallel_negative_left, parallel_negative_right]))

macro "unitary_equiv" : tactic => `(tactic| unitary_equiv (4096))

/-- One ordered, fixed identity block per successor. No enumeration of Nat. -/
theorem repeat_identity {b : Basis} {block : Circuit b}
    {U : Nat → Matrix b.Label b.Label ℂ}
    (base : U 0 = 1)
    (step : ∀ n, U (n + 1) = denote block * U n)
    (cancel : denote block = denote (.identity b)) :
    ∀ n, U n = 1 := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [step, ih, Matrix.mul_one]
    exact cancel

/-- Check the two supplied premises and normalize the fixed block once. -/
macro "unitary_equiv_family" base:ident step:ident : tactic =>
  `(tactic| (refine QPTL.OrderedCircuit.repeat_identity $base $step ?_
             unitary_equiv))

theorem hadamard_family (U : Nat → Matrix Basis.bit.Label Basis.bit.Label ℂ)
    (base : U 0 = 1)
    (step : ∀ n, U (n + 1) = (denote .h * denote .h) * U n) :
    ∀ n, U n = 1 := by
  have recurrence : ∀ n, U (n + 1) = denote (.seq .h .h) * U n := step
  unitary_equiv_family base recurrence

end QPTL.OrderedCircuit
