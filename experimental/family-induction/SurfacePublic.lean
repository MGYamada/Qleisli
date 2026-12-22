import SurfaceTime

/-! The public instrument sums every private ancilla outcome with its
original weight. A closed artifact is interpreted only through its raw
gate list, round count and the fixed carry rule of this experiment.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind QleisliKernel.Semantics.Raw

variable {E K : Type} [Field K]

def contribution (s : Syndrome) (flag : Bool) (c : Carry E K) : Matrix E K :=
  if s = c.last ∧ flag = c.consistent then c.data else zeroMatrix

def instrument (checks : List (List Pulse)) (r : Nat) (ρ : Matrix E K)
    (s : Syndrome) (flag : Bool) : Matrix E K :=
  fun x y => sumHistories r (fun h => contribution s flag (run checks ρ h r) x y)

theorem zero_rounds (checks : List (List Pulse)) (ρ : Matrix E K) (s : Syndrome) (flag : Bool) :
    instrument checks 0 ρ s flag =
      if s = zeros 8 ∧ flag = true then ρ else zeroMatrix := rfl

variable [IsCharP K 0]

theorem private_branch (k : Nat) (ρ : Matrix E K) (h : History) (s : Syndrome) (flag : Bool) :
    contribution s flag (run (order.map localGates) ρ h (k+1)) =
      if flag then if agrees (k+1) h s then Phi s ρ else zeroMatrix else zeroMatrix := by
  have inv := run_invariant ρ h (k+1)
  rw [Invariant] at inv
  obtain ⟨last, consistent, data⟩ := inv
  by_cases same : agrees (k+1) h s = true
  · have all := (agrees_iff _ _ _).mp same
    have first := all 0 (Nat.zero_lt_succ _)
    have final := all k (Nat.lt_succ_self _)
    cases flag <;> simp [contribution, last, consistent, data, first, final, same]
  · cases ok : agrees (k+1) h (h 0) with
    | false => simp [contribution, data, ok, same]
    | true =>
      have miss : s ≠ h k := by
        intro equal
        have final := (agrees_iff _ _ _).mp ok k (Nat.lt_succ_self _)
        exact same (by rw [equal, final]; exact ok)
      simp [contribution, last, miss, same]

/-- No histories are deleted by hand. The indicator of a constant
history is summed over all 256 choices at each of the k+1 rounds. -/
theorem positive_rounds (k : Nat) (ρ : Matrix E K) (s : Syndrome) (flag : Bool) :
    instrument (order.map localGates) (k+1) ρ s flag =
      if flag then Phi s ρ else zeroMatrix := by
  funext x y
  simp only [instrument, private_branch]
  cases flag
  · exact sumHistories_zero (k+1)
  · change sumHistories (k+1)
      (fun h => (if agrees (k+1) h s then Phi s ρ else zeroMatrix) x y) = Phi s ρ x y
    refine Eq.trans ?_ (sumHistories_constant (k+1) s (Phi s ρ x y))
    congr 1
    funext h
    split <;> rfl

/-- One static loop in the fragment with the fixed initialization and
consistency update above. The body representation is independent of r. -/
structure Artifact where
  effect : Effect
  rounds : Nat
  checks : List Check
  deriving DecidableEq

def surface_code_d3 (r : Nat) : Artifact :=
  ⟨.observe, r, rawChecks⟩

/-- Only interpret this checked fragment. A syntactically decodable gate
list could still leave a nonzero second coefficient at readout. Binding
precedes the gate interpreter and grants no production kernel handle. -/
def interpret (a : Artifact) (ρ : Matrix E K) :
    Option (Syndrome → Bool → Matrix E K) :=
  if IsInstance a surface_code_d3 a.rounds then
    (decode a.checks).map (fun gates => instrument gates a.rounds ρ)
  else none

omit [IsCharP K 0] in
theorem unbound {a : Artifact} (ρ : Matrix E K)
    (mismatch : ¬ IsInstance a surface_code_d3 a.rounds) : interpret a ρ = none := by
  rw [interpret, ite_eq_right mismatch]

def expected (r : Nat) (ρ : Matrix E K) (s : Syndrome) (flag : Bool) : Matrix E K :=
  match r with
  | 0 => if s = zeros 8 ∧ flag = true then ρ else zeroMatrix
  | _ + 1 => if flag then Phi s ρ else zeroMatrix

theorem public_instrument (r : Nat) (ρ : Matrix E K) :
    interpret (surface_code_d3 r) ρ = some (expected r ρ) := by
  simp only [interpret, IsInstance, surface_code_d3, ↓reduceIte, decode_round, Option.map_some]
  congr 1
  funext s flag
  cases r with
  | zero => exact zero_rounds _ _ _ _
  | succ k => exact positive_rounds k ρ s flag

theorem instance_instrument {a : Artifact} {r : Nat} (ρ : Matrix E K)
    (instanceOf : IsInstance a surface_code_d3 r) :
    interpret a ρ = some (expected r ρ) :=
  instanceOf.transfer (fun n p => interpret p ρ = some (expected n ρ))
    (fun n => public_instrument n ρ)

end FamilyInduction.Surface
