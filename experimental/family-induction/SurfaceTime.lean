import FamilyInduction
import SurfaceHistory
import SurfaceSpace

/-! The source carry has only data, eight syndrome bits and one consistency
bit. Private outcomes index the proof and never enter the stored carry.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

structure Carry (E K : Type) where
  data : Matrix E K
  last : Syndrome
  consistent : Bool

variable {E K : Type}

def initial (ρ : Matrix E K) : Carry E K := ⟨ρ, zeros 8, true⟩

variable [Field K]

def step (checks : List (List Pulse)) (h : History) (k : Nat) (c : Carry E K) : Carry E K :=
  let t := h k
  let flag := if k = 0 then c.consistent else c.consistent && decide (c.last = t)
  ⟨measured checks (bits 8 t) c.data, t, flag⟩

def run (checks : List (List Pulse)) (ρ : Matrix E K) (h : History) (k : Nat) : Carry E K :=
  runSteps 0 (step checks h) (initial ρ) k

theorem run_fold (checks : List (List Pulse)) (ρ : Matrix E K) (h : History) (k : Nat) :
    runFold 0 k (initial ρ) (step checks h) = some (run checks ρ h k) := by
  simp [run, runFold]

theorem run_zero (checks : List (List Pulse)) (ρ : Matrix E K) (h : History) :
    run checks ρ h 0 = initial ρ := rfl

theorem run_next (checks : List (List Pulse)) (ρ : Matrix E K) (h : History) (k : Nat) :
    run checks ρ h (k+1) = step checks h k (run checks ρ h k) := by
  simp only [run, runSteps_succ, Nat.zero_add]

def Invariant (ρ : Matrix E K) (h : History) : Nat → Carry E K → Prop
  | 0, c => c = initial ρ
  | k + 1, c =>
    c.last = h k ∧
    c.consistent = agrees (k+1) h (h 0) ∧
    c.data = if agrees (k+1) h (h 0) then Phi (h 0) ρ else zeroMatrix

private theorem update_flag (h : History) (k : Nat) :
    (agrees (k+1) h (h 0) && decide (h k = h (k+1))) = agrees (k+2) h (h 0) := by
  rw [agrees_next (k+1)]
  cases old : agrees (k+1) h (h 0) with
  | false => rfl
  | true =>
    rw [(agrees_iff _ _ _).mp old k (Nat.lt_succ_self _)]
    simp [eq_comm]

variable [IsCharP K 0]

private theorem update_data (ρ : Matrix E K) (h : History) (k : Nat) :
    Phi (h (k+1)) (if agrees (k+1) h (h 0) then Phi (h 0) ρ else zeroMatrix) =
      if agrees (k+2) h (h 0) then Phi (h 0) ρ else zeroMatrix := by
  rw [agrees_next (k+1)]
  cases agrees (k+1) h (h 0)
  · exact Phi_zero _
  · simp [Phi_mul]

theorem invariant_step (ρ : Matrix E K) (h : History) (k : Nat) (c : Carry E K)
    (prev : Invariant ρ h k c) :
    Invariant ρ h (k+1) (step (order.map localGates) h k c) := by
  cases k with
  | zero =>
    rw [Invariant] at prev
    subst c
    simp [Invariant, step, initial, one_round, agrees]
  | succ k =>
    rw [Invariant] at prev ⊢
    obtain ⟨last, flag, data⟩ := prev
    simp only [step, Nat.succ_ne_zero, ↓reduceIte, last, flag, data, one_round]
    exact ⟨True.intro, update_flag h k, update_data ρ h k⟩

/-- One base and one universally quantified step for the actual static fold. -/
theorem run_invariant (ρ : Matrix E K) (h : History) (r : Nat) :
    Invariant ρ h r (run (order.map localGates) ρ h r) := by
  refine fold (a := 0) (b := r)
    (fun k => Invariant ρ h k (run (order.map localGates) ρ h k))
    (Nat.zero_le _) rfl ?_ id
  intro k _ _ ih
  rw [run_next]
  exact invariant_step ρ h k _ ih

/-- The first syndrome need not equal the placeholder. -/
theorem first_round (ρ : Matrix E K) (h : History) :
    run (order.map localGates) ρ h 1 = ⟨Phi (h 0) ρ, h 0, true⟩ := by
  rw [run_next, run_zero]
  simp [step, initial, one_round]

theorem nonzero_history (ρ : Matrix E K) (h : History) (k : Nat)
    (nz : (run (order.map localGates) ρ h (k+1)).data ≠ zeroMatrix) :
    (∀ i, i < k+1 → h i = h 0) ∧
    run (order.map localGates) ρ h (k+1) = ⟨Phi (h 0) ρ, h 0, true⟩ := by
  have inv := run_invariant ρ h (k+1)
  rw [Invariant] at inv
  obtain ⟨last, flag, data⟩ := inv
  cases same : agrees (k+1) h (h 0) with
  | false => exact False.elim (nz (by simpa [same] using data))
  | true =>
    have repeated := (agrees_iff _ _ _).mp same
    refine ⟨repeated, ?_⟩
    rw [repeated k (Nat.lt_succ_self _)] at last
    simp only [same, ↓reduceIte] at flag data
    rw [← data, ← last, ← flag]

end FamilyInduction.Surface
