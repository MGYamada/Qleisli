/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Circuit

/-! Library obligations. The independent contract uses the product of the
two little-endian integers, with no reference to the recursive circuit. -/
namespace QDTS.Fourier
open QleisliKernel Interference Triangular

def reference (n : Nat) (x y : Bits) : Weight :=
  ⟨n, value n x * value n y % 2^n⟩

def Verify (n : Nat) (c : QRIF n) : Prop :=
  ∀ x y, denote n c x y = reference n x y

def canonical : Plan := ⟨true, true⟩
def qft : (n : Nat) → QRIF n := (decode canonical).instantiate

theorem split_low (n : Nat) (y : Bits) :
    value (n+1) y = (y 0).toNat + 2 * value n (tail y) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih, value, Nat.pow_succ]
    unfold tail
    grind

/-- Carry invariant of the ascending phase_gradient fold for fixed j. -/
theorem gradient_fold (j k : Nat) (x : Bits) (bound : k ≤ j) :
    (((List.range k).map (fun i => (i, j+1-i))).map (rotation j x)).sum = value k x := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih (by omega)]
    simp [rotation, RInfScalar.Phase.numeratorAtLevel, value,
      show j+1-(j+1-k) = k by omega]

/-- The discarded high-high terms are whole turns. Keep the actual path
phase unreduced in the induction hypothesis. -/
def Invariant (n : Nat) (c : QRIF n) : Prop :=
  c.mirror = true ∧ ∀ x y, (run c.body x y).count = n ∧
    ∃ k, value n x * value n y = (run c.body x y).ticks + 2^n * k

theorem successor (n : Nat) (c : QRIF n) (ih : Invariant n c) :
    Invariant (n+1) ((decode canonical).step n c) := by
  refine ⟨ih.1, fun x y => ?_⟩
  obtain ⟨count, k, hk⟩ := ih.2 x (tail y)
  refine ⟨congrArg Nat.succ count, k + (x n).toNat * value n (tail y), ?_⟩
  simp only [decode, canonical, Triangular.run, row, ↓reduceIte, gradient_fold n n x (Nat.le_refl n)]
  rw [split_low n y, value, Nat.pow_succ]
  grind

theorem finish (n : Nat) (c : QRIF n) (ih : Invariant n c) : Verify n c := by
  intro x y
  obtain ⟨count, k, hk⟩ := ih.2 x y
  simp only [denote, history, ih.1, ↓reduceIte, count, reference, hk, Nat.add_mul_mod_self_left]

/-- A second contract tag makes replay against another request observable. -/
inductive Request where
  | positiveFourier
  | noRotations
  deriving DecidableEq

def spec : Request → (n : Nat) → QRIF n → Prop
  | .positiveFourier => Verify
  | .noRotations => fun n c => flatten c.body = (List.range n).reverse.map Gate.h

def certificate : Evidence decode spec where
  description := canonical
  contract := .positiveFourier
  cases := {
    inv := Invariant
    init := ⟨rfl, fun _ _ => ⟨rfl, 0, rfl⟩⟩
    step := successor
    exit := finish }

theorem exact_fourier (n : Nat) : Verify n (qft n) :=
  checkFamily_sound canonical Request.positiveFourier certificate (by decide) n

theorem width2048 : Verify 2048 (qft 2048) := exact_fourier 2048

end QDTS.Fourier
