import SurfaceCircuit

/-! Local projector laws on arbitrary joint amplitudes and density matrices.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

theorem parity_xor (qs : List Nat) (x y : Data) :
    parity qs (x ^^^ y) = (parity qs x ^^ parity qs y) := by
  induction qs with
  | nil => rfl
  | cons i qs ih =>
    simp only [parity_cons, BitVec.getLsbD_xor, ih]
    exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)))
      _ _ _ _

variable {E K : Type}

theorem flip_flip (p : Pauli) (x : Joint E) : flip p (flip p x) = x := by
  simp [flip, BitVec.xor_assoc]

def phase (i : Index) (x : Joint E) :=
  (generator i).negative ^^ parity (generator i).signs x.1

theorem phase_flip (i j : Index) (x : Joint E) :
    phase i (flip (generator j) x) =
      (phase i x ^^ parity (generator i).signs (generator j).flips) := by
  simp only [phase, flip, parity_xor, Bool.xor_assoc]

theorem phase_self (i : Index) (x : Joint E) :
    phase i (flip (generator i) x) = phase i x := by
  rw [phase_flip, overlaps.1, Bool.xor_false]

def left (a : Operator E K) (ρ : Matrix E K) (x y : Joint E) : K :=
  a (fun z => ρ z y) x

def right (a : Operator E K) (ρ : Matrix E K) (x y : Joint E) : K :=
  a (ρ x) y

/-- The Kraus matrices are real. The bra index uses the same coefficients.
No rescaling by a probability occurs. -/
def sandwich (a : Operator E K) (ρ : Matrix E K) := left a (right a ρ)

variable [Field K]

def zeroKet : Ket E K := fun _ => 0
def zeroMatrix : Matrix E K := fun _ _ => 0

def identityMatrix [DecidableEq E] : Matrix E K :=
  fun x y => if x = y then 1 else 0

private theorem sign_sign (a b : Bool) (z : K) :
    sign a (sign b z) = sign (a ^^ b) z := by
  cases a <;> cases b <;> simp [sign] <;> grind

theorem act_coeff (i : Index) (v : Ket E K) (x : Joint E) :
    (generator i).act v x = sign (phase i x) (v (flip (generator i) x)) := rfl

theorem involution (i : Index) (v : Ket E K) :
    (generator i).act ((generator i).act v) = v := by
  funext x
  simp only [act_coeff, phase_self, flip_flip, sign_sign, Bool.xor_self]
  rfl

theorem commute (i j : Index) (v : Ket E K) :
    (generator i).act ((generator j).act v) =
    (generator j).act ((generator i).act v) := by
  funext x
  simp only [act_coeff, phase_flip, sign_sign]
  simp only [flip, BitVec.xor_assoc]
  rw [overlaps.2 i j, BitVec.xor_comm (generator i).flips,
    ← Bool.xor_assoc, Bool.xor_comm (phase i x), Bool.xor_assoc]

private def mix (b : Bool) (x y : K) := (x + sign b y)/2

private def combine (b : Bool) (v w : Ket E K) : Ket E K := fun x => mix b (v x) (w x)

private theorem expand_Q (i : Index) (b : Bool) (v : Ket E K) :
    Q i b v = combine b v ((generator i).act v) := rfl

private theorem Q_coeff (i : Index) (b : Bool) (v : Ket E K) (x : Joint E) :
    Q i b v x = mix (b ^^ phase i x) (v x) (v (flip (generator i) x)) := by
  simp only [expand_Q, combine, act_coeff, mix, sign_sign]

private theorem act_combine (i : Index) (b : Bool) (v w : Ket E K) :
    (generator i).act (combine b v w) =
      combine b ((generator i).act v) ((generator i).act w) := by
  funext x
  simp only [act_coeff, combine, mix]
  cases b <;> cases phase i x <;> simp [sign] <;> grind

private theorem mix_exchange (a b : Bool) (x y z w : K) :
    mix a (mix b x y) (mix b z w) = mix b (mix a x z) (mix a y w) := by
  cases a <;> cases b <;> simp [mix, sign] <;> grind

theorem Q_mul [IsCharP K 0] (i : Index) (b c : Bool) (v : Ket E K) :
    Q i b (Q i c v) = if b = c then Q i c v else zeroKet := by
  simp only [expand_Q, act_combine, involution]
  funext x
  cases b <;> cases c <;> simp [combine, mix, sign, zeroKet] <;> grind

theorem Q_commute (i j : Index) (b c : Bool) (v : Ket E K) :
    Q i b (Q j c v) = Q j c (Q i b v) := by
  simp only [expand_Q, act_combine, commute i j]
  funext x
  exact mix_exchange _ _ _ _ _ _

theorem Q_zero (i : Index) (b : Bool) :
    Q i b (zeroKet : Ket E K) = zeroKet := by
  funext x
  rw [Q_coeff]
  cases b ^^ phase i x <;> simp [mix, sign, zeroKet] <;> grind

theorem Q_complete [IsCharP K 0] (i : Index) (v : Ket E K) (x : Joint E) :
    Q i false v x + Q i true v x = v x := by
  simp [expand_Q, combine, mix, sign]
  grind

theorem Q_left_right (i j : Index) (b c : Bool) (ρ : Matrix E K) :
    left (Q i b) (right (Q j c) ρ) = right (Q j c) (left (Q i b) ρ) := by
  funext x y
  simp only [left, right, Q_coeff]
  exact mix_exchange _ _ _ _ _ _

theorem Q_symmetric [DecidableEq E] (i : Index) (b : Bool) :
    left (Q i b) (identityMatrix : Matrix E K) = right (Q i b) identityMatrix := by
  funext x y
  simp only [left, right, Q_coeff, identityMatrix]
  by_cases hit : flip (generator i) x = y
  · subst y
    simp only [phase_self, flip_flip]
  · have miss : x ≠ flip (generator i) y := by
      intro bad
      exact hit (by rw [bad, flip_flip])
    simp only [hit, miss, ↓reduceIte]
    cases b ^^ phase i x <;> cases b ^^ phase i y <;> simp [mix, sign] <;> grind

theorem local_instrument [IsCharP K 0] (i : Index) (b : Bool) (ρ : Matrix E K) :
    sandwich (kraus (localGates i) b) ρ = sandwich (Q i b) ρ := by
  rw [local_kraus]

end FamilyInduction.Surface
