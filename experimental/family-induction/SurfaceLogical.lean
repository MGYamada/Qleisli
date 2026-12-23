import SurfaceWitness

/-! Lift an arbitrary logical qubit and its reference to the nine data
axes. Derive the two logical actions and the nonselective measurement
directly on the same joint matrices as the repeated instrument.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

abbrev Logical (E K : Type) := (Bool × E) → (Bool × E) → K

def label (x : Data) := parity logicalZ.signs x

def toZero (x : Data) := if label x then x ^^^ logicalX.flips else x

/-- Both logical words have sixteen distinct basis terms. The bit identifies
the orbit and the four pivots of recover identify a term within it. -/
theorem coordinates : ∀ (b a c d e : Bool),
    let v := word0 a c d e
    let x := if b then v ^^^ logicalX.flips else v
    label x = b ∧ toZero x = v := by
  decide

private theorem logical_overlap :
    (∀ i : Index, parity logicalZ.signs (generator i).flips = false) ∧
    (∀ i : Index, parity (generator i).signs logicalX.flips = false) ∧
    parity logicalZ.signs logicalX.flips = true := by
  decide

private theorem label_stable (i : Index) (x : Data) :
    label (x ^^^ (generator i).flips) = label x := by
  rw [label, parity_xor, logical_overlap.1, Bool.xor_false]
  rfl

private theorem toZero_stable (i : Index) (x : Data) :
    toZero (x ^^^ (generator i).flips) = toZero x ^^^ (generator i).flips := by
  simp only [toZero, label_stable]
  split
  · rw [BitVec.xor_assoc, BitVec.xor_comm (generator i).flips, ← BitVec.xor_assoc]
  · rfl

private theorem phase_free (i : Index) (x : Data) (hx : InOrbit (toZero x)) :
    parity (generator i).signs x = false := by
  have good := orbit_sign i _ hx
  unfold toZero at good
  split at good
  · simpa [parity_xor, logical_overlap.2.1] using good
  · exact good

private theorem label_X (x : Data) : label (x ^^^ logicalX.flips) = !label x := by
  simp [label, parity_xor, logical_overlap.2.2]

private theorem toZero_X (x : Data) : toZero (x ^^^ logicalX.flips) = toZero x := by
  simp only [toZero, label_X]
  cases label x <;> simp [BitVec.xor_assoc]

variable {E K : Type} [Field K]

/-- On each pair of orbits, every matrix entry has the product of the two
1/4 amplitude factors. Off-diagonal entries and both E indices are retained. -/
def encode (m : Logical E K) (x y : Joint E) : K :=
  if InOrbit (toZero x.1) ∧ InOrbit (toZero y.1) then
    m (label x.1, x.2) (label y.1, y.2) / 16
  else 0

def representative (b : Bool) : Data := if b then logicalX.flips else 0

/-- Read one representative per block. Used only on proved encoded states. -/
def restrict (ρ : Matrix E K) : Logical E K :=
  fun x y => 16 * ρ (representative x.1, x.2) (representative y.1, y.2)

theorem encoded_on_code (m : Logical E K) : OnCode (encode m) := by
  intro i
  have positive : (generator i).negative = false := rfl
  constructor
  · funext x y
    simp only [left, Pauli.act, positive, Bool.false_xor, flip, encode, toZero_stable,
      orbit_flip, label_stable]
    split
    · next good => rw [phase_free i _ good.1]; rfl
    · cases parity (generator i).signs x.1 <;> simp [sign] <;> grind
  · funext x y
    simp only [right, Pauli.act, positive, Bool.false_xor, flip, encode, toZero_stable,
      orbit_flip, label_stable]
    split
    · next good => rw [phase_free i _ good.2]; rfl
    · cases parity (generator i).signs y.1 <;> simp [sign] <;> grind

def exchange (m : Logical E K) : Logical E K :=
  fun x y => m (!x.1,x.2) (!y.1,y.2)

def reversePhase (m : Logical E K) : Logical E K :=
  fun x y => sign x.1 (sign y.1 (m x y))

def dephase (m : Logical E K) : Logical E K :=
  fun x y => if x.1 = y.1 then m x y else 0

theorem encoded_X (m : Logical E K) :
    sandwich logicalX.act (encode m) = encode (exchange m) := by
  funext x y
  have act (v : Ket E K) (p : Joint E) :
      logicalX.act v p = v (p.1 ^^^ logicalX.flips, p.2) := rfl
  simp only [sandwich, left, right, act, encode, toZero_X, label_X, exchange]

private theorem Z_action (v : Ket E K) (p : Joint E) :
    logicalZ.act v p = sign (label p.1) (v p) := by
  have positive : logicalZ.negative = false := rfl
  have diagonal : logicalZ.flips = 0 := rfl
  simp [Pauli.act, label, flip, positive, diagonal]

theorem encoded_Z (m : Logical E K) :
    sandwich logicalZ.act (encode m) = encode (reversePhase m) := by
  funext x y
  simp only [sandwich, left, right, Z_action, encode, reversePhase]
  split <;> cases label x.1 <;> cases label y.1 <;> simp [sign] <;> grind

def forgetZ (ρ : Matrix E K) (x y : Joint E) : K :=
  sandwich (projector logicalZ false) ρ x y + sandwich (projector logicalZ true) ρ x y

variable [IsCharP K 0]

theorem restrict_encode (m : Logical E K) : restrict (encode m) = m := by
  have rep (b : Bool) : label (representative b) = b ∧ toZero (representative b) = 0 := by
    cases b <;> decide
  have origin : InOrbit 0 := ⟨false,false,false,false,rfl⟩
  funext x y
  simp only [restrict, encode, (rep _).1, (rep _).2, origin, and_self, ↓reduceIte]
  grind

theorem encoded_instrument (r : Nat) (m : Logical E K) :
    interpret (surface_code_d3 r) (encode m) = some
      (fun s flag => if s = zeros 8 ∧ flag = true then encode m else zeroMatrix) :=
  code_space (encoded_on_code m) r

private theorem Z_projection (b : Bool) (v : Ket E K) (x : Joint E) :
    projector logicalZ b v x = if label x.1 = b then v x else 0 := by
  rw [projector, Z_action]
  cases b <;> cases label x.1 <;> simp [sign] <;> grind

theorem encoded_forget (m : Logical E K) :
    forgetZ (encode m) = encode (dephase m) := by
  funext x y
  simp only [forgetZ, sandwich, left, right, Z_projection, encode, dephase]
  cases label x.1 <;> cases label y.1 <;> simp [AddCommMonoid.add_zero,
    AddCommMonoid.zero_add] <;> grind

end FamilyInduction.Surface
