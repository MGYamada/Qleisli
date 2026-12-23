import SurfaceFixture

/-! Local Kraus operators from the literal preparation, CNOTs and readout.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind QleisliKernel.Semantics.Raw

/-- Each constructor has a single physical orientation. The reader refuses
all gates outside this fragment, including CNOTs to the wrong ancilla. -/
inductive Pulse where
  | h
  | target (axis : Nat)
  | control (axis : Nat)
  deriving DecidableEq

def decodeGate : UnitaryStep → Option Pulse
  | .gate .h 9 => some .h
  | .cnot 9 q => if q < 9 then some (.target q) else none
  | .cnot q 9 => if q < 9 then some (.control q) else none
  | _ => none

def decode (cs : List Check) : Option (List (List Pulse)) :=
  if cs.length = 8 then
    cs.zipIdx.mapM fun (c, position) =>
      if c.bit = position then c.gates.mapM decodeGate else none
  else none

def pulses (x : Bool) (qs : List Nat) : List Pulse :=
  if x then .h :: qs.map Pulse.target ++ [.h] else qs.map Pulse.control

def order : List Index := List.finRange 8
def rawChecks := order.map circuit
def localGates (i : Index) := pulses (isX i) (wires i)

theorem decode_round : decode rawChecks = some (order.map localGates) := by
  decide

/-- E is an arbitrary reference basis. No constraint relates its two indices
in a density matrix. The proof works entrywise over any field of
characteristic zero. In particular the coefficients can be complex. -/
abbrev Joint (E : Type) := Data × E
abbrev Ket (E K : Type) := Joint E → K
abbrev Operator (E K : Type) := Ket E K → Ket E K
abbrev Matrix (E K : Type) := Joint E → Joint E → K

variable {E K : Type} [Field K]

def sign (b : Bool) (z : K) := if b then -z else z

def flip (p : Pauli) (x : Joint E) : Joint E := (x.1 ^^^ p.flips, x.2)

def Pauli.act (p : Pauli) (v : Ket E K) (x : Joint E) : K :=
  sign (p.negative ^^ parity p.signs x.1) (v (flip p x))

def projector (p : Pauli) (b : Bool) (v : Ket E K) (x : Joint E) : K :=
  (v x + sign b (p.act v x)) / 2

def Q (i : Index) (b : Bool) : Operator E K := projector (generator i) b

/- A pair (u,w) denotes u + w / √2. A Hadamard multiplies its signed sum
by 1/√2, so the pair (u,w) becomes (w/2,u). Both coordinates are retained
through readout, even in the proof of an individual local check. -/
abbrev Ancilla (E K : Type) := Bool → Joint E → K × K

def fresh (v : Ket E K) : Ancilla E K :=
  fun a x => if a then (0,0) else (v x,0)

def pulse (v : Ancilla E K) : Pulse → Ancilla E K
  | .h => fun b x =>
    let u := v false x
    let w := v true x
    ((u.2 + sign b w.2)/2, u.1 + sign b w.1)
  | .target q => fun a x => v a (if a then (x.1 ^^^ (1#9 <<< q), x.2) else x)
  | .control q => fun a x => v (a ^^ x.1.getLsbD q) x

def readout (gates : List Pulse) (b : Bool) (v : Ket E K) : Joint E → K × K :=
  gates.foldl pulse (fresh v) b

/-- This projection is used only after successful binding to the fragment
whose other coefficient is proved zero in local_readout. -/
def kraus (gates : List Pulse) (b : Bool) (v : Ket E K) (x : Joint E) : K :=
  (readout gates b v x).1

private theorem targets (qs : List Nat) (v : Ancilla E K) (a : Bool) (x : Joint E) :
    (qs.map Pulse.target).foldl pulse v a x =
      v a (if a then (x.1 ^^^ mask qs, x.2) else x) := by
  induction qs generalizing v with
  | nil => cases a <;> simp [mask]
  | cons q qs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, pulse, mask_cons]
    cases a <;> simp [BitVec.xor_assoc, BitVec.xor_comm (mask qs)]

private theorem controls (qs : List Nat) (v : Ancilla E K) (a : Bool) (x : Joint E) :
    (qs.map Pulse.control).foldl pulse v a x = v (a ^^ parity qs x.1) x := by
  induction qs generalizing v with
  | nil => simp [parity]
  | cons q qs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, pulse, parity_cons]
    rw [Bool.xor_assoc, Bool.xor_comm (parity qs x.1)]

variable [IsCharP K 0]

theorem ancilla_readout (kind : Bool) (qs : List Nat) (b : Bool) (v : Ket E K) (x : Joint E) :
    readout (pulses kind qs) b v x = (projector (localPauli kind qs) b v x, 0) := by
  cases kind
  · simp only [pulses, Bool.false_eq_true, ↓reduceIte, readout, controls, fresh,
      localPauli, projector, Pauli.act, flip, Bool.false_xor]
    cases b <;> cases parity qs x.1 <;> simp [sign] <;> grind
  · simp only [pulses, ↓reduceIte, readout, List.foldl_append, List.foldl_cons,
      List.foldl_nil, pulse, targets, fresh, localPauli, projector, Pauli.act, parity,
      List.foldr_nil, flip]
    cases b <;> simp [sign] <;> grind

theorem local_readout (i : Index) (b : Bool) (v : Ket E K) (x : Joint E) :
    readout (localGates i) b v x = (Q i b v x, 0) := by
  have layout := (circuit_layout.2.2.2 i).2.2.2.2.2
  exact (ancilla_readout (isX i) (wires i) b v x).trans (by rw [layout]; rfl)

theorem local_kraus (i : Index) (b : Bool) :
    kraus (localGates i) b = (Q i b : Operator E K) := by
  funext v x
  simp only [kraus, local_readout]

/- Check the two-coordinate computation against ordinary amplitudes whenever
the scalar domain contains the Hadamard coefficient h = 1/√2. -/
def evaluate (h : K) (v : Ancilla E K) (a : Bool) (x : Joint E) :=
  (v a x).1 + h * (v a x).2

def amplitude (h : K) (v : Bool → Ket E K) : Pulse → Bool → Ket E K
  | .h => fun b x => h * (v false x + sign b (v true x))
  | .target q => fun a x => v a (if a then (x.1 ^^^ (1#9 <<< q), x.2) else x)
  | .control q => fun a x => v (a ^^ x.1.getLsbD q) x

private theorem evaluate_pulses (h : K) (square : h * h = 1/2)
    (ps : List Pulse) (v : Ancilla E K) :
    evaluate h (ps.foldl pulse v) = ps.foldl (amplitude h) (evaluate h v) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    funext a x
    cases p
    · cases a <;> simp [evaluate, pulse, amplitude, sign] <;> grind
    · rfl
    · rfl

theorem normalized_readout (h : K) (square : h * h = 1/2)
    (i : Index) (b : Bool) (v : Ket E K) :
    (localGates i).foldl (amplitude h) (fun a x => if a then 0 else v x) b = Q i b v := by
  have init : (fun a x => if a then 0 else v x) = evaluate h (fresh v) := by
    funext a x
    cases a <;> simp [evaluate, fresh] <;> grind
  rw [init, ← evaluate_pulses h square]
  funext x
  change (readout (localGates i) b v x).1 + h * (readout (localGates i) b v x).2 = _
  rw [local_readout]
  grind

end FamilyInduction.Surface
