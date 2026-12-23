import QleisliKernel.Semantics.RawTrace
import QleisliKernel.Interference

/-! Exact amplitude action of the Raw fragment used by the two families.
The independent trace includes every original operation and final permutation.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Register
open QleisliKernel.Semantics QleisliKernel.Semantics.Raw QleisliKernel.Interference

/-- Algebraic laws used for the Hadamard factor h and eighth root t.
A theorem over these scalars needs no approximation or choice of tolerance. -/
structure Scalars (C : Type) [Lean.Grind.CommRing C] where
  h : C
  t : C
  h2 : 2 * h * h = 1
  t4 : t * t * t * t = -1

variable {C : Type} [Lean.Grind.CommRing C]

/-- Read each physical axis from its position in the output register.
Indices outside the register are unchanged. -/
def unorder (axes : List Nat) (bits : Bits) : Bits :=
  fun i => if i < axes.length then bits (axes.idxOf i) else bits i

def turn (t : C) (axis : Nat) (v : Bits → C) (b : Bits) : C :=
  if b axis then t * v b else v b

/-- The lift from a zero-bit source has just one column. A new wire
can have support only at bit zero. Unsupported event shapes have no action. -/
def act (s : Scalars C) (v : Bits → C) : Event → Option (Bits → C)
  | .liftBasis _ _ [] [] [0] => some v
  | .liftBasis _ _ [] [axis] [0] => some (fun b => if b axis then 0 else v b)
  | .circuit _ [⟨[], .hadamard axis⟩] => some (hadamard s.h axis v)
  | .circuit _ [⟨[], .monomial [axis] [0,1] [0,1]⟩] => some (turn s.t axis v)
  | .reorder _ axes => some (fun b => v (unorder axes b))
  | _ => none

def run (s : Scalars C) (program : Program) (input : Bits → C) :
    Option (RawTrace.Interface × (Bits → C)) := do
  let trace ← RawTrace.run program
  let value ← trace.events.foldlM (act s) input
  return (trace.state, value)

def frame (token n : Nat) (wires : List Nat) : RawTrace.Interface :=
  ⟨[⟨token,wires,wires.length⟩], List.range n⟩

/-- A prefix ends in one live owner with the exact physical wire order,
including at width zero. The final permutation is applied only at exit. -/
def Prefix (s : Scalars C) (inputs : List Port) (ops : List Op) (input : Bits → C)
    (after : RawTrace.Interface) (v : Bits → C) : Prop :=
  ∃ events, RawTrace.interval (RawTrace.initial inputs) ops =
      some ⟨after,events,(RawTrace.initial inputs).frame.length⟩ ∧
    events.foldlM (act s) input = some v

theorem Prefix.extend {s : Scalars C} {inputs : List Port} {ops : List Op}
    {input v : Bits → C} {before : RawTrace.Interface}
    (current : Prefix s inputs ops input before v)
    (body : List Op) (after : RawTrace.Interface) (out : Bits → C) (actions : List Event)
    (trace : ∀ events width, body.foldlM RawTrace.advance ⟨before,events,width⟩ =
      some ⟨after,events ++ actions,width⟩)
    (action : actions.foldlM (act s) v = some out) :
    Prefix s inputs (ops ++ body) input after out := by
  obtain ⟨events, read, acted⟩ := current
  unfold RawTrace.interval at read
  exact ⟨events ++ actions, by simp [RawTrace.interval, read, trace],
    by simp [acted, action]⟩

theorem idx_range (n i : Nat) (inside : i < n) : (List.range n).idxOf i = i := by
  have eq := List.nodup_range.idxOf_getElem i (by simpa using inside : i < (List.range n).length)
  rw [List.getElem_range] at eq
  exact eq

theorem Prefix.finish {s : Scalars C} {inputs : List Port} {ops : List Op}
    {input v : Bits → C} {token n : Nat} {wires : List Nat}
    (current : Prefix s inputs ops input (frame token n wires) v)
    (inside : ∀ i ∈ wires, i < n) (effect : Effect) :
    run s ⟨inputs,ops,[token],effect⟩ input =
      some (frame token n wires, fun b => v (unorder wires b)) := by
  obtain ⟨events, read, acted⟩ := current
  unfold RawTrace.interval at read
  have axes : wires.map (List.range n).idxOf = wires := by
    exact (List.map_congr_left (g := id) fun i mem => idx_range n i (inside i mem)).trans
      (List.map_id wires)
  simp [run, RawTrace.run, read, RawTrace.finish, frame, RawTrace.axes, axes, acted, act]

/-- The phase of H T T T T H is exactly +1. This acts on arbitrary
amplitudes, which can be a slice at any basis label of a reference. -/
theorem h_t4_h (s : Scalars C) (k : Nat) (v : Bits → C) :
    hadamard s.h k (turn s.t k (turn s.t k (turn s.t k (turn s.t k
      (hadamard s.h k v))))) = fun b => v (setBit b k (!(b k))) := by
  have t4 (f : Bits → C) : turn s.t k (turn s.t k (turn s.t k (turn s.t k f))) =
      fun b => if b k then -f b else f b := by
    funext b
    have ht := s.t4
    cases hb : b k <;> simp [turn, hb]
    grind
  rw [t4]
  funext b
  have hh := s.h2
  cases hb : b k <;> simp [hadamard, hb] <;> grind

end FamilyInduction.Register
