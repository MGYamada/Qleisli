import InitZero

/-! flip_all[n] uses one fixed-width carry and one prefix invariant.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Register
open QleisliKernel.Semantics QleisliKernel.Semantics.Raw QleisliKernel.Interference

def flipToken (k : Nat) : Nat := 15*k - 3

/-- take_bit, the literal H T^4 H of std::gate::x, then put_bit. -/
def flipStep (k putAxis : Nat) : List Op :=
  let t := 15*k
  [.split (flipToken k) (t+1) (t+2) k, .split (t+2) (t+4) (t+3) 1,
    .join (t+1) (t+3) (t+5), .gate .h (t+4) (t+6), .gate .t (t+6) (t+7),
    .gate .t (t+7) (t+8), .gate .t (t+8) (t+9), .gate .t (t+9) (t+10),
    .gate .h (t+10) (t+11)] ++ putBit (t+11) (t+11) (t+5) putAxis

def flipOps (n : Nat) : List Op :=
  runSteps 0 (fun k ops => ops ++ flipStep k k) [] n

def inputPort (n : Nat) : Port := ⟨0,List.range n,n⟩

def flipAll (n : Nat) : Program :=
  ⟨[inputPort n], flipOps n, [flipToken n], .unitary⟩

def eventsAt (n k : Nat) : List Event :=
  [Raw.Gate.h, .t, .t, .t, .t, .h].map fun gate => .circuit n [RawTrace.gate gate k]

theorem step_trace (n k : Nat) (inside : k < n) (events : List Event) (width : Nat) :
    (flipStep k k).foldlM RawTrace.advance ⟨frame (flipToken k) n (List.range n),events,width⟩ =
      some ⟨frame (flipToken (k+1)) n (List.range n),events ++ eventsAt n k,width⟩ := by
  have cut : (List.range n).drop k = k :: (List.range n).drop (k+1) := by
    rw [List.drop_eq_getElem_cons (by simpa using inside : k < (List.range n).length),
      List.getElem_range]
  have front : ((List.range n).take k).length = k := by
    simp [Nat.min_eq_left (Nat.le_of_lt inside)]
  have restore : (List.range n).take k ++ k :: (List.range n).drop (k+1) = List.range n := by
    rw [← cut, List.take_append_drop]
  simp +arith [flipStep, putBit, RawTrace.advance, RawTrace.step, RawTrace.take,
    RawTrace.insert, frame, flipToken, eventsAt, bind, Option.bind, pure, cut,
    List.take_left' front, List.drop_left' front, restore, idx_range n k inside, -List.take_range]
  omega

def flipped (k : Nat) (b : Bits) : Bits :=
  fun i => if i < k then !(b i) else b i

variable {C : Type} [Lean.Grind.CommRing C]

theorem step_action (s : Scalars C) (input : Bits → C) (n k : Nat) :
    (eventsAt n k).foldlM (act s) (fun b => input (flipped k b)) =
      some (fun b => input (flipped (k+1) b)) := by
  simp [eventsAt, act, RawTrace.gate, h_t4_h]
  funext b
  apply congrArg input
  funext i
  by_cases same : i = k
  · subst i
    simp [flipped]
  · simp [flipped, setBit, same, show i < k+1 ↔ i < k by omega]

def Invariant (s : Scalars C) (n : Nat) (input : Bits → C) (k : Nat) : Prop :=
  Prefix s [inputPort n] (flipOps k) input (frame (flipToken k) n (List.range n))
    (fun b => input (flipped k b))

def FlipMeaning (s : Scalars C) (n : Nat) (p : Program) : Prop :=
  p.inputs = [inputPort n] ∧ p.outputs = [flipToken n] ∧ p.effect = .unitary ∧
  ∀ input, run s p input = some (frame (flipToken n) n (List.range n),
    fun b => input (flipped n b))

theorem flip_all (s : Scalars C) (n : Nat) : FlipMeaning s n (flipAll n) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro input
  apply fold (Invariant s n input) (Nat.zero_le n)
  · refine ⟨[], ?_, ?_⟩
    · simp [flipOps, RawTrace.interval, RawTrace.initial, inputPort, frame, flipToken]
    · have start (b) : flipped 0 b = b := by funext i; simp [flipped]
      simp [start]
  · intro k _ inside ih
    have extended := Prefix.extend ih _ _ _ _ (step_trace n k inside) (step_action s input n k)
    simpa [Invariant, flipOps] using extended
  · intro ih
    have done := Prefix.finish ih (by simp) .unitary
    have same (b) : unorder (List.range n) b = b := by
      funext i
      by_cases h : i < n
      · simp [unorder, idx_range n i h]
      · simp [unorder, h]
    simpa [same, flipAll] using done

theorem flipped_involution (n : Nat) (b : Bits) : flipped n (flipped n b) = b := by
  funext i
  by_cases h : i < n <;> simp [flipped, h]

end FamilyInduction.Register
