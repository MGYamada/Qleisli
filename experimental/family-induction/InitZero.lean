import FamilyInduction
import RegisterAction

/-! init_zero[n] on v0.3.x Raw. The empty owner and each initialized bit
are the actual unit-plus-basis-lift operations of the source library.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Register
open QleisliKernel.Semantics QleisliKernel.Semantics.Raw QleisliKernel.Interference

/-- RawState.put_range reserves the returned owner first, then allocates
three private tokens for the prefix, suffix and joined head. -/
def putBit (t bit rest axis : Nat) : List Op :=
  [.split rest (t+2) (t+3) axis, .join (t+2) bit (t+4), .join (t+4) (t+3) (t+1)]

def zeroToken (n : Nat) : Nat := 6*n - 3 + 1

def zeroStep (n : Nat) : List Op :=
  let t := 6*n + 1
  [.packUnit (t+1), .liftBasis (t+1) (t+2) [n] [0]] ++ putBit (t+2) (t+2) (zeroToken n) 0

def zeroOps (n : Nat) : List Op :=
  Nat.rec (motive := fun _ => List Op) [.packUnit 0, .liftBasis 0 1 [] [0]]
    (fun k ops => ops ++ zeroStep k) n

def initZero (n : Nat) : Program :=
  ⟨[], zeroOps n, [zeroToken n], if n = 0 then .unitary else .iso⟩

/-- The base must be present, including the zero-width owner. -/
def checkBase (base : Option (List Op)) : Bool :=
  decide (base = some [.packUnit 0, .liftBasis 0 1 [] [0]])

/-- Only the open body is proposed. The checker needs the predecessor's
output token, never a replay of the predecessor's operations. -/
def checkStep (n : Nat) (body : List Op) : Bool :=
  let t := 6*n + 1
  decide (body = [.packUnit (t+1), .liftBasis (t+1) (t+2) [n] [0],
    .split (zeroToken n) (t+4) (t+5) 0, .join (t+4) (t+2) (t+6), .join (t+6) (t+5) (t+3)])

variable {C : Type} [Lean.Grind.CommRing C]

def ketZero (n : Nat) (value : C) (bits : Bits) : C :=
  if ∀ i ∈ List.range n, bits i = false then value else 0

theorem zero_reversed (n : Nat) (value : C) :
    (fun b => ketZero n value (unorder (List.range n).reverse b)) = ketZero n value := by
  funext b
  let axes := (List.range n).reverse
  have len : axes.length = n := by simp [axes]
  have perm (i : Nat) : i ∈ axes ↔ i < n := by simp [axes]
  have distinct : axes.Nodup := (List.reverse_perm _).symm.nodup List.nodup_range
  have same : (∀ i ∈ List.range n, unorder axes b i = false) ↔
      (∀ i ∈ List.range n, b i = false) := by
    simp only [List.mem_range, unorder, len]
    constructor
    · intro h i hi
      have bound : i < axes.length := len.symm ▸ hi
      have wire := (perm _).mp (List.getElem_mem bound)
      have found := h _ wire
      rw [ite_eq_left wire, distinct.idxOf_getElem i bound] at found
      exact found
    · intro h i hi
      rw [ite_eq_left hi]
      exact h _ (by simpa [len] using List.idxOf_lt_length_of_mem ((perm i).mpr hi))
  dsimp [axes] at same
  simp only [ketZero, same]

def Built (s : Scalars C) (value : C) (n : Nat) (ops : List Op) : Prop :=
  Prefix s [] ops (fun _ => value) (frame (zeroToken n) n (List.range n).reverse)
    (ketZero n value)

theorem checked_base (s : Scalars C) (value : C) (ops : List Op)
    (ok : checkBase (some ops) = true) : Built s value 0 ops := by
  simp [checkBase] at ok
  subst ops
  refine ⟨[.liftBasis 0 0 [] [] [0]], rfl, ?_⟩
  simp [act]
  funext b
  simp [ketZero]

theorem checked_step (s : Scalars C) (value : C) (n : Nat) (body child : List Op)
    (ok : checkStep n body = true) (ih : Built s value n child) :
    Built s value (n+1) (child ++ body) := by
  simp [checkStep] at ok
  subst body
  apply Prefix.extend ih _ _ _ [.liftBasis n (n+1) [] [n] [0]]
  · intro events width
    have fresh : 6*n-3+1 ≠ 6*n+2 := by omega
    have freshBit : 6*n+3 ≠ 6*n-3+1 := by omega
    have axis : (List.range n ++ [n]).idxOf n = n := by
      rw [← List.range_succ]
      exact idx_range _ _ (Nat.lt_succ_self n)
    simp +arith [RawTrace.advance, RawTrace.step, RawTrace.take, RawTrace.insert,
      RawTrace.axes, frame, zeroToken, beq_eq_false_iff_ne.mpr fresh,
      beq_eq_false_iff_ne.mpr freshBit, bne,
      axis, List.range_succ,
      bind, Option.bind, pure]
  · simp [act]
    funext b
    simp only [ketZero, List.range_succ, List.forall_mem_append, List.forall_mem_singleton]
    cases hb : b n <;> simp

def ZeroMeaning (s : Scalars C) (n : Nat) (p : Program) : Prop :=
  p.inputs = [] ∧ p.outputs = [zeroToken n] ∧ p.effect = (if n = 0 then .unitary else .iso) ∧
  ∀ value, run s p (fun _ => value) =
    some (frame (zeroToken n) n (List.range n).reverse, ketZero n value)

theorem init_zero (s : Scalars C) (n : Nat) : ZeroMeaning s n (initZero n) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro value
  have built : Built s value n (zeroOps n) :=
    recursion (fun k => Built s value k (zeroOps k)) (checked_base s value _ (by decide))
      (fun k ih => checked_step s value k (zeroStep k) _ (by simp [checkStep, zeroStep, putBit]) ih) n
  have done := Prefix.finish built (by simp) (initZero n).effect
  rw [zero_reversed] at done
  exact done

end FamilyInduction.Register
