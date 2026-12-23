import FlipAll
import QleisliKernel.Raw.Finite

/-! Positive and negative controls on the family proofs and bounded checks.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Tests
open QleisliKernel.Semantics.Raw QleisliKernel.Semantics.Exact
open QleisliKernel.Interference Register

-- Retain an explicit call trace. The body records every index it sees.
def record (k : Nat) (visits : List Nat) := visits ++ [k]

example : runFold 7 7 [42] record = some [42] := empty _ _ _
example : runFold 3 6 [42] record = some [42,3,4,5] := by decide
example : runFold 7 6 [42] record = none := inverted (by decide) _ _
example : ¬(7 ≤ 6) := by decide

/-- Removing the bounds premise would make the rule false. -/
example : ¬ (∀ I : Nat → Prop, I 7 →
    (∀ k, 7 ≤ k → k < 6 → I k → I (k+1)) → I 6) := by
  intro bad
  have impossible : 6 = 7 := bad (fun k => k = 7) rfl (by intro k lo hi; omega)
  omega

-- A literal substitution with no call to either family constructor.
def oneFlip : Program :=
  ⟨[⟨0,[0],1⟩],
    [.split 0 1 2 0, .split 2 4 3 1, .join 1 3 5, .gate .h 4 6, .gate .t 6 7,
      .gate .t 7 8, .gate .t 8 9, .gate .t 9 10, .gate .h 10 11, .split 5 13 14 0,
      .join 13 11 15, .join 15 14 12], [12], .unitary⟩

theorem one_bound : IsInstance oneFlip flipAll 1 := by decide

example {C : Type} [Lean.Grind.CommRing C] (s : Scalars C) : FlipMeaning s 1 oneFlip :=
  one_bound.transfer (FlipMeaning s) (flip_all s)

example : ¬ IsInstance oneFlip flipAll 2 := by decide
example : ¬ IsInstance oneFlip initZero 1 := by decide
example : ¬ IsInstance {oneFlip with effect := .iso} flipAll 1 := by decide
example : ¬ IsInstance {oneFlip with outputs := [13]} flipAll 1 := by decide
example : checkBase none = false := by decide
example : checkBase (some []) = false := by decide
example : checkBase (some [.packUnit 0]) = false := by decide

/-- After an X the input cannot be an invariant for all states. The false
step starts from a valid base on the same frame, with the same operations. -/
theorem unchanged_fails {C : Type} [Lean.Grind.CommRing C] (s : Scalars C)
    (nontrivial : (1 : C) ≠ 0) :
    let input : Bits → C := fun b => if b 0 then 1 else 0
    let wrong := fun k => Prefix s [inputPort 1] (flipOps k) input
      (frame (flipToken k) 1 [0]) input
    wrong 0 ∧ ¬ (∀ k, 0 ≤ k → k < 1 → wrong k → wrong (k+1)) := by
  intro input wrong
  have base : wrong 0 := ⟨[],rfl,rfl⟩
  refine ⟨base, ?_⟩
  intro step
  have bad := Prefix.finish (step 0 (by decide) (by decide) base) (by simp) .unitary
  have actual := (flip_all s 1).2.2.2 input
  have same := Option.some.inj (actual.symm.trans bad)
  have value := congrFun (Prod.mk.inj same).2 (fun _ => false)
  exact nontrivial value

/-- Independent row-major matrices. Complementing all low bits is the
anti-diagonal permutation. A sign on each nonzero entry is observable. -/
def complement (n : Nat) (coefficient : Scalar := .one) : Matrix :=
  let d := 2^n
  ⟨d,d,(List.range (d*d)).map fun j =>
    if j / d + j % d = d-1 then coefficient else .zero⟩

def zeroColumn (n : Nat) : Matrix :=
  ⟨2^n,1,.one :: List.replicate (2^n - 1) .zero⟩

def inspect (p : Program) (required : Matrix) :=
  ((QleisliKernel.Raw.inspect [] p required).run QleisliKernel.exactWorkLimit).1

def agrees (p : Program) (required : Matrix) : Bool :=
  (inspect p required).toOption == some required

def disagrees (p : Program) (required : Matrix) : Bool :=
  match inspect p required with
  | .error .request => true
  | _ => false

-- Changing only the second put index swaps the physical outputs.
def swapped : Program := {flipAll 2 with operations := flipStep 0 0 ++ flipStep 1 0}
#guard !decide (IsInstance swapped flipAll 2)
#guard disagrees swapped (complement 2)

-- Even an axis change invisible on |00⟩ breaks substitution identity.
def wrongPut : List Op := (zeroStep 1).set 2 (.split 4 11 12 1)
def wrongZero : Program := {initZero 2 with operations := zeroOps 1 ++ wrongPut}
#guard !checkStep 1 wrongPut
#guard !decide (IsInstance wrongZero initZero 2)
#guard agrees wrongZero (zeroColumn 2)

-- Replace the first T by -T. Tokens, axes, dimensions and probabilities
-- stay fixed. Only the negated operator passes the bounded equality.
def minusFlip : Program :=
  let negT := Op.applyUnitary 6 7 [⟨[],.monomial [0] [0,1] [4,5]⟩]
  {oneFlip with operations := oneFlip.operations.set 4 negT}

#guard !decide (IsInstance minusFlip flipAll 1)
#guard disagrees minusFlip (complement 1)
#guard agrees minusFlip (complement 1 ⟨.integer (-1),.integer 0,.integer 0,.integer 0⟩)

-- A family theorem is no authority to bypass a real work refusal.
#guard decide (IsInstance oneFlip flipAll 1)
#guard match ((QleisliKernel.Raw.inspect [] oneFlip (complement 1)).run 0).1 with
  | .error (.arithmetic (.workLimit 16)) => true  -- Four units per entry of the 2×2 matrix.
  | _ => false

end FamilyInduction.Tests
