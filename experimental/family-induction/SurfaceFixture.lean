import QleisliKernel.Semantics.Raw

/-! Distance-three rotated patch. Independent reference and circuit fixtures
for the observing fold in #750.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open QleisliKernel.Semantics.Raw

abbrev Data := BitVec 9
abbrev Index := Fin 8

/- The first character denotes q0 (least significant axis), the ninth q8.
Each row has positive sign. Rows 8 and 9 give the logical X and Z witnesses.
No input to this table comes from the circuit generator. -/
def pauliTable : List String := ["XXIXXIIII", "IIIIXXIXX", "IXXIIIIII", "IIIIIIXXI", "IZZIZZIII", "IIIZZIZZI", "ZIIZIIIII", "IIIIIZIIZ", "XIIXIIXII", "ZZZIIIIII"]

def support (word : String) (letter : Char) : List Nat :=
  (List.range 9).filter fun i => word.toList[i]? == some letter

def mask (is : List Nat) : Data := is.foldr (fun i m => (1#9 <<< i) ^^^ m) 0

def parity (is : List Nat) (x : Data) : Bool :=
  is.foldr (fun i p => x.getLsbD i ^^ p) false

theorem mask_cons (i : Nat) (is : List Nat) :
    mask (i :: is) = (1#9 <<< i) ^^^ mask is := by rfl

theorem parity_cons (i : Nat) (is : List Nat) (x : Data) :
    parity (i :: is) x = (x.getLsbD i ^^ parity is x) := by rfl

/-- Apply the diagonal sign at x and look up the coefficient at x XOR flips. -/
structure Pauli where
  negative : Bool
  flips : Data
  signs : List Nat
  deriving DecidableEq

def reference (i : Nat) : Pauli :=
  let word := pauliTable[i]?.getD ""
  ⟨false, mask (support word 'X'), support word 'Z'⟩

def generator (i : Index) : Pauli := reference i.val

def logicalX := reference 8
def logicalZ := reference 9

/-- Every row uses just X or just Z, besides identity positions. -/
theorem reference_shape :
    pauliTable.length = 10 ∧
    pauliTable.all (fun word =>
      word.length == 9 &&
      (word.toList.all (fun c => c == 'I' || c == 'X') ||
       word.toList.all (fun c => c == 'I' || c == 'Z'))) = true ∧
    logicalX = ⟨false, mask [0,3,6], []⟩ ∧ logicalZ = ⟨false, 0, [0,1,2]⟩ := by
  decide

/- Literal schedule of the circuit under test. Coupling is in ascending
row-major order. Each body starts with a fresh zero on axis 9 and ends
with destructive Z readout of that axis into the specified syndrome bit.
The body between preparation and readout uses the v0.3.x Raw gates. -/
def axes : List (List Nat) := [[0,1,3,4], [4,5,7,8], [1,2], [6,7], [1,2,4,5], [3,4,6,7], [0,3], [5,8]]
def xChecks : List Bool := [true,true,true,true,false,false,false,false]
def syndromeOrder : List Nat := [0,1,2,3,4,5,6,7]

def wires (i : Index) := axes[i.val]?.getD []
def isX (i : Index) := xChecks[i.val]?.getD false

structure Check where
  gates : List UnitaryStep
  bit : Nat
  deriving DecidableEq

def couple (x : Bool) (q : Nat) : UnitaryStep :=
  if x then .cnot 9 q else .cnot q 9

def body (x : Bool) (qs : List Nat) : List UnitaryStep :=
  let turn := if x then [.gate .h 9] else []
  turn ++ qs.map (couple x) ++ turn

def circuit (i : Index) : Check :=
  ⟨body (isX i) (wires i), syndromeOrder[i.val]?.getD 8⟩

def localPauli (x : Bool) (qs : List Nat) : Pauli :=
  if x then ⟨false, mask qs, []⟩ else ⟨false, 0, qs⟩

/-- The local gate proof will derive this Pauli from the circuit. Binding to
the independent row rules out exchanging checks, signs, axes or result bits. -/
theorem circuit_layout : axes.length = 8 ∧ xChecks.length = 8 ∧ syndromeOrder.length = 8 ∧
    ∀ i : Index, (circuit i).bit = i.val ∧
      (wires i).Nodup ∧ (∀ q ∈ wires i, q < 9) ∧
      ((wires i).length = 2 ∨ (wires i).length = 4) ∧
      (wires i).length + 1 ≤ 6 ∧ localPauli (isX i) (wires i) = generator i := by
  decide

/-- Even X/Z overlap. No table of pre-assumed commutation laws. -/
theorem overlaps :
    (∀ i : Index, parity (generator i).signs (generator i).flips = false) ∧
    (∀ i j : Index,
      parity (generator i).signs (generator j).flips =
      parity (generator j).signs (generator i).flips) := by
  decide

end FamilyInduction.Surface
