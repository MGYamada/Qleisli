import QleisliKernel.Hierarchical.Ports

/-! Explicit ownership-structure conversions, with checked basis bijections.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
These nodes change types/owner counts explicitly. They never authorize an
implicit coercion, an arbitrary gate equation or an external evidence handle. -/

namespace QleisliKernel.Hierarchical.Structural
open Artifact

def swapped (interface : Interface) : Interface := ⟨interface.outputs,interface.inputs⟩

def types (side : Side) : Array Basis := side.quantum.map QuantumPort.basis

def one (side : Side) (basis : Basis) : Bool := types side == #[basis]

/-- Split only the immediate fields. Flattening a nested field changes this
prefix tree and is rejected even when the number of wires is unchanged. -/
def splitTuple (interface : Interface) : Bool :=
  let fields := interface.outputs.quantum
  2 ≤ fields.size && fields.size ≤ 64 &&
  one interface.inputs (fields.foldl (fun tree field => tree ++ field.basis) #[.tuple fields.size]) &&
  wires interface.inputs == wires interface.outputs

def takeBit (interface : Interface) (width position : Nat) : Bool :=
  one interface.inputs #[.bits width] &&
  types interface.outputs == #[#[.bit],#[.bits (width - 1)]] &&
  (do
    let source ← interface.inputs.quantum[0]?
    let selected ← interface.outputs.quantum[0]?
    let remainder ← interface.outputs.quantum[1]?
    let axis ← source.axes[position]?
    return selected.axes == #[axis] &&
      remainder.axes == ((source.axes.toList.take position) ++
        (source.axes.toList.drop (position + 1))).toArray).getD false

def bitToBits (interface : Interface) : Bool :=
  one interface.inputs #[.bit] && one interface.outputs #[.bits 1] &&
    wires interface.inputs == wires interface.outputs

def packEmpty (interface : Interface) (basis : Basis) : Bool :=
  interface.inputs.quantum.isEmpty && one interface.outputs basis

/-- Every operation has a closed, explicit owner transition. No frame is
silently inferred: frames are composed by checked tensor/call nodes. -/
def shape (operation : StructuralOp) (interface : Interface) : Bool := match operation with
  | .takeBit width position => takeBit interface width position
  | .putBit width position => takeBit (swapped interface) width position
  | .splitTuple => splitTuple interface
  | .joinTuple => splitTuple (swapped interface)
  | .bitToBits => bitToBits interface
  | .bitsToBit => bitToBits (swapped interface)
  | .packUnit => packEmpty interface #[.unit]
  | .unpackUnit => packEmpty (swapped interface) #[.unit]
  | .packEmptyBits => packEmpty interface #[.bits 0]
  | .unpackEmptyBits => packEmpty (swapped interface) #[.bits 0]

def inverseOp : StructuralOp → StructuralOp
  | .takeBit width position => .putBit width position
  | .putBit width position => .takeBit width position
  | .splitTuple => .joinTuple
  | .joinTuple => .splitTuple
  | .bitToBits => .bitsToBit
  | .bitsToBit => .bitToBits
  | .packUnit => .unpackUnit
  | .unpackUnit => .packUnit
  | .packEmptyBits => .unpackEmptyBits
  | .unpackEmptyBits => .packEmptyBits

theorem inverse_shape (operation : StructuralOp) (interface : Interface) :
    shape (inverseOp operation) (swapped interface) = shape operation interface := by
  cases operation <;> rfl

/-- Whole old owners are consumed. New owners are distinct and fresh; zero-wire
owners obey this rule just like owners with nonempty axis arrays. -/
def fresh (interface : Interface) : Bool :=
  interface.outputs.quantum.all (fun output =>
    !interface.inputs.quantum.any (fun input => input.owner == output.owner))

/-- Output basis positions select actual input wires, in declared order.
Local labels need not be contiguous or small positional indices. -/
def axisMap (interface : Interface) : List Nat :=
  let inputs := (wires interface.inputs).toList
  (wires interface.outputs).toList.map (fun axis => inputs.findIdx (· == axis))

def inverseAxes (interface : Interface) : List Nat :=
  axisMap (swapped interface)

def valid (operation : StructuralOp) (interface : Interface) : Bool :=
  operation.bounded && interface.valid &&
  interface.inputs.classical.isEmpty && interface.outputs.classical.isEmpty &&
  fresh interface && shape operation interface &&
  decide (Layout.Permutation (wires interface.inputs).size
    (axisMap interface) (inverseAxes interface))

private def indicesOf (source destination : List Nat) : List Nat :=
  destination.map fun axis => source.findIdx (· == axis)

private theorem findAxis (source : List Nat) (axis : Nat) (member : axis ∈ source) :
    ∃ bound : (source.findIdx (· == axis)) < source.length,
      source[source.findIdx (· == axis)]'bound = axis := by
  have bound : source.findIdx (· == axis) < source.length :=
    List.findIdx_lt_length.mpr ⟨axis, member, beq_self_eq_true axis⟩
  exact ⟨bound, eq_of_beq (List.findIdx_getElem (w := bound))⟩

private theorem indexAt_indicesOf (source destination : List Nat) (i : Nat)
    (inside : i < destination.length) :
    Layout.indexAt (indicesOf source destination) i = source.findIdx (· == destination[i]) := by
  simp only [Layout.indexAt, indicesOf, List.getElem?_map, List.getElem?_eq_getElem inside,
    Option.map_some, Option.getD_some]

private theorem indicesOf_permutation (source destination : List Nat) (same : source.Perm destination)
    (sourceUnique : source.Nodup) (destinationUnique : destination.Nodup) :
    Layout.Permutation source.length (indicesOf source destination) (indicesOf destination source) := by
  refine ⟨by simpa [indicesOf] using same.length_eq.symm, by simp [indicesOf], ?_⟩
  intro i
  have inDest : i.val < destination.length := same.length_eq ▸ i.isLt
  obtain ⟨forwardBound, forward⟩ :=
    findAxis source destination[i.val] (same.mem_iff.mpr (List.getElem_mem inDest))
  obtain ⟨backwardBound, backward⟩ :=
    findAxis destination source[i.val] (same.mem_iff.mp (List.getElem_mem i.isLt))
  rw [indexAt_indicesOf source destination _ inDest, indexAt_indicesOf destination source _ i.isLt]
  refine ⟨forwardBound, by simpa only [same.length_eq] using backwardBound, ?_, ?_⟩
  · rw [indexAt_indicesOf source destination _ backwardBound, backward]
    have equal := (findAxis source source[i.val] (List.getElem_mem i.isLt)).choose_spec
    first
    | exact (List.Nodup.getElem_inj sourceUnique).mp equal
    | exact (List.getElem_inj sourceUnique).mp equal
  · rw [indexAt_indicesOf destination source _ forwardBound, forward]
    have equal := (findAxis destination destination[i.val] (List.getElem_mem inDest)).choose_spec
    first
    | exact (List.Nodup.getElem_inj destinationUnique).mp equal
    | exact (List.getElem_inj destinationUnique).mp equal

private theorem sizeOfEqualArrays {α : Type} [BEq α] {a b : Array α} (same : (a == b) = true) :
    a.size = b.size := by
  change a.isEqv b _ = true at same
  unfold Array.isEqv at same
  split at same
  · assumption
  · contradiction

private theorem takeBit_wires (interface : Interface) (width position : Nat)
    (ok : takeBit interface width position = true) :
    (wires interface.inputs).toList.Perm (wires interface.outputs).toList := by
  simp only [takeBit, Bool.and_eq_true] at ok
  obtain ⟨⟨oneInput, twoOutputs⟩, routed⟩ := ok
  have inputSize : interface.inputs.quantum.size = 1 := by
    have h := sizeOfEqualArrays (show (types interface.inputs == #[#[.bits width]]) = true from oneInput)
    simpa [types] using h
  have outputSize : interface.outputs.quantum.size = 2 := by
    have h := sizeOfEqualArrays twoOutputs
    simpa [types] using h
  let source := interface.inputs.quantum[0]'(by omega)
  let selected := interface.outputs.quantum[0]'(by omega)
  let remainder := interface.outputs.quantum[1]'(by omega)
  have inputArray : interface.inputs.quantum = #[source] := by
    apply Array.ext
    · simp [inputSize]
    · intro i hi hj
      have : i = 0 := by omega
      subst i
      rfl
  have outputArray : interface.outputs.quantum = #[selected, remainder] := by
    apply Array.ext
    · simp [outputSize]
    · intro i hi hj
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl
  rw [inputArray, outputArray] at routed
  change (do
    let axis ← source.axes[position]?
    return selected.axes == #[axis] &&
      remainder.axes == ((source.axes.toList.take position) ++
        source.axes.toList.drop (position + 1)).toArray).getD false = true at routed
  cases atAxis : source.axes[position]? with
  | none => simp [atAxis] at routed
  | some axis =>
    obtain ⟨positionBound, valueAt⟩ := Array.getElem?_eq_some_iff.mp atAxis
    have actual : (selected.axes == #[axis]) = true ∧
      (remainder.axes == ((source.axes.toList.take position) ++
        source.axes.toList.drop (position + 1)).toArray) = true := by
      simpa [atAxis, Bool.and_eq_true] using routed
    have before : position < source.axes.toList.length := by simpa using positionBound
    have split : source.axes.toList = source.axes.toList.take position ++
        axis :: source.axes.toList.drop (position + 1) := by
      calc
        source.axes.toList = source.axes.toList.take position ++ source.axes.toList.drop position :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [List.drop_eq_getElem_cons before, Array.getElem_toList, valueAt]
    rw [show (wires interface.inputs).toList = source.axes.toList by simp [wires,inputArray],
      show (wires interface.outputs).toList = axis :: (source.axes.toList.take position ++
        source.axes.toList.drop (position + 1)) by
          simp [wires,outputArray,eq_of_beq actual.1,eq_of_beq actual.2]]
    exact Eq.mpr (congrArg (fun input => input.Perm
      (axis :: (source.axes.toList.take position ++ source.axes.toList.drop (position + 1))))
      split) List.perm_middle

private theorem wiresUnique (side : Side) (valid : sideValid side = true) :
    (wires side).toList.Nodup := by
  unfold sideValid at valid
  split at valid
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2

private theorem takeBit_axes (interface : Interface) (width position : Nat)
    (header : interface.valid = true) (shape : takeBit interface width position = true) :
    Layout.Permutation (wires interface.inputs).size (axisMap interface) (inverseAxes interface) := by
  have sides : sideValid interface.inputs = true ∧ sideValid interface.outputs = true := by
    simpa only [Interface.valid, Bool.and_eq_true] using header
  simpa [axisMap, inverseAxes, swapped, indicesOf] using
    indicesOf_permutation _ _ (takeBit_wires interface width position shape)
      (wiresUnique _ sides.1) (wiresUnique _ sides.2)

private theorem putBit_axes (interface : Interface) (width position : Nat)
    (header : interface.valid = true) (shape : takeBit (swapped interface) width position = true) :
    Layout.Permutation (wires interface.inputs).size (axisMap interface) (inverseAxes interface) := by
  have sides : sideValid interface.inputs = true ∧ sideValid interface.outputs = true := by
    simpa only [Interface.valid, Bool.and_eq_true] using header
  simpa [axisMap, inverseAxes, swapped, indicesOf] using
    indicesOf_permutation _ _ (takeBit_wires (swapped interface) width position shape).symm
      (wiresUnique _ sides.1) (wiresUnique _ sides.2)


/-- Take and put already specify every ordered axis of the changed owners.
The checked headers exclude duplicate axes before this predicate is used. -/
def preparedValid (operation : StructuralOp) (interface : Interface) : Bool :=
  operation.bounded && interface.inputs.classical.isEmpty && interface.outputs.classical.isEmpty &&
  fresh interface && shape operation interface &&
  match operation with
  | .takeBit _ _ | .putBit _ _ => true
  | _ => decide (Layout.Permutation (wires interface.inputs).size
      (axisMap interface) (inverseAxes interface))

theorem preparedValid_eq (operation : StructuralOp) (interface : Interface)
    (header : interface.valid = true) :
    preparedValid operation interface = valid operation interface := by
  apply Bool.eq_iff_iff.mpr
  cases operation <;> simp [preparedValid, valid, header, Bool.and_eq_true]
  case takeBit width position =>
    intro _ _ _ _ shaped
    exact takeBit_axes interface width position header shaped
  case putBit width position =>
    intro _ _ _ _ shaped
    exact putBit_axes interface width position header shaped

/-- Charge header array sizes before traversal, then charge type/axis scans,
uniqueness, routing lookup and both inverse laws before performing them. -/
def scanCharge (interface : Interface) : Nat := 8 * (1 + interface.scan)^2

def workCharge (interface : Interface) : Nat :=
  scanCharge interface + 16 * (1 + interface.charge) +
    8 * (1 + Ports.wireCount interface.inputs + Ports.wireCount interface.outputs)^2

/-- Charge owner freshness and the ordered port and axis scans of take and put.
The other structural operations retain their inverse searches. -/
def preparedWorkCharge (operation : StructuralOp) (interface : Interface) : Nat :=
  match operation with
  | .takeBit _ _ | .putBit _ _ =>
    min (workCharge interface) (scanCharge interface +
      16 * (1 + sideFields interface.inputs + sideFields interface.outputs))
  | _ => workCharge interface

structure Checked where
  visits : Nat
  deriving Repr

def check (operation : StructuralOp) (interface : Interface) (remaining : Nat) : Except Error Checked :=
  if remaining > Limits.maxVisits || scanCharge interface > remaining then .error .limit
  else if workCharge interface > remaining then .error .limit
  else if !valid operation interface then .error .invalidIr
  else .ok ⟨workCharge interface⟩

theorem check_conditions (operation : StructuralOp) (interface : Interface) (remaining : Nat)
    (checked : Checked) (accepted : check operation interface remaining = .ok checked) :
    checked.visits = workCharge interface ∧ checked.visits ≤ remaining ∧
    remaining ≤ 2000000 ∧ valid operation interface = true := by
  unfold check at accepted
  split at accepted
  next invalid => contradiction
  next bounded =>
    split at accepted
    next invalid => contradiction
    next enough =>
      split at accepted
      next invalid => contradiction
      next correct =>
        cases Except.ok.inj accepted
        have limits : remaining ≤ 2000000 ∧ scanCharge interface ≤ remaining := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] using bounded
        exact ⟨rfl, Nat.le_of_not_gt enough, limits.1, by simpa using correct⟩

theorem check_shape (operation : StructuralOp) (interface : Interface) (remaining : Nat)
    (checked : Checked) (accepted : check operation interface remaining = .ok checked) :
    operation.bounded = true ∧ interface.valid = true ∧
    interface.inputs.classical.isEmpty = true ∧ interface.outputs.classical.isEmpty = true ∧
    fresh interface = true ∧ shape operation interface = true := by
  have h := (check_conditions operation interface remaining checked accepted).2.2.2
  simp only [valid, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2⟩

theorem valid_axes (operation : StructuralOp) (interface : Interface)
    (accepted : valid operation interface = true) :
    Layout.Permutation (wires interface.inputs).size (axisMap interface) (inverseAxes interface) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.2

theorem check_axes (operation : StructuralOp) (interface : Interface) (remaining : Nat)
    (checked : Checked) (accepted : check operation interface remaining = .ok checked) :
    Layout.Permutation (wires interface.inputs).size (axisMap interface) (inverseAxes interface) :=
  valid_axes operation interface (check_conditions operation interface remaining checked accepted).2.2.2

/-- Reindex only the quantum basis. Coefficients (including their phase) and an
arbitrary reference coordinate remain unchanged, in both inverse directions. -/
theorem valid_reference_round_trips (operation : StructuralOp) (interface : Interface)
    (accepted : valid operation interface = true) {R C : Type}
    (amplitude : (Fin (wires interface.inputs).size → Bool) → R → C) :
    let h := valid_axes operation interface accepted
    (fun bits reference => amplitude
      (Layout.reindex (axisMap interface) h.forwardBound
        (Layout.reindex (inverseAxes interface) h.backwardBound bits)) reference) = amplitude ∧
    (fun bits reference => amplitude
      (Layout.reindex (inverseAxes interface) h.backwardBound
        (Layout.reindex (axisMap interface) h.forwardBound bits)) reference) = amplitude := by
  dsimp
  constructor
  · funext bits reference
    rw [Layout.reindex_round_trip (valid_axes operation interface accepted)]
  · funext bits reference
    rw [Layout.reindex_reverse_round_trip (valid_axes operation interface accepted)]

theorem check_reference_round_trips (operation : StructuralOp) (interface : Interface) (remaining : Nat)
    (checked : Checked) (accepted : check operation interface remaining = .ok checked) {R C : Type}
    (amplitude : (Fin (wires interface.inputs).size → Bool) → R → C) :
    let h := check_axes operation interface remaining checked accepted
    (fun bits reference => amplitude
      (Layout.reindex (axisMap interface) h.forwardBound
        (Layout.reindex (inverseAxes interface) h.backwardBound bits)) reference) = amplitude ∧
    (fun bits reference => amplitude
      (Layout.reindex (inverseAxes interface) h.backwardBound
        (Layout.reindex (axisMap interface) h.forwardBound bits)) reference) = amplitude :=
  valid_reference_round_trips operation interface
    (check_conditions operation interface remaining checked accepted).2.2.2 amplitude

end QleisliKernel.Hierarchical.Structural
