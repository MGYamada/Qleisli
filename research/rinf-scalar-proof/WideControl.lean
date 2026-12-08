import Protocol.HierarchicalFinite
import WideMerge
import WidePhase

/-! Candidate wide coefficient evaluation for the original hierarchy control check.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Hierarchical.WideControl

open Artifact ControlAccess RInfScalar.WideWire
open QleisliKernel.Finite
open Semantics.Finite (bit gather)

private def zero : WideScalar := ofWord RInfScalar.zero
private def one : WideScalar := ofWord RInfScalar.one

private def checked (result : Except RInfScalar.Error WideScalar) : WorkM WideScalar :=
  match result with
  | .ok value => pure value
  | .error .capacity => throw .limit
  | .error .invalidWire => throw .request

private def precision (value : WideScalar) : Nat :=
  value.terms.foldl (fun width term => max width (1 + term.phase.exponent)) 1

private def multiply (left right : WideScalar) : WorkM WideScalar := do
  let pairs := left.terms.length * right.terms.length
  exactWork (Exact.charge (1 + pairs * (1 + min pairs RInfScalar.maxTerms) *
    max (precision left) (precision right)))
  checked (RInfScalar.WidePhase.checkedMul left right)

private def dot (sum left right : WideScalar) : WorkM WideScalar := do
  if left.terms.isEmpty || right.terms.isEmpty then
    exactWork (Exact.charge 2)
    return sum
  let product ← multiply left right
  exactWork (Exact.charge (1 + (sum.terms.length + product.terms.length) *
    max (precision sum) (precision product)))
  checked (RInfScalar.WideMerge.checkedAdd sum product)

structure Matrix where
  rows : Nat
  cols : Nat
  entries : Array WideScalar

def Matrix.entry (matrix : Matrix) (row col : Nat) : WideScalar :=
  matrix.entries[row * matrix.cols + col]?.getD zero

private def tabulate (rows cols : Nat) (cell : Nat → Nat → WorkM WideScalar) : WorkM Matrix := do
  guard (Exact.matrixValid rows cols) .limit
  exactWork (Exact.charge (rows * cols))
  let entries ← (List.range (rows * cols)).mapM fun index => cell (index / cols) (index % cols)
  return ⟨rows,cols,entries.toArray⟩

private def readLeaf : Reader Matrix := fun bytes interface => do
  let matrix ← Protocol.HierarchicalFinite.readLeaf bytes interface
  let exact ← SparseControlAccess.fromFinite matrix
  return ⟨exact.rows,exact.cols,exact.entries.map fun entry => ofWord entry.val⟩

private def identity (bits : Nat) : WorkM Matrix :=
  tabulate (2^bits) (2^bits) fun row col => pure (if row == col then one else zero)

private def route (bits : Nat) (axes : List Nat) : WorkM Matrix := do
  guard (axes.length == bits && axesValid bits axes) .request
  let dimension := 2^bits
  exactWork (Exact.charge (dimension * (1 + bits)))
  let labels := (List.range dimension).map (gather · axes) |>.toArray
  tabulate dimension dimension fun row col =>
    pure (if labels[col]? == some row then one else zero)

private def controlled (child : Matrix) (polarity : Bool) : WorkM Matrix := do
  guard (child.rows == child.cols) .request
  tabulate (2 * child.rows) (2 * child.cols) fun row col => pure
    (if row % 2 != col % 2 then zero
    else if (row % 2 == 1) == polarity then child.entry (row / 2) (col / 2)
    else if row == col then one else zero)

private def phase (interface : Interface) (target j k bits : Nat) : WorkM Matrix := do
  guard (angleValid j k) .request
  let position ← phaseAxis interface target bits
  exactWork (Exact.charge (k + 1))
  let value ← checked (RInfScalar.WidePhase.checkedPhase (Int.ofNat j) k)
  tabulate (2^bits) (2^bits) fun row col => pure
    (if row != col then zero else if bit col position == 0 then one else value)

private def compose (left right : Matrix) : WorkM Matrix := do
  guard (left.cols == right.rows) .request
  let inner := List.range left.cols
  tabulate left.rows right.cols fun row col =>
    inner.foldlM (fun sum k => dot sum (left.entry row k) (right.entry k col)) zero

private def tensor (left right : Matrix) : WorkM Matrix :=
  tabulate (left.rows * right.rows) (left.cols * right.cols) fun row col =>
    multiply (left.entry (row % left.rows) (col % left.cols))
      (right.entry (row / left.rows) (col / left.cols))

private def adjoint (matrix : Matrix) : WorkM Matrix :=
  tabulate matrix.cols matrix.rows fun row col => do
    let value := matrix.entry col row
    exactWork (Exact.charge (1 + value.terms.length * precision value))
    checked (RInfScalar.WidePhase.checkedConj value)

def evaluation : Evaluation Matrix :=
  ⟨fun matrix => (matrix.rows,matrix.cols), identity, route, controlled, phase,
    compose, tensor, adjoint⟩

def PreservesSectors (matrix : Matrix) (axes : List Nat) : Prop :=
  ∀ row ∈ List.range matrix.rows, ∀ col ∈ List.range matrix.cols,
    gather row axes ≠ gather col axes → (matrix.entry row col).terms = []

private def sectors (matrix : Matrix) (axes : List Nat) : Bool :=
  (List.range matrix.rows).all fun row =>
    (List.range matrix.cols).all fun col =>
      (gather row axes == gather col axes) || (matrix.entry row col).terms.isEmpty

private def checkMatrix (bits : Nat) (matrix : Matrix) (axes : List Nat) : WorkM Unit := do
  guard (bits ≤ 6 && matrix.rows == 2^bits && matrix.cols == 2^bits &&
    matrix.entries.size == matrix.rows * matrix.cols) .limit
  guard (axesValid bits axes) .request
  exactWork (Exact.charge (matrix.rows * matrix.cols * (axes.length + 4)))
  guard (sectors matrix axes) .equation

private theorem checkMatrix_sectors (bits : Nat) (matrix : Matrix) (axes : List Nat)
    (work left : Nat) (ok : (checkMatrix bits matrix axes).run work = (.ok (),left)) :
    PreservesSectors matrix axes := by
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ rest
  have accepted := (guard_success _ _ _ _ rest).1
  simp only [sectors, List.all_eq_true] at accepted
  intro row hr col hc different
  have value := accepted row hr col hc
  simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at value
  exact value.resolve_left different

def check (artifact : Artifact.Artifact) (request : Request) : WorkM Matrix :=
  checkWith evaluation readLeaf checkMatrix artifact request

theorem check_bound (artifact : Artifact.Artifact) (request : Request)
    (actual : Matrix) (work left : Nat)
    (ok : (check artifact request).run work = (.ok actual,left)) :
    ∃ root start middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (evaluate evaluation readLeaf artifact Limits.maxDepth request.root).run start =
        (.ok actual,middle) ∧
      PreservesSectors actual (controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨root,start,middle,found,matched,evaluated,sectors⟩ :=
    checkWith_bound _ _ _ _ _ _ _ _ ok
  exact ⟨root,start,middle,found,matched,evaluated,checkMatrix_sectors _ _ _ _ _ sectors⟩

#print axioms check_bound

end QleisliKernel.Hierarchical.WideControl
