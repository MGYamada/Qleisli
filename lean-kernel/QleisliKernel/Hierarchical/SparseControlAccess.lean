import QleisliKernel.Hierarchical.ControlAccess
import QleisliKernel.CoefficientParadigm

/-! Bounded sector evaluation on canonical sparse R∞ coefficients.
The finite leaf reader reconstructs each original leaf before conversion.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Hierarchical.SparseControlAccess

open Artifact ControlAccess
open QleisliKernel.Finite
open QleisliKernel.Semantics.Finite (bit gather)

abbrev Coefficient := { value : RInfScalar.Scalar // value.Canonical }

private def zero : Coefficient := ⟨RInfScalar.zero, RInfScalar.zero_canonical⟩
private def one : Coefficient := ⟨RInfScalar.one, RInfScalar.one_canonical⟩

private def checked (result : Except RInfScalar.Error RInfScalar.Scalar)
    (canonical : ∀ value, result = .ok value → value.Canonical) : WorkM Coefficient :=
  match result with
  | .ok value => pure ⟨value, canonical value rfl⟩
  | .error .capacity => throw .limit
  | .error .invalidWire => throw .request

private def fromLegacy (value : Semantics.Exact.Scalar) : WorkM Coefficient :=
  let coordinates := CoefficientParadigm.finiteCoordinates value
  checked (RInfScalar.checkedFromLegacy coordinates) fun result h =>
    (RInfScalar.checkedFromLegacy_canonical coordinates result h).1

private def add (a b : Coefficient) : WorkM Coefficient := do
  exactWork (Exact.charge (1 + a.val.terms.length + b.val.terms.length))
  checked (RInfScalar.checkedAdd a.val b.val) fun result =>
    RInfScalar.checkedAdd_canonical a.val b.val result a.property b.property

private def mul (a b : Coefficient) : WorkM Coefficient := do
  let left := a.val.terms
  let right := b.val.terms
  let pairs := if left.isEmpty || right.isEmpty then 0 else left.length * right.length
  -- Each pair can search and shift the support accumulated so far.
  exactWork (Exact.charge (1 + pairs * (1 + min pairs RInfScalar.maxTerms)))
  checked (RInfScalar.checkedMul a.val b.val) fun result =>
    RInfScalar.checkedMul_canonical a.val b.val result a.property b.property

private def conjugate (value : Coefficient) : WorkM Coefficient := do
  exactWork (Exact.charge (1 + value.val.terms.length))
  checked (RInfScalar.checkedConj value.val) fun result =>
    RInfScalar.checkedConj_canonical value.val result value.property

structure Matrix where
  rows : Nat
  cols : Nat
  entries : Array Coefficient

def Matrix.entry (matrix : Matrix) (row col : Nat) : Coefficient :=
  matrix.entries[row * matrix.cols + col]?.getD zero

private def Matrix.tabulate (rows cols : Nat) (cell : Nat → Nat → WorkM Coefficient) :
    WorkM Matrix := do
  guard (Exact.matrixValid rows cols) .limit
  exactWork (Exact.charge (rows * cols))
  let cells ← (List.range (rows * cols)).mapM fun index => cell (index / cols) (index % cols)
  return ⟨rows,cols,cells.toArray⟩

def fromFinite (matrix : Semantics.Exact.Matrix) : WorkM Matrix := do
  guard (Exact.matrixValid matrix.rows matrix.cols &&
    matrix.entries.length == matrix.rows * matrix.cols) .limit
  exactWork (Exact.charge (8 * matrix.entries.length))
  let cells ← matrix.entries.mapM fromLegacy
  return ⟨matrix.rows,matrix.cols,cells.toArray⟩

private def readLeaf (leaf : LeafReader) : Reader Matrix := fun bytes interface => do
  fromFinite (← leaf bytes interface)

private def identity (bits : Nat) : WorkM Matrix :=
  Matrix.tabulate (2^bits) (2^bits) fun row col => pure (if row == col then one else zero)

private def route (bits : Nat) (axes : List Nat) : WorkM Matrix := do
  guard (axes.length == bits && axesValid bits axes) .request
  let dimension := 2^bits
  exactWork (Exact.charge (dimension * (1 + bits)))
  let labels := ((List.range dimension).map (gather · axes)).toArray
  Matrix.tabulate dimension dimension fun row col =>
    pure (if labels[col]? == some row then one else zero)

private def controlled (child : Matrix) (polarity : Bool) : WorkM Matrix := do
  guard (child.rows == child.cols) .request
  Matrix.tabulate (2 * child.rows) (2 * child.cols) fun row col => pure
    (if row % 2 != col % 2 then zero
    else if (row % 2 == 1) == polarity then child.entry (row / 2) (col / 2)
    else if row == col then one
    else zero)

private def phase (interface : Interface) (target j k bits : Nat) : WorkM Matrix := do
  guard (angleValid j k) .request
  let position ← phaseAxis interface target bits
  let value ← checked (RInfScalar.checkedPhase (Int.ofNat j) k)
    (RInfScalar.checkedPhase_canonical (Int.ofNat j) k)
  Matrix.tabulate (2^bits) (2^bits) fun row col => pure
    (if row != col then zero else if bit col position == 0 then one else value)

private def compose (left right : Matrix) : WorkM Matrix := do
  guard (left.cols == right.rows) .request
  Matrix.tabulate left.rows right.cols fun row col =>
    (List.range left.cols).foldlM (fun sum k => do
      let product ← mul (left.entry row k) (right.entry k col)
      add sum product) zero

private def tensor (left right : Matrix) : WorkM Matrix :=
  Matrix.tabulate (left.rows * right.rows) (left.cols * right.cols) fun row col =>
    mul (left.entry (row % left.rows) (col % left.cols))
      (right.entry (row / left.rows) (col / left.cols))

private def adjoint (matrix : Matrix) : WorkM Matrix :=
  Matrix.tabulate matrix.cols matrix.rows fun row col => conjugate (matrix.entry col row)

def evaluation : Evaluation Matrix :=
  ⟨fun matrix => (matrix.rows,matrix.cols), identity, route, controlled, phase,
    compose, tensor, adjoint⟩

/-- Evaluate an original unitary entry with the same sparse operations as the
control-sector checker. Its caller also checks the complete hierarchy. -/
def action (leaf : LeafReader) (artifact : Artifact) (entry : Nat) : WorkM Matrix :=
  evaluate evaluation (readLeaf leaf) artifact Limits.maxDepth entry

/-- The canonical coefficient arrays retain the full operator, including phase. -/
def Matrix.signature (matrix : Matrix) : Nat × Nat × Array (List RInfScalar.Term) :=
  (matrix.rows, matrix.cols, matrix.entries.map fun entry => entry.val.terms)

structure Matrix.Equal (source output : Matrix) : Type where
  signature : source.signature = output.signature

private def chargeComparison (matrix : Matrix) : WorkM Unit :=
  matrix.entries.foldlM (fun _ entry => exactWork (Exact.charge (1 + entry.val.terms.length))) ()

def checkEqual (source output : Matrix) : WorkM (Matrix.Equal source output) := do
  chargeComparison source
  chargeComparison output
  if same : source.signature = output.signature then return ⟨same⟩
  else throw .equation

def PreservesSectors (matrix : Matrix) (axes : List Nat) : Prop :=
  ∀ row ∈ List.range matrix.rows, ∀ col ∈ List.range matrix.cols,
    gather row axes ≠ gather col axes → (matrix.entry row col).val.terms = []

private def sectors (matrix : Matrix) (axes : List Nat) : Bool :=
  (List.range matrix.rows).all fun row =>
    (List.range matrix.cols).all fun col =>
      (gather row axes == gather col axes) || (matrix.entry row col).val.terms.isEmpty

def checkMatrix (bits : Nat) (matrix : Matrix) (axes : List Nat) : WorkM Unit := do
  guard (bits ≤ 6 && matrix.rows == 2^bits && matrix.cols == 2^bits &&
    matrix.entries.size == matrix.rows * matrix.cols) .limit
  guard (axesValid bits axes) .request
  exactWork (Exact.charge (matrix.rows * matrix.cols * (axes.length + 4)))
  guard (sectors matrix axes) .equation

theorem checkMatrix_sectors (bits : Nat) (matrix : Matrix) (axes : List Nat)
    (work left : Nat) (ok : (checkMatrix bits matrix axes).run work = (.ok (),left)) :
    PreservesSectors matrix axes := by
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  have accepted := (guard_success _ _ _ _ h).1
  simp only [sectors, List.all_eq_true] at accepted
  intro row hr col hc different
  have entry := accepted row hr col hc
  simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at entry
  exact entry.resolve_left different

def check (leaf : LeafReader) : Artifact → Request → WorkM Matrix :=
  checkWith evaluation (readLeaf leaf) checkMatrix

theorem check_bound (leaf : LeafReader) (artifact : Artifact) (request : Request)
    (actual : Matrix) (work left : Nat)
    (ok : (check leaf artifact request).run work = (.ok actual,left)) :
    ∃ root start middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (evaluate evaluation (readLeaf leaf) artifact Limits.maxDepth request.root).run start =
        (.ok actual,middle) ∧
      (checkMatrix (Ports.wireCount root.interface.inputs)
        actual (controlledAxes request.controls root.interface.inputs)).run middle = (.ok (),left) ∧
      PreservesSectors actual (controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨root,start,middle,present,matched,reconstructed,sector⟩ :=
    checkWith_bound _ _ _ _ _ _ _ _ ok
  exact ⟨root,start,middle,present,matched,reconstructed,sector,
    checkMatrix_sectors _ _ _ _ _ sector⟩

end QleisliKernel.Hierarchical.SparseControlAccess
