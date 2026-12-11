import QleisliKernel.Hierarchical.ControlAccess
import QleisliKernel.CoefficientParadigm
import QleisliKernel.RInfScalar.WidePhase

/-! Bounded sector evaluation on canonical sparse R∞ coefficients.
The finite leaf reader reconstructs each original leaf before conversion.
Wide arithmetic charges the declared surcharge before constructing exact keys.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Hierarchical.SparseControlAccess

open Artifact ControlAccess
open QleisliKernel.Finite
open QleisliKernel.Semantics.Finite (bit gather)

/-- Scalar arithmetic of the sparse control evaluator. The obligation selects it. -/
inductive Arithmetic where
  | word
  | wide
  deriving DecidableEq, Repr

/-- The product in the arithmetic selected by the obligation. -/
def Arithmetic.multiply : Arithmetic → RInfScalar.Scalar → RInfScalar.Scalar →
    Except RInfScalar.Error RInfScalar.Scalar
  | .word, a, b => RInfScalar.checkedMul a b
  | .wide, a, b =>
    if a.terms.isEmpty || b.terms.isEmpty then .ok RInfScalar.zero
    else RInfScalar.Wide.checkedMul a b

-- Word arithmetic is the checked word product.
example (a b : RInfScalar.Scalar) : Arithmetic.multiply .word a b = RInfScalar.checkedMul a b := rfl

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

private abbrev DotSum := { value : Coefficient // value.val.terms.length ≤ RInfScalar.maxTerms }

private def add (a b : Coefficient) : WorkM DotSum := do
  exactWork (Exact.charge (1 + a.val.terms.length + b.val.terms.length))
  match h : RInfScalar.checkedAdd a.val b.val with
  | .ok value => return ⟨⟨value, RInfScalar.checkedAdd_canonical a.val b.val value a.property b.property h⟩,
      RInfScalar.checkedAdd_term_capacity a.val b.val value h⟩
  | .error .capacity => throw .limit
  | .error .invalidWire => throw .request

/-- Declared surcharge of a wide product: `WidePhase`'s metered work summed over every
operand pair in traversal order, read from the stored keys before any wide value exists. -/
def productSurcharge (left right : List RInfScalar.Term) : Nat :=
  left.foldl (fun total a =>
    right.foldl (fun total b => total + RInfScalar.Wide.phaseProductWork a.phase b.phase) total) 0

/-- Declared surcharge of a wide conjugation: `WidePhase`'s reflection work. -/
def conjugateSurcharge (terms : List RInfScalar.Term) : Nat :=
  RInfScalar.Wide.reflectionWork terms

private def mul (arithmetic : Arithmetic) (a b : Coefficient) : WorkM Coefficient := do
  let left := a.val.terms
  let right := b.val.terms
  let pairs := if left.isEmpty || right.isEmpty then 0 else left.length * right.length
  -- Each pair can search and shift the support accumulated so far.
  exactWork (Exact.charge (1 + pairs * (1 + min pairs RInfScalar.maxTerms)))
  match arithmetic with
  | .word =>
    checked (Arithmetic.multiply .word a.val b.val)
      (fun result => RInfScalar.checkedMul_canonical a.val b.val result a.property b.property)
  | .wide =>
    exactWork (Exact.charge (productSurcharge left right))
    checked (Arithmetic.multiply .wide a.val b.val) fun result accepted => by
      by_cases empty : (a.val.terms.isEmpty || b.val.terms.isEmpty) = true
      · simp only [Arithmetic.multiply, ite_eq_left empty] at accepted
        cases accepted
        exact RInfScalar.zero_canonical
      · exact RInfScalar.Wide.checkedMul_canonical a.val b.val result
          (by simpa only [Arithmetic.multiply, ite_eq_right empty] using accepted)

private def conjugate (arithmetic : Arithmetic) (value : Coefficient) : WorkM Coefficient := do
  exactWork (Exact.charge (1 + value.val.terms.length))
  match arithmetic with
  | .word =>
    checked (RInfScalar.checkedConj value.val)
      (fun result => RInfScalar.checkedConj_canonical value.val result value.property)
  | .wide =>
    exactWork (Exact.charge (conjugateSurcharge value.val.terms))
    checked (RInfScalar.Wide.checkedConj value.val)
      (fun result => RInfScalar.Wide.checkedConj_canonical value.val result)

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

private def phase (arithmetic : Arithmetic) (interface : Interface) (target j k bits : Nat) : WorkM Matrix := do
  guard (angleValid j k) .request
  let position ← phaseAxis interface target bits
  let value ← match arithmetic with
    | .word =>
      checked (RInfScalar.checkedPhase (Int.ofNat j) k)
        (RInfScalar.checkedPhase_canonical (Int.ofNat j) k)
    | .wide =>
      checked (RInfScalar.Wide.checkedPhase (Int.ofNat j) k)
        (fun result accepted => (RInfScalar.Wide.checkedPhase_profile _ _ result accepted).2.1)
  Matrix.tabulate (2^bits) (2^bits) fun row col => pure
    (if row != col then zero else if bit col position == 0 then one else value)

private def hasZeroOperand (left right : Coefficient) : Bool :=
  left.val.terms.isEmpty || right.val.terms.isEmpty

private theorem zeroOperand_value (arithmetic : Arithmetic) (sum : DotSum)
    (left right : Coefficient) (empty : hasZeroOperand left right = true) :
    (do let product ← arithmetic.multiply left.val right.val
        RInfScalar.checkedAdd sum.val.val product) = .ok sum.val.val := by
  unfold hasZeroOperand at empty
  cases arithmetic <;>
    simp only [Arithmetic.multiply, RInfScalar.checkedMul, empty, ↓reduceIte, bind, Except.bind] <;>
    exact RInfScalar.checkedAdd_zero_right sum.val.val sum.property

private def dotStep (arithmetic : Arithmetic) (sum : DotSum) (left right : Coefficient) :
    WorkM DotSum := do
  if hasZeroOperand left right then
    -- Inspect both supports. A zero product leaves the bounded sum untouched.
    exactWork (Exact.charge 2)
    return sum
  else add sum.val (← mul arithmetic left right)

private def referenceStep (arithmetic : Arithmetic) (sum : RInfScalar.Scalar)
    (left right : Coefficient) : Except RInfScalar.Error RInfScalar.Scalar := do
  let product ← arithmetic.multiply left.val right.val
  RInfScalar.checkedAdd sum product

private theorem add_result (left right : Coefficient) (sum : DotSum) (work leftWork : Nat)
    (ok : (add left right).run work = (.ok sum,leftWork)) :
    RInfScalar.checkedAdd left.val right.val = .ok sum.val.val := by
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ ok
  split at rest
  next value result =>
    cases rest
    exact result
  next => cases rest
  next => cases rest

private theorem checked_result (result : Except RInfScalar.Error RInfScalar.Scalar)
    (canonical : ∀ value, result = .ok value → value.Canonical)
    (output : Coefficient) (work leftWork : Nat)
    (ok : (checked result canonical).run work = (.ok output,leftWork)) :
    result = .ok output.val := by
  cases result with
  | ok value => cases ok; rfl
  | error error => cases error <;> cases ok

private theorem mul_result (arithmetic : Arithmetic) (left right output : Coefficient)
    (work leftWork : Nat) (ok : (mul arithmetic left right).run work = (.ok output,leftWork)) :
    arithmetic.multiply left.val right.val = .ok output.val := by
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ ok
  cases arithmetic with
  | word => exact checked_result _ _ _ _ _ rest
  | wide =>
    obtain ⟨_,_,_,computed⟩ := bind_success _ _ _ _ _ rest
    exact checked_result _ _ _ _ _ computed

private theorem dotStep_result (arithmetic : Arithmetic) (sum output : DotSum)
    (left right : Coefficient) (work leftWork : Nat)
    (ok : (dotStep arithmetic sum left right).run work = (.ok output,leftWork)) :
    referenceStep arithmetic sum.val.val left right = .ok output.val.val := by
  unfold dotStep at ok
  split at ok
  next empty =>
    obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ ok
    cases rest
    exact zeroOperand_value arithmetic sum left right empty
  next =>
    obtain ⟨product,remaining,multiplied,added⟩ := bind_success _ _ _ _ _ ok
    simp only [referenceStep, mul_result _ _ _ _ _ _ multiplied, bind, Except.bind]
    exact add_result _ _ _ remaining _ added

private def support (entry : Nat → Coefficient) (indices : List Nat) : List (Nat × Coefficient) :=
  indices.filterMap fun index =>
    let value := entry index
    if value.val.terms.isEmpty then none else some (index, value)

private theorem support_fold_result (arithmetic : Arithmetic) (left right : Nat → Coefficient)
    (indices : List Nat) (sum output : DotSum) (work leftWork : Nat)
    (ok : ((support left indices).foldlM
      (fun sum (k, a) => dotStep arithmetic sum a (right k)) sum).run work =
        (.ok output,leftWork)) :
    indices.foldlM (fun sum k => referenceStep arithmetic sum (left k) (right k)) sum.val.val =
      .ok output.val.val := by
  induction indices generalizing sum work with
  | nil =>
    cases ok
    rfl
  | cons index rest ih =>
    by_cases empty : (left index).val.terms.isEmpty = true
    · have restOK : ((support left rest).foldlM
          (fun sum (k, a) => dotStep arithmetic sum a (right k)) sum).run work =
          (.ok output,leftWork) := by
        simpa only [support, List.filterMap_cons, empty, ↓reduceIte] using ok
      have unchanged :
          referenceStep arithmetic sum.val.val (left index) (right index) = .ok sum.val.val :=
        zeroOperand_value arithmetic sum (left index) (right index) (by simp [hasZeroOperand,empty])
      simpa only [List.foldlM_cons, unchanged, bind, Except.bind] using ih sum work restOK
    · have parts : support left (index :: rest) = (index,left index) :: support left rest := by
        unfold support
        rw [List.filterMap_cons]
        simp [empty]
      rw [parts] at ok
      have processed : (do
          let next ← dotStep arithmetic sum (left index) (right index)
          (support left rest).foldlM
            (fun sum (k, a) => dotStep arithmetic sum a (right k)) next).run work =
          (.ok output,leftWork) := ok
      obtain ⟨next,middle,step,tail⟩ := bind_success _ _ _ _ _ processed
      have advanced := dotStep_result arithmetic sum next (left index) (right index) _ _ step
      simpa only [List.foldlM_cons,advanced,bind,Except.bind] using ih next middle tail

private def rowSupport (matrix : Matrix) (row : Nat) : List (Nat × Coefficient) :=
  support (matrix.entry row) (List.range matrix.cols)

private def rowTable (left : Matrix) : Array (List (Nat × Coefficient)) :=
  (List.range left.rows).toArray.map (rowSupport left)

private def composeCell (arithmetic : Arithmetic) (support : Array (List (Nat × Coefficient)))
    (right : Matrix) (row col : Nat) : WorkM Coefficient := do
  let sum ← (support[row]?.getD []).foldlM
    (fun sum (k, a) => dotStep arithmetic sum a (right.entry k col)) ⟨zero, by decide⟩
  return sum.val

private def compose (arithmetic : Arithmetic) (left right : Matrix) : WorkM Matrix := do
  guard (left.cols == right.rows) .request
  guard (Exact.matrixValid left.rows left.cols && Exact.matrixValid right.rows right.cols) .limit
  -- Inspect each original left entry and store its index and coefficient
  -- together when nonzero. Keep the ascending inner-index order.
  exactWork (Exact.charge (2 * left.rows * left.cols))
  Matrix.tabulate left.rows right.cols (composeCell arithmetic (rowTable left) right)

/-- Reference dot product over every inner coordinate in ascending order, with the
products of the given arithmetic. -/
def referenceEntry (left right : Matrix) (row col : Nat) (arithmetic : Arithmetic := .word) :
    Except RInfScalar.Error RInfScalar.Scalar :=
  (List.range left.cols).foldlM
    (fun sum k => referenceStep arithmetic sum (left.entry row k) (right.entry k col))
    RInfScalar.zero

private theorem composeCell_reference (arithmetic : Arithmetic) (left right : Matrix)
    (row col : Nat) (inRange : row < left.rows) (result : Coefficient) (work leftWork : Nat)
    (ok : (composeCell arithmetic (rowTable left) right row col).run work = (.ok result,leftWork)) :
    referenceEntry left right row col arithmetic = .ok result.val := by
  unfold composeCell at ok
  simp only [rowTable, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range inRange,
    Option.map_some, Option.getD_some, rowSupport] at ok
  obtain ⟨sum,after,folded,returned⟩ := bind_success _ _ _ _ _ ok
  have same := (pure_success sum.val result after leftWork returned).1
  subst result
  exact support_fold_result arithmetic (left.entry row) (fun k => right.entry k col)
    (List.range left.cols) _ sum work after folded

private theorem mapM_reference {α : Type} (indices : List α)
    (cell : α → WorkM Coefficient) (reference : α → Except RInfScalar.Error RInfScalar.Scalar)
    (cells : List Coefficient) (work leftWork : Nat)
    (each : ∀ i ∈ indices, ∀ result before after,
      (cell i).run before = (.ok result,after) → reference i = .ok result.val)
    (ok : (indices.mapM cell).run work = (.ok cells,leftWork)) :
    indices.mapM reference = .ok (cells.map Subtype.val) := by
  induction indices generalizing cells work leftWork with
  | nil =>
    have same := (pure_success [] cells work leftWork (by simpa only [List.mapM_nil] using ok)).1
    subst cells
    rfl
  | cons i rest ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨value,middle,computed,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨others,after,remaining,h⟩ := bind_success _ _ _ _ _ h
    have same := (pure_success (value :: others) cells after leftWork h).1
    subst cells
    have first := each i (List.mem_cons_self ..) value _ _ computed
    have tail := ih others middle after (fun k hk => each k (List.mem_cons_of_mem _ hk)) remaining
    simp [List.mapM_cons, first, tail, bind, Except.bind, pure, Except.pure]

/-- Every accepted product cell equals the complete scalar fold over the
original operands in the same order, under the same arithmetic, with the checked
dimensions (#823, C3). -/
theorem compose_reference {arithmetic : Arithmetic} (left right result : Matrix)
    (work leftWork : Nat) (ok : (compose arithmetic left right).run work = (.ok result,leftWork)) :
    left.cols = right.rows ∧ result.rows = left.rows ∧ result.cols = right.cols ∧
      (List.range (left.rows * right.cols)).mapM (fun index =>
        referenceEntry left right (index / right.cols) (index % right.cols) arithmetic) =
      .ok (result.entries.toList.map Subtype.val) := by
  obtain ⟨_,_,shape,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨cells,middle,cellsOK,returned⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success ⟨left.rows,right.cols,cells.toArray⟩ result middle leftWork returned).1
  subst result
  refine ⟨beq_iff_eq.mp (guard_success _ _ _ _ shape).1,rfl,rfl,?_⟩
  rw [List.toList_toArray]
  apply mapM_reference _ _ _ _ _ _ _ cellsOK
  intro index member value before after checked
  have inRange : index / right.cols < left.rows := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact List.mem_range.mp member
  exact composeCell_reference arithmetic left right _ _ inRange value before after checked

#print axioms compose_reference

private def tensor (arithmetic : Arithmetic) (left right : Matrix) : WorkM Matrix :=
  Matrix.tabulate (left.rows * right.rows) (left.cols * right.cols) fun row col =>
    mul arithmetic (left.entry (row % left.rows) (col % left.cols))
      (right.entry (row / left.rows) (col / left.cols))

private def adjoint (arithmetic : Arithmetic) (matrix : Matrix) : WorkM Matrix :=
  Matrix.tabulate matrix.cols matrix.rows fun row col => conjugate arithmetic (matrix.entry col row)

/-- The sparse operations; products and conjugations use the given arithmetic. -/
def evaluation (arithmetic : Arithmetic := .word) : Evaluation Matrix :=
  ⟨fun matrix => (matrix.rows,matrix.cols), identity, route, controlled, phase arithmetic,
    compose arithmetic, tensor arithmetic, adjoint arithmetic⟩

/-- Evaluate an original unitary entry with the same sparse operations as the
control-sector checker. Its caller also checks the complete hierarchy.
It uses word arithmetic, the default of `evaluation`. -/
def action (leaf : LeafReader) (artifact : Artifact) (entry : Nat) : WorkM Matrix :=
  evaluate evaluation (readLeaf leaf) artifact Limits.maxDepth entry

-- `action` keeps word arithmetic, the default of `evaluation`.
example (leaf : LeafReader) (artifact : Artifact) (entry : Nat) :
    action leaf artifact entry =
      evaluate (evaluation .word) (readLeaf leaf) artifact Limits.maxDepth entry := rfl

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

/-- Check one control request with the sparse operations of the given arithmetic. -/
def check (leaf : LeafReader) (arithmetic : Arithmetic) : Artifact → Request → WorkM Matrix :=
  checkWith (evaluation arithmetic) (readLeaf leaf) checkMatrix

/-- An accepted control request under either arithmetic reads its root, matches the
interface, evaluates with that arithmetic and preserves the control sectors (#823, C1). -/
theorem check_bound {arithmetic : Arithmetic} (leaf : LeafReader) (artifact : Artifact)
    (request : Request) (actual : Matrix) (work left : Nat)
    (ok : (check leaf arithmetic artifact request).run work = (.ok actual,left)) :
    ∃ root start middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (evaluate (evaluation arithmetic) (readLeaf leaf) artifact Limits.maxDepth request.root).run
        start = (.ok actual,middle) ∧
      (checkMatrix (Ports.wireCount root.interface.inputs)
        actual (controlledAxes request.controls root.interface.inputs)).run middle = (.ok (),left) ∧
      PreservesSectors actual (controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨root,start,middle,present,matched,reconstructed,sector⟩ :=
    checkWith_bound _ _ _ _ _ _ _ _ ok
  exact ⟨root,start,middle,present,matched,reconstructed,sector,
    checkMatrix_sectors _ _ _ _ _ sector⟩

#print axioms check_bound

end QleisliKernel.Hierarchical.SparseControlAccess
