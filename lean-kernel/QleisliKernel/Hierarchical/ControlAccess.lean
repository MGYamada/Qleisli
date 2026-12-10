import QleisliKernel.Hierarchical.NodeTyping
import QleisliKernel.Qirf.ControlAccess
import QleisliKernel.Raw.Finite

/-! Sector checks over the actual ordered hierarchy body.
The enclosing hierarchy check still validates the complete artifact and binds
the selected source occurrence to this root. The leaf reader must reconstruct
the original leaf bytes on the supplied interface.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Hierarchical.ControlAccess

open Artifact
open QleisliKernel.Finite
open QleisliKernel.Semantics.Exact
open QleisliKernel.Semantics.Finite (gather)

abbrev Reader (matrix : Type) := ByteArray → Interface → WorkM matrix
abbrev LeafReader := Reader Matrix

/-- The graph traversal and its resource checks are shared by exact coefficient domains. -/
structure Evaluation (matrix : Type) where
  dimensions : matrix → Nat × Nat
  identity : Nat → WorkM matrix
  route : Nat → List Nat → WorkM matrix
  controlled : matrix → Bool → WorkM matrix
  phase : Interface → Nat → Nat → Nat → Nat → WorkM matrix
  compose : matrix → matrix → WorkM matrix
  tensor : matrix → matrix → WorkM matrix
  adjoint : matrix → WorkM matrix

private def read {α : Type} (value : Option α) : WorkM α :=
  lift (readOption value)

private def identity (bits : Nat) : WorkM Matrix := do
  let dimension := 2^bits
  exactWork (Exact.charge (dimension^2))
  lift (arithmetic (Exact.Matrix.identity dimension))

private def route (bits : Nat) (axes : List Nat) : WorkM Matrix := do
  guard (axes.length == bits && axesValid bits axes) .request
  exactWork (Exact.charge (2^bits * (1 + bits)))
  Raw.mapping bits bits ((List.range (2^bits)).map (gather · axes))

private def controlled (child : Matrix) (polarity : Bool) : WorkM Matrix := do
  let dimension := 2 * child.rows
  guard (child.rows == child.cols && Exact.matrixValid dimension dimension) .request
  exactWork (Exact.charge (2 * dimension^2))
  let entries := child.entries.toArray
  lift (arithmetic (Exact.Matrix.make dimension dimension ((List.range (dimension^2)).map fun i =>
    let row := i / dimension
    let col := i % dimension
    if row % 2 != col % 2 then Scalar.zero
    else if (row % 2 == 1) == polarity then
      entries[row / 2 * child.cols + col / 2]?.getD Scalar.zero
    else if row == col then Scalar.one
    else Scalar.zero)))

def phaseAxis (interface : Interface) (target bits : Nat) : WorkM Nat := do
  let owner ← read (interface.inputs.quantum.find? (·.owner == target))
  let axis ← read owner.axes[0]?
  let position := (wires interface.inputs).toList.idxOf axis
  guard (position < bits) .request
  return position

private def phase (interface : Interface) (target j k bits : Nat) : WorkM Matrix := do
  -- The existing exact scalar ring represents eighth roots of unity.
  guard (k ≤ 8 && angleValid j k) .request
  let denominator := 2^k
  guard (j * 8 % denominator == 0) .limit
  let position ← phaseAxis interface target bits
  let step : Semantics.Finite.Step :=
    ⟨[], .monomial [position] [0,1] [0,j * 8 / denominator]⟩
  circuitMatrix [] (Raw.circuit bits [step])

private def legacy : Evaluation Matrix where
  dimensions value := (value.rows,value.cols)
  identity := identity
  route := route
  controlled := controlled
  phase := phase
  compose x y := exactWork (Exact.Matrix.composeWork x y)
  tensor x y := exactWork (Exact.Matrix.tensorWork x y)
  adjoint x := exactWork (Exact.Matrix.adjointWork x)

private def bodyAction {matrix : Type} (ops : Evaluation matrix) (leaf : Reader matrix)
    (definition : Definition) (child : Nat → WorkM matrix) (bits : Nat) : WorkM matrix :=
  match definition.body with
  | .leaf bytes => do
    -- The artifact bounds the stored leaf once. Each actual reader invocation
    -- scans the original bytes again, including through repeated graph edges.
    exactWork (Exact.charge bytes.size)
    leaf bytes definition.interface
  | .rewire map => ops.route bits map.axes.toList
  | .structural _ => ops.route bits (Structural.axisMap definition.interface)
  | .sequence children => do
    children.foldlM (fun actual index => do ops.compose (← child index) actual) (← ops.identity bits)
  | .tensor left right => do ops.tensor (← child left) (← child right)
  | .call index input output => do
    let entered ← ops.compose (← child index) (← ops.route bits input.axes.toList)
    ops.compose (← ops.route bits output.axes.toList) entered
  | .repeatOp count index => do
    let value ← child index
    exactWork (Exact.charge (count+1))
    (List.range count).foldlM (fun actual _ => ops.compose value actual) (← ops.identity bits)
  | .inverse index => do ops.adjoint (← child index)
  | .control index polarity => do ops.controlled (← child index) polarity
  | .dyadicPhase target j k => ops.phase definition.interface target j k bits
  | .computed .. | .observeZ .. | .init0 .. => throw .request

/-- Read the root from the original table, recursively through actual edges.
Charge before reading endpoint fields and materializing children. Recursion
spends fuel as well as shared work, including under a zero repetition. -/
def evaluate {matrix : Type} (ops : Evaluation matrix) (leaf : Reader matrix)
    (artifact : Artifact) (fuel : Nat) : Nat → WorkM matrix :=
  Nat.rec (fun _ => throw .limit) (fun _ child index => do
    let definition ← read artifact.definitions[index]?
    let interface := definition.interface
    exactWork (Exact.charge (16 * (1 + interface.scan + definition.body.charge)))
    let bits := Ports.wireCount interface.inputs
    let outputBits := Ports.wireCount interface.outputs
    exactWork (Exact.charge (16 * (1 + interface.charge + bits^2 + outputBits^2)))
    guard (bits ≤ 6 && outputBits ≤ 6) .limit
    guard (definition.effect == .unitary && bits == outputBits &&
      NodeTyping.quantumOnly interface) .request
    let actual ← bodyAction ops leaf definition child bits
    let (rows,cols) := ops.dimensions actual
    guard (rows == 2^bits && cols == 2^bits) .request
    return actual) fuel

def action (leaf : LeafReader) : Artifact → Nat → Nat → WorkM Matrix :=
  evaluate legacy leaf

/-- The original source supplies the ordered port types and role at each
argument. A zero-width owner still occupies one position in both lists. -/
structure Request where
  root : Nat
  ports : Array Basis
  controls : Array Bool
  deriving Repr

def Request.matches (request : Request) (interface : Interface) : Bool :=
  request.ports.size == request.controls.size && request.controls.any id &&
    request.ports == Structural.types interface.inputs &&
    request.ports == Structural.types interface.outputs

def controlledAxes (roles : Array Bool) (side : Side) : List Nat :=
  let (_,axes) := (roles.toList.zip side.quantum.toList).foldl (fun (offset,axes) (control,port) =>
    (offset + port.axes.size,
      if control then axes ++ (List.range port.axes.size).map (offset + ·) else axes)) (0,[])
  axes

/-- Check the original call's ordered owner forest and the selected
computational coordinates of its reconstructed action. -/
def checkWith {matrix : Type} (ops : Evaluation matrix) (leaf : Reader matrix)
    (checkMatrix : Nat → matrix → List Nat → WorkM Unit)
    (artifact : Artifact) (request : Request) : WorkM matrix := do
  let root ← read artifact.definitions[request.root]?
  exactWork (Exact.charge (16 * (1 + root.interface.scan + request.ports.size + request.controls.size)))
  guard (request.ports.size ≤ 64) .request
  exactWork (Exact.charge (16 * (1 + root.interface.charge +
    request.ports.foldl (fun total basis => total + basis.size) 0)))
  guard (request.matches root.interface) .request
  let actual ← evaluate ops leaf artifact Limits.maxDepth request.root
  checkMatrix (Ports.wireCount root.interface.inputs) actual
    (controlledAxes request.controls root.interface.inputs)
  return actual

def check (leaf : LeafReader) : Artifact → Request → WorkM Matrix :=
  checkWith legacy leaf QleisliKernel.Qirf.ControlAccess.checkMatrix

theorem checkWith_bound {matrix : Type} (ops : Evaluation matrix) (leaf : Reader matrix)
    (checkMatrix : Nat → matrix → List Nat → WorkM Unit) (artifact : Artifact)
    (request : Request) (actual : matrix) (work left : Nat)
    (ok : (checkWith ops leaf checkMatrix artifact request).run work = (.ok actual,left)) :
    ∃ root start middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (evaluate ops leaf artifact Limits.maxDepth request.root).run start = (.ok actual,middle) ∧
      (checkMatrix (Ports.wireCount root.interface.inputs)
        actual (controlledAxes request.controls root.interface.inputs)).run middle = (.ok (),left) := by
  obtain ⟨root,_,found,tail⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,_,tail⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨_,_,_,tail⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨_,_,_,tail⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨_,start,interface,tail⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨matrix,middle,reconstructed,tail⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨_,finish,sector,result⟩ := bind_success _ _ _ _ _ tail
  obtain ⟨same,remaining⟩ := pure_success _ _ _ _ result
  subst actual
  subst finish
  have present : artifact.definitions[request.root]? = some root := by
    have bound := (lift_success _ _ _ _ found).1
    cases h : artifact.definitions[request.root]? <;> simp_all [read,readOption]
  exact ⟨root,start,middle,present,(guard_success _ _ _ _ interface).1,reconstructed,sector⟩

theorem check_bound (leaf : LeafReader) (artifact : Artifact) (request : Request)
    (actual : Matrix) (work left : Nat)
    (ok : (check leaf artifact request).run work = (.ok actual,left)) :
    ∃ root start middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (action leaf artifact Limits.maxDepth request.root).run start = (.ok actual,middle) ∧
      (QleisliKernel.Qirf.ControlAccess.checkMatrix (Ports.wireCount root.interface.inputs)
        actual (controlledAxes request.controls root.interface.inputs)).run middle = (.ok (),left) ∧
      Semantics.ControlAccess.PreservesSectors actual
        (controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨root,start,middle,present,matched,reconstructed,sector⟩ :=
    checkWith_bound _ _ _ _ _ _ _ _ ok
  exact ⟨root,start,middle,present,matched,reconstructed,sector,
    QleisliKernel.Qirf.ControlAccess.checkMatrix_sectors _ _ _ _ _ sector⟩

/-- `fallback` retains `word` if every word run that does not end in `bad` is reproduced
exactly, value or error and remaining work. -/
def Retains {ε α : Type} (bad : ε) (fallback word : ExceptT ε (StateM Nat) α) : Prop :=
  ∀ work, (word.run work).1 ≠ .error bad → fallback.run work = word.run work

/-- Every action retains itself. -/
theorem Retains.refl {ε α : Type} (bad : ε) (action : ExceptT ε (StateM Nat) α) :
    Retains bad action action := fun _ _ => rfl

private theorem run_bind {ε α β : Type} (first : ExceptT ε (StateM Nat) α)
    (next : α → ExceptT ε (StateM Nat) β) (work : Nat) :
    (first >>= next).run work =
      match first.run work with
      | (.error error, left) => (.error error, left)
      | (.ok value, left) => (next value).run left := by
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind]
  cases first work with
  | mk result middle => cases result <;> rfl

/-- Retention passes through a bind whose first action and every continuation retain. -/
theorem Retains.bind {ε α β : Type} {bad : ε} {first first' : ExceptT ε (StateM Nat) α}
    {next next' : α → ExceptT ε (StateM Nat) β}
    (head : Retains bad first first') (tail : ∀ value, Retains bad (next value) (next' value)) :
    Retains bad (first >>= next) (first' >>= next') := by
  intro work premise
  rw [run_bind] at premise
  rw [run_bind, run_bind]
  cases word : first'.run work with
  | mk result middle =>
    rw [word] at premise
    cases result with
    | error error =>
      dsimp only at premise
      have same := head work (by
        rw [word]; intro h; injection h with h; subst h; exact premise rfl)
      rw [same, word]
    | ok value =>
      have same := head work (by rw [word]; intro h; cases h)
      rw [same, word]
      exact tail value middle premise

/-- Retention passes through `List.mapM` when every cell retains. -/
theorem Retains.mapM {ε α β : Type} {bad : ε} (items : List α)
    {cell cell' : α → ExceptT ε (StateM Nat) β}
    (each : ∀ item, Retains bad (cell item) (cell' item)) :
    Retains bad (items.mapM cell) (items.mapM cell') := by
  induction items with
  | nil => exact Retains.refl _ _
  | cons item rest ih =>
    simp only [List.mapM_cons]
    exact Retains.bind (each item) fun _ => Retains.bind ih fun _ => Retains.refl _ _

/-- Retention passes through `List.foldlM` when every step retains. -/
theorem Retains.foldlM {ε α β : Type} {bad : ε} (items : List α)
    {step step' : β → α → ExceptT ε (StateM Nat) β}
    (each : ∀ state item, Retains bad (step state item) (step' state item)) (init : β) :
    Retains bad (items.foldlM step init) (items.foldlM step' init) := by
  induction items generalizing init with
  | nil => exact Retains.refl _ _
  | cons item rest ih =>
    simp only [List.foldlM_cons]
    exact Retains.bind (each init item) ih

/-- Retention passes through `Array.foldlM` when every step retains. -/
theorem Retains.arrayFoldlM {ε α β : Type} {bad : ε} (items : Array α)
    {step step' : β → α → ExceptT ε (StateM Nat) β}
    (each : ∀ state item, Retains bad (step state item) (step' state item)) (init : β) :
    Retains bad (items.foldlM step init) (items.foldlM step' init) := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  exact Retains.foldlM _ each init

/-- Pointwise retention of two evaluations over the same matrix type. -/
structure EvaluationRetains {matrix : Type} (fallback word : Evaluation matrix) : Prop where
  dimensions : fallback.dimensions = word.dimensions
  identity : ∀ bits, Retains Finite.Error.limit (fallback.identity bits) (word.identity bits)
  route : ∀ bits axes, Retains Finite.Error.limit (fallback.route bits axes) (word.route bits axes)
  controlled : ∀ child polarity,
    Retains Finite.Error.limit (fallback.controlled child polarity) (word.controlled child polarity)
  phase : ∀ interface target j k bits,
    Retains Finite.Error.limit (fallback.phase interface target j k bits)
      (word.phase interface target j k bits)
  compose : ∀ x y, Retains Finite.Error.limit (fallback.compose x y) (word.compose x y)
  tensor : ∀ x y, Retains Finite.Error.limit (fallback.tensor x y) (word.tensor x y)
  adjoint : ∀ x, Retains Finite.Error.limit (fallback.adjoint x) (word.adjoint x)

private theorem bodyAction_retains {matrix : Type} {fallback word : Evaluation matrix}
    (ops : EvaluationRetains fallback word) (leaf : Reader matrix) (definition : Definition)
    {child child' : Nat → WorkM matrix}
    (children : ∀ index, Retains Finite.Error.limit (child index) (child' index)) (bits : Nat) :
    Retains Finite.Error.limit (bodyAction fallback leaf definition child bits)
      (bodyAction word leaf definition child' bits) := by
  unfold bodyAction
  split
  · exact Retains.refl _ _
  · exact ops.route _ _
  · exact ops.route _ _
  · exact Retains.bind (ops.identity bits) fun start =>
      Retains.arrayFoldlM _ (fun actual index =>
        Retains.bind (children index) fun value => ops.compose value actual) start
  · exact Retains.bind (children _) fun x => Retains.bind (children _) fun y => ops.tensor x y
  · exact Retains.bind (children _) fun x => Retains.bind (ops.route _ _) fun y =>
      Retains.bind (ops.compose x y) fun entered => Retains.bind (ops.route _ _) fun z =>
        ops.compose z entered
  · exact Retains.bind (children _) fun value => Retains.bind (Retains.refl _ _) fun _ =>
      Retains.bind (ops.identity bits) fun start =>
        Retains.foldlM _ (fun actual _ => ops.compose value actual) start
  · exact Retains.bind (children _) fun value => ops.adjoint value
  · exact Retains.bind (children _) fun value => ops.controlled value _
  · exact ops.phase _ _ _ _ _
  · exact Retains.refl _ _
  · exact Retains.refl _ _
  · exact Retains.refl _ _

/-- The shared traversal retains the word evaluation when every operation retains it. -/
theorem evaluate_retains {matrix : Type} {fallback word : Evaluation matrix}
    (ops : EvaluationRetains fallback word) (leaf : Reader matrix) (artifact : Artifact)
    (fuel index : Nat) :
    Retains Finite.Error.limit (evaluate fallback leaf artifact fuel index)
      (evaluate word leaf artifact fuel index) := by
  induction fuel generalizing index with
  | zero => exact Retains.refl _ _
  | succ fuel ih =>
    refine Retains.bind (Retains.refl _ _) fun definition => ?_
    refine Retains.bind (Retains.refl _ _) fun _ => ?_
    refine Retains.bind (Retains.refl _ _) fun _ => ?_
    refine Retains.bind (Retains.refl _ _) fun _ => ?_
    refine Retains.bind (Retains.refl _ _) fun _ => ?_
    refine Retains.bind (bodyAction_retains ops leaf definition (fun index => ih index) _)
      fun actual => ?_
    rw [ops.dimensions]
    exact Retains.refl _ _

/-- The control-sector check retains the word evaluation when every operation retains it. -/
theorem checkWith_retains {matrix : Type} {fallback word : Evaluation matrix}
    (ops : EvaluationRetains fallback word) (leaf : Reader matrix)
    (checkMatrix : Nat → matrix → List Nat → WorkM Unit) (artifact : Artifact)
    (request : Request) :
    Retains Finite.Error.limit (checkWith fallback leaf checkMatrix artifact request)
      (checkWith word leaf checkMatrix artifact request) := by
  refine Retains.bind (Retains.refl _ _) fun root => ?_
  refine Retains.bind (Retains.refl _ _) fun _ => ?_
  refine Retains.bind (Retains.refl _ _) fun _ => ?_
  refine Retains.bind (Retains.refl _ _) fun _ => ?_
  refine Retains.bind (Retains.refl _ _) fun _ => ?_
  exact Retains.bind (evaluate_retains ops leaf artifact _ _) fun _ => Retains.refl _ _

end QleisliKernel.Hierarchical.ControlAccess
