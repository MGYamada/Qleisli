import QleisliKernel.Qirf

/-! Typed stages of actual QIRF acceptance, retaining the original root and equation.
No host result or producer success flag is an input.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.Validity
open Semantics.Exact Semantics.Finite Semantics.Observation Finite

private def rootBasisTree (basis : Basis) : Bool :=
  basis.foldl (fun (pending : Option (List Nat)) atom => do
    let depth :: rest ← pending | none
    if depth > 64 then none else
    match atom with
    | .unit | .bit | .bits _ => some rest
    | .pair => some ((depth+1) :: (depth+1) :: rest)
    | .tuple n =>
      if n < 3 || n > 4096 then none else some (List.replicate n (depth+1) ++ rest))
      (some [1]) == some []

/-- Historical twelve-bit basis type profile for fixed transport comparisons. -/
def rootBasis (basis : Basis) : Bool :=
  basis.length ≤ 4096 && width basis ≤ 12 && rootBasisTree basis

/-- The structural root checks the represented width sum. Its actual ordered
ports are independently checked and must match both retained width sums. -/
def structuralRootBasis (basis : Basis) : Bool :=
  basis.length ≤ 4096 && width basis ≤ 4294967295 && rootBasisTree basis

/-- Historical square-interface predicate retained for the fixed Basis
representation transport. It is not the production interface gate. -/
def interfaceValid (artifact : Qirf.Artifact) (program : Program) : Bool :=
  match artifact.rootInterface with
  | none => true
  | some (input,output) =>
    rootBasis input && rootBasis output && program.effect == .unitary &&
    program.classicalInputs.isEmpty && program.classicalOutputs.isEmpty &&
    program.inputs.length == 1 && program.outputs.length == 1 &&
    ((program.inputs[0]?).map fun port =>
      port.bits == width input && port.bits == width output).getD false

/-- Current structural gate binds the two ports independently. Original-body
ownership and scope still come from the same independent verification. -/
def portInterfaceValid (artifact : Qirf.Artifact) (program : Program) : Bool :=
  match artifact.rootInterface with
  | none => true
  | some (input,output) =>
    structuralRootBasis input && structuralRootBasis output &&
    (program.effect == .unitary || program.effect == .iso) &&
    program.classicalInputs.isEmpty && program.classicalOutputs.isEmpty &&
    program.inputs.length == 1 && program.outputs.length == 1 &&
    ((program.inputs[0]?).map (fun port => port.bits == width input)).getD false &&
    -- The literal reader retains the actual output owner, including Unit.
    -- Equal input/output widths cannot describe a rectangular interface.
    ((Semantics.Observation.read program).map fun prepared =>
      match prepared.state.live with
      | [port] => program.outputs == [port.token] && port.bits == width output
      | _ => false).getD false

structure Request where
  signature : Basis
  target : Target
  sources : Option (Array (String × String))

/-- A result is data produced by checking, not a supplied certificate. Its
correctness is established separately from the executable acceptance path. -/
structure Root where
  receipts : Slots
  dependencies : List Dependency
  program : Program
  checked : Raw.Observation.Checked

structure Equation where
  target : Program
  actual : Matrix

structure Checked where
  root : Root
  equation : Option Equation

def sourcesUsed (artifact : Qirf.Artifact) : Bool :=
  let used := artifact.entries.foldl (fun used entry =>
    entry.sources.foldl (fun used index => used.set! index true) used)
    (Array.replicate artifact.sources.size false)
  used.all id

def sourcesUsedWithSources (artifact : Qirf.Artifact) (extra : List (String × String)) : Bool :=
  (sourceUses artifact extra).all id

/-- The same actual graph, original root and independent event reader. Only
source-row coverage is parameterized; the carrier profile derives exact rows
from checked original nominal declarations rather than a supplied flag. -/
def checkRootFromRoots (artifact : Qirf.Artifact) (order : Array Nat)
    (extra : List (String × String)) (roots : List Nat) (profile : WorkProfile := .ordinary) : WorkM Root := do
  let receipts ← checkGraphReceiptsFromRoots artifact order extra roots profile
  let dependencies := (before receipts).map Semantics.ObservingFunction.Receipt.dependency
  guard (sourcesUsedWithSources artifact extra)
  let program ← lift (readOption artifact.programs[artifact.root]?)
  let checked ← Raw.Observation.verify dependencies program
  guard (portInterfaceValid artifact program) .request
  return ⟨receipts,dependencies,program,checked⟩

/-- Existing requests retain exactly the original main-root subject. -/
def checkRootWithSources (artifact : Qirf.Artifact) (order : Array Nat)
    (extra : List (String × String)) : WorkM Root :=
  checkRootFromRoots artifact order extra [artifact.root]

/-- Ordinary checking retains strict evidence-only source use. -/
def checkRoot (artifact : Qirf.Artifact) (order : Array Nat) : WorkM Root :=
  checkRootWithSources artifact order []

/-- Retain both original requested semantics and the reconstructed operator.
Equality checking and whole-space unitarity still execute before returning. -/
def checkRequested (artifact : Qirf.Artifact) (dependencies : List Dependency)
    (program : Program) (request : Request) : WorkM Equation := do
  guard (artifact.rootInterface == some (request.signature,request.signature)) .request
  guard (request.sources.isNone || request.sources == some artifact.sources) .request
  guard (Raw.BranchFunction.preflight request.signature program) .limit
  let target ← meaningProgram request.signature request.target
  let actual ← Raw.BranchFunction.reconstruct dependencies program
  let required ← Raw.BranchFunction.reconstruct [] target
  exactWork (Exact.charge actual.entries.length)
  guard (actual == required) .equation
  wholeSpace actual
  return ⟨target,actual⟩

/-- The single production acceptance path; callers cannot inject stage results. -/
def check (artifact : Qirf.Artifact) (order : Array Nat)
    (request : Option Request) : WorkM Checked := do
  let root ← checkRoot artifact order
  let equation ← match request with
    | none => pure none
    | some request => do
      let equation ← checkRequested artifact root.dependencies root.program request
      pure (some equation)
  return ⟨root,equation⟩

end QleisliKernel.Qirf.Validity
