import Protocol.SourceJudgment

/-! Finite structural evidence for the already checked QLR1 caller. Every
interval is half open in one literal block. At a call the event index, not
the callee name or the program index, identifies the new instance.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.StructuralLowering
open SourceTypes SourceEffectClosure GenericTypeTrace

inductive Port where
  | quantum (token : Nat)
  | classical (id : Nat)
  deriving BEq, DecidableEq, Repr

abbrev Ports := List Port

/-- Preserve the original value tree until the final pattern component
is bound. Flattened ports alone do not determine tuple boundaries. -/
structure Operand where
  value : GenericValues.Value
  ports : Ports
  deriving BEq, DecidableEq, Repr

abbrev Environment := List (String × Operand)

structure Actuals where
  naturals : List (String × Nat) := []
  providers : List (String × DefId) := []
  deriving BEq, DecidableEq, Repr

structure Frame where
  declaration : DefId
  caller : Option Nat := none
  actuals : Actuals := {}
  iterations : List Nat := []
  deriving BEq, DecidableEq, Repr

structure Site where
  frame : Frame
  path : List Nat
  span : SourceSpan
  deriving BEq, DecidableEq, Repr

inductive Kind where
  | primitive (name : String)
  | invoke (declaration : DefId) (actuals : Actuals)
  | provider (formal : String) (declaration : DefId) (entry implementation specification : Nat)
  | transformed (access : SourceRuntimeTransformSyntax.Access) (formal : Option String)
      (declaration : DefId) (entry implementation specification : Nat)
  | inversePhase (declaration : DefId)
  | access (primitive owner : String) (control : Bool)
  | workspace (dirty : Bool)
  | workspaceUse (step : Nat)
  | staticChoice (chosen : Bool)
  | fold (start stop : Nat)
  | coherent (keyword : String)
  | arm (one : Bool) (callee : Option DefId) (stepsBefore stepsAfter : Nat)
  | conditional
  deriving BEq, DecidableEq, Repr

structure Block where
  program : Nat
  branches : List (Nat × Bool) := []
  deriving BEq, DecidableEq, Repr

structure Event where
  site : Site
  kind : Kind
  block : Block
  start : Nat
  stop : Nat
  inputs : Ports
  outputs : Ports
  deriving BEq, DecidableEq, Repr

inductive Failure where
  | source (reason : SourceJudgment.Error)
  | unsupported | capacity | missing | invalid
  deriving BEq, DecidableEq, Repr

structure Stream where
  block : Block
  offset : Nat := 0
  pending : List Semantics.Observation.Op

structure State where
  cursor : Stream
  remaining : Nat
  events : Array Event := #[]
  programs : List Nat := []
  entries : List Nat := []

abbrev ReadM := StateT State (Except Failure)

/-- Charge visits, calls, dispatch steps and every literal instruction.
The source and graph limits bound each local lookup separately. -/
def tick : ReadM Unit := do
  let state ← get
  if state.remaining == 0 then throw .capacity
  set {state with remaining := state.remaining - 1}

def require (ok : Bool) : ReadM Unit := do
  if !ok then throw .invalid

def instruction : ReadM Semantics.Observation.Op := do
  tick
  let cursor := (← get).cursor
  let op :: rest := cursor.pending | throw .invalid
  modify fun s => {s with cursor := {cursor with pending := rest,offset := cursor.offset + 1}}
  return op

def atSite (frame : Frame) (path : List Nat) (tokens : List LocatedToken) : ReadM Site := do
  let some first := tokens.head? | throw .invalid
  let some last := tokens.getLast? | throw .invalid
  return ⟨frame,path,⟨first.span.startByte,last.span.endByte⟩⟩

/-- Reserve a caller index before reading its body. Nothing is returned
until every child and the closing interval have also been checked. -/
def intervalWith {α : Type} (ports : α → Ports) (site : Site) (kind : Kind) (inputs : Ports)
    (body : Nat → ReadM α) : ReadM α := do
  tick
  let s ← get
  let i := s.events.size
  let event : Event := ⟨site,kind,s.cursor.block,s.cursor.offset,s.cursor.offset,inputs,[]⟩
  set {s with events := s.events.push event}
  let outputs ← body i
  let finished ← get
  require (finished.cursor.block == event.block && finished.cursor.offset ≥ event.start)
  if h : i < finished.events.size then
    set {finished with events := finished.events.set i {event with stop := finished.cursor.offset,outputs := ports outputs} h}
    return outputs
  else throw .invalid

def interval := intervalWith (fun p : Ports => p)

def oneName : QuantumMoves.Term → ReadM String
  | [.name name] => pure name
  | _ => throw .unsupported

def moved (env : Environment) (term : QuantumMoves.Term) : ReadM Operand := do
  let name ← oneName term
  let some ports := env.lookup name | throw .invalid
  return ports

/-- A classical Unit consumes no slot. A quantum Unit consumes exactly one.
Check the port kind of every leaf before advancing to the next component. -/
private def takePorts (value : GenericValues.Value) (ports : Ports) :
    Except Failure (Ports × Ports) := do
  let mut rest := ports
  let mut taken := []
  for atom in value do
    match atom with
    | .tuple _ | .ordinary [.fixed .unit] | .ordinary [.fixed (.record _ [])] => pure ()
    | .owner _ =>
      let .quantum token :: tail := rest | throw .invalid
      taken := Port.quantum token :: taken
      rest := tail
    | .ordinary [.fixed .bit] | .ordinary [.fixed (.record _ [_]),.fixed .bit] =>
      let .classical id :: tail := rest | throw .invalid
      taken := Port.classical id :: taken
      rest := tail
    | _ => throw .unsupported
  return (taken.reverse,rest)

def bindPattern (env : Environment) (pattern : QuantumMoves.Term) (input : Operand) :
    Except Failure Environment := do
  let mut value := input.value
  let mut ports := input.ports
  let mut bindings := []
  for part in pattern do
    match part with
    | .tuple 0 =>
      let .ordinary [.fixed .unit] :: tail := value | throw .invalid
      value := tail
    | .tuple n =>
      let .tuple arity :: tail := value | throw .invalid
      if n != arity then throw .invalid
      value := tail
    | .name _ | .wildcard =>
      let .ok (selected,tail) := GenericValues.splitValue value | throw .invalid
      let (selectedPorts,remaining) ← takePorts selected ports
      if let .name name := part then
        bindings := (name,Operand.mk selected selectedPorts) :: bindings
      else if GenericValues.hasOwner selected then throw .invalid
      value := tail
      ports := remaining
  if !value.isEmpty || !ports.isEmpty then throw .invalid
  return bindings.reverse ++ env

def parameters {src} (body : BodyRecord src) (args : List Ports) : ReadM Environment := do
  let .ok patterns := ParameterPatterns.read body.definition.original.envelope | throw .invalid
  require (patterns.length == args.length && args.length == body.definition.parameters.length)
  (patterns.zip (body.definition.parameters.zip args)).foldlM (fun env (pattern,value,ports) => do
    let .ok term := QuantumMoves.parsePattern 65 pattern | throw .unsupported
    liftM (bindPattern env term ⟨value,ports⟩)) []

def definition {s} (d : SourceJudgment.Derivation s) (id : DefId) : ReadM (BodyRecord s.sources) := do
  let some b := d.catalogue.records.find? (fun b => b.id == id) | throw .invalid
  return b

def named {s} (d : SourceJudgment.Derivation s) (caller : DefId)
    (written : List LocatedToken) : ReadM (Option (DefId × Actuals)) := do
  let matchesFound := d.rows.filterMap fun
    | .application owner target tokens _ ns ops =>
      if owner == caller && tokens == written then some (target,ns,ops) else none
    | _ => none
  if matchesFound.isEmpty then return none
  let [(target,ns,ops)] := matchesFound | throw .invalid
  let b ← definition d target
  let mut bindings : Actuals := {}
  for f in b.definition.original.header.formals do
    let key : Semantics.SymbolicBasis.Parameter := ⟨target.1,target.2,f.ordinal⟩
    match f.kind with
    | .natural =>
      let some n := ns.lookup key | throw .invalid
      require (n.constant ≥ 0 && n.constant ≤ 4294967295 && n.coefficients.all (· == 0))
      bindings := {bindings with naturals := bindings.naturals ++ [(f.name,n.constant.toNat)]}
    | .operation ["Bit"] | .operation ["Bit",",",_] =>
      let some provider := ops.lookup key | throw .invalid
      bindings := {bindings with providers := bindings.providers ++ [(f.name,provider)]}
    | _ => throw .unsupported
  return some (target,bindings)

def literal (name : String) (args : List Ports) : ReadM Ports := do
  match name,args with
  | "unit",[[]] =>
    let .pure (.packUnit out) ← instruction | throw .invalid
    return [.quantum out]
  | "finish",[[.quantum q]] =>
    let .pure (.unpackUnit a) ← instruction | throw .invalid
    require (q == a)
    return []
  | "global_phase_eighth",[[.quantum q]] =>
    let .pure (.applyUnitary a b [⟨[],.monomial [] [0] [1]⟩]) ← instruction | throw .invalid
    require (q == a)
    return [.quantum b]
  | "h",[[.quantum q]] =>
    let .pure (.gate .h a out) ← instruction | throw .invalid
    require (q == a)
    return [.quantum out]
  | "cnot",[[.quantum c],[.quantum q]] =>
    let .pure (.cnot a b x y) ← instruction | throw .invalid
    require (c == a && q == b)
    return [.quantum x,.quantum y]
  | "join",[[.quantum a],[.quantum b]] =>
    let .pure (.join x y out) ← instruction | throw .invalid
    require (a == x && b == y)
    return [.quantum out]
  | "measure_z",[[.quantum q]] =>
    let .measure a out ← instruction | throw .invalid
    require (q == a)
    return [.classical out]
  | "discard",[[.quantum q]] =>
    let .discard a ← instruction | throw .invalid
    require (q == a)
    return []
  | _,_ => throw .unsupported

end QleisliKernel.Protocol.StructuralLowering
