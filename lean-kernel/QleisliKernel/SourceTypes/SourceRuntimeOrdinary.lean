import QleisliKernel.SourceTypes.SourceRuntimeValues
import QleisliKernel.SourceTypes.AccessSyntax

/-! Owner-free ordinary access arguments and symbolic result extraction against the
independent ordinary valuation. Source body generation, actual SSA/measurement/phi
correspondence and complete native instrument equations remain separate checked obligations.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceRuntimeOrdinary
open QleisliKernel
open Semantics.SourceOrdinary
open SourceRuntimeValues (Environment)

/-- The original slot is an empty group or a single lexical name. A name
copies the exact symbolic Unit value, retaining the complete environment. -/
inductive UnitSource (tokens : List LocatedToken) (environment : Environment) where
  | literal (written : CallSyntax.CheckedGroup tokens) (empty : written.group.arguments = [])
  | bound (token : LocatedToken) (original : tokens = [token])
      (name : String) (parsed : QuantumMoves.parse 65 [token.text] = .ok [.name name])
      (expression : Expression)
      (copied : SourceRuntimeValues.take name environment =
        .ok ([.ordinary [.unit] expression],environment))

def UnitSource.expression {tokens environment} : UnitSource tokens environment → Expression
  | .literal .. => .unit
  | .bound _ _ _ _ expression _ => expression

def UnitSource.value {tokens environment} (source : UnitSource tokens environment) : Value :=
  [.ordinary [.unit] source.expression]

@[simp] theorem UnitSource.typeOf_value {tokens environment} (source : UnitSource tokens environment) :
    SourceRuntimeValues.typeOf source.value = Semantics.RuntimeType.ordinary [.unit] := rfl

@[simp] theorem UnitSource.valueOwners_value {tokens environment} (source : UnitSource tokens environment) :
    SourceRuntimeValues.valueOwners source.value = [] := rfl

@[simp] theorem UnitSource.ordinary_value {tokens environment} (source : UnitSource tokens environment) :
    SourceRuntimeValues.ordinary source.value = [([.unit],source.expression)] := rfl

theorem UnitSource.argument_owners {tokens environment} (source : UnitSource tokens environment)
    (before after : List Value) :
    (before ++ source.value :: after).flatMap SourceRuntimeValues.valueOwners =
      before.flatMap SourceRuntimeValues.valueOwners ++ after.flatMap SourceRuntimeValues.valueOwners := by
  simp

theorem UnitSource.argument_ordinary {tokens environment} (source : UnitSource tokens environment)
    (before after : List Value) :
    (before ++ source.value :: after).flatMap SourceRuntimeValues.ordinary =
      before.flatMap SourceRuntimeValues.ordinary ++
        ([.unit],source.expression) :: after.flatMap SourceRuntimeValues.ordinary := by
  simp

inductive AccessOrdinarySource (permitsBit : Bool) (tokens : List LocatedToken) (environment : Environment) where
  | unit (source : UnitSource tokens environment)
  | bit (token : LocatedToken) (original : tokens = [token])
      (name : String) (parsed : QuantumMoves.parse 65 [token.text] = .ok [.name name])
      (allowed : permitsBit = true) (expression : Expression)
      (copied : SourceRuntimeValues.take name environment =
        .ok ([.ordinary [.bit] expression],environment))

def AccessOrdinarySource.value {permitsBit tokens environment} :
    AccessOrdinarySource permitsBit tokens environment → Value
  | .unit source => source.value
  | .bit _ _ _ _ _ expression _ => [.ordinary [.bit] expression]

/-- A lexical Bit copies the original symbolic expression without evaluating a
new operand. The caller must meter the tokens and lexical environment. -/
def readAccessOrdinary (permitsBit : Bool) (tokens : List LocatedToken) (environment : Environment) :
    Except String (AccessOrdinarySource permitsBit tokens environment) := do
  match ← AccessSyntax.readUnitSyntax tokens with
  | .literal written empty => return .unit (.literal written empty)
  | .bound token original name parsed =>
    match copied : SourceRuntimeValues.take name environment with
    | .ok ([.ordinary basis expression],remaining) =>
      if unchanged : remaining = environment then
        if unit : basis = [.unit] then
          return .unit (.bound token original name parsed expression (by simpa only [unit,unchanged] using copied))
        else if bit : permitsBit = true ∧ basis = [.bit] then
          return .bit token original name parsed bit.1 expression (by simpa only [bit.2,unchanged] using copied)
        else throw "original name does not hold an allowed ordinary access argument"
      else throw "ordinary access argument changed its lexical environment"
    | _ => throw "original name does not hold an allowed ordinary access argument"

def readUnit (tokens : List LocatedToken) (environment : Environment) :
    Except String (UnitSource tokens environment) := do
  match ← readAccessOrdinary false tokens environment with
  | .unit source => return source
  | .bit _ _ _ _ allowed _ _ => nomatch allowed

def readAtom (values : Valuation) : Atom → Except String ResultAtom
  | .owner owner => pure (.owner owner)
  | .tuple arity => pure (.tuple arity)
  | .ordinary basis expression => do
    let some ordinal := evaluate values expression | throw "undefined original ordinary value"
    let some dimension := Semantics.FiniteCarrier.dimension basis | throw "invalid original ordinary type"
    if ordinal < dimension then pure (.ordinary basis ordinal)
    else throw "ordinary result outside its exact logical carrier"

def extract (values : Valuation) (value : Value) : Except String Result :=
  value.mapM (readAtom values)

/-- A callee valuation induced by actual caller expressions and owner roles.
Measurement identities keep their original site and the complete caller path;
no SSA number or produced history table defines this valuation. -/
def calledValuation (values : Valuation) (site : Site)
    (owners : List Semantics.SourceOwners.Owner)
    (inputs : List (Semantics.FiniteCarrier.Basis × Expression)) : Valuation :=
  { inputs := fun ordinal => do
      let (_,expression) ← inputs[ordinal]?
      evaluate values expression
    basisInputs := values.basisInputs
    measured := fun origin calls owner =>
      match SourceRuntimeValues.mappedOwner owners owner with
      | .error _ => none
      | .ok actual => values.measured origin (site :: calls) actual }

/-- Actual executable source expression transport agrees with independent
valuation substitution. This is a call-value lemma, not source AST lowering or
agreement with native SSA, code-space maps or complete instruments. -/
theorem expressionTransport_reference (values : Valuation) (site : Site)
    (owners : List Semantics.SourceOwners.Owner)
    (inputs : List (Semantics.FiniteCarrier.Basis × Expression)) (expression result : Expression)
    (transported : SourceRuntimeValues.expressionTransport site owners inputs expression = .ok result) :
    evaluate values result = evaluate (calledValuation values site owners inputs) expression := by
  induction expression generalizing result
  all_goals
    rw [SourceRuntimeValues.expressionTransport_unfold] at transported
    dsimp only [SourceRuntimeValues.transportStep] at transported
    conv => rhs; rw [evaluate_unfold]
    dsimp only [evaluateStep]
  case input ordinal =>
    cases selected : inputs[ordinal]? with
    | none => simp [selected] at transported
    | some input =>
      obtain ⟨basis,actual⟩ := input
      simp only [selected] at transported
      cases transported
      simp only [calledValuation,selected,bind,Option.bind]
  case basisInput ordinal =>
    cases transported
    rw [evaluate_unfold]
    rfl
  case unit => cases transported; rw [evaluate_unfold]; rfl
  case bit bit => cases transported; rw [evaluate_unfold]; rfl
  case ordinal ordinal => cases transported; rw [evaluate_unfold]; rfl
  case measured origin calls owner =>
    cases found : SourceRuntimeValues.mappedOwner owners owner with
    | error error =>
      simp only [found] at transported
      change (Except.error error : Except String Expression) = .ok result at transported
      cases transported
    | ok actual =>
      simp only [found] at transported
      cases transported
      rw [evaluate_unfold]
      simp only [evaluateStep,calledValuation,found]
  case project value ordinal _ih =>
    cases read : SourceRuntimeValues.expressionTransport site owners inputs value with
    | error error =>
      simp only [read] at transported
      change (Except.error error : Except String Expression) = .ok result at transported
      cases transported
    | ok actual =>
      simp only [read] at transported
      cases transported
      rw [evaluate_unfold]
      rfl
  case field stride dimension value ih =>
    cases read : SourceRuntimeValues.expressionTransport site owners inputs value with
    | error error =>
      simp only [read] at transported
      change (Except.error error : Except String Expression) = .ok result at transported
      cases transported
    | ok actual =>
      simp only [read] at transported
      cases transported
      rw [evaluate_unfold]
      simp only [evaluateStep,ih actual read]
  case equalsOrdinal ordinal value ih =>
    cases read : SourceRuntimeValues.expressionTransport site owners inputs value with
    | error error =>
      simp only [read] at transported
      change (Except.error error : Except String Expression) = .ok result at transported
      cases transported
    | ok actual =>
      simp only [read] at transported
      cases transported
      rw [evaluate_unfold]
      simp only [evaluateStep,ih actual read]
  case not value ih =>
    cases read : SourceRuntimeValues.expressionTransport site owners inputs value with
    | error error =>
      simp only [read] at transported
      change (Except.error error : Except String Expression) = .ok result at transported
      cases transported
    | ok actual =>
      simp only [read] at transported
      cases transported
      rw [evaluate_unfold]
      simp only [evaluateStep,ih actual read]
  case combine stride first second firstIH secondIH =>
    cases firstRead : SourceRuntimeValues.expressionTransport site owners inputs first with
    | error error => simp [firstRead,bind,Except.bind] at transported
    | ok a =>
      cases secondRead : SourceRuntimeValues.expressionTransport site owners inputs second with
      | error error => simp [firstRead,secondRead,bind,Except.bind] at transported
      | ok b =>
        simp only [firstRead,secondRead] at transported
        cases transported
        rw [evaluate_unfold]
        simp only [evaluateStep,firstIH a firstRead,secondIH b secondRead]
  case xor first second firstIH secondIH =>
    cases firstRead : SourceRuntimeValues.expressionTransport site owners inputs first with
    | error error => simp [firstRead,bind,Except.bind] at transported
    | ok a =>
      cases secondRead : SourceRuntimeValues.expressionTransport site owners inputs second with
      | error error => simp [firstRead,secondRead,bind,Except.bind] at transported
      | ok b =>
        simp only [firstRead,secondRead] at transported
        cases transported
        rw [evaluate_unfold]
        simp only [evaluateStep,firstIH a firstRead,secondIH b secondRead]
  case and first second firstIH secondIH =>
    cases firstRead : SourceRuntimeValues.expressionTransport site owners inputs first with
    | error error => simp [firstRead,bind,Except.bind] at transported
    | ok a =>
      cases secondRead : SourceRuntimeValues.expressionTransport site owners inputs second with
      | error error => simp [firstRead,secondRead,bind,Except.bind] at transported
      | ok b =>
        simp only [firstRead,secondRead] at transported
        cases transported
        rw [evaluate_unfold]
        simp only [evaluateStep,firstIH a firstRead,secondIH b secondRead]
  case choose condition thenValue elseValue conditionIH thenIH elseIH =>
    cases conditionRead : SourceRuntimeValues.expressionTransport site owners inputs condition with
    | error error => simp [conditionRead,bind,Except.bind] at transported
    | ok selected =>
      cases thenRead : SourceRuntimeValues.expressionTransport site owners inputs thenValue with
      | error error => simp [conditionRead,thenRead,bind,Except.bind] at transported
      | ok a =>
        cases elseRead : SourceRuntimeValues.expressionTransport site owners inputs elseValue with
        | error error => simp [conditionRead,thenRead,elseRead,bind,Except.bind] at transported
        | ok b =>
          simp only [conditionRead,thenRead,elseRead] at transported
          cases transported
          rw [evaluate_unfold]
          simp only [evaluateStep,conditionIH selected conditionRead,thenIH a thenRead,elseIH b elseRead]

theorem readAtom_sound (values : Valuation) (atom : Atom) (result : ResultAtom)
    (read : readAtom values atom = .ok result) : AtomEvaluates values atom result := by
  cases atom with
  | owner owner => cases read; exact .owner owner
  | tuple arity => cases read; exact .tuple arity
  | ordinary basis expression =>
    cases computed : evaluate values expression with
    | none => simp [readAtom,computed] at read
    | some ordinal =>
      cases finite : Semantics.FiniteCarrier.dimension basis with
      | none => simp [readAtom,computed,finite] at read
      | some dimension =>
        by_cases inside : ordinal < dimension
        · simp only [readAtom,computed,finite,inside,ite_true] at read
          cases read
          exact .ordinary basis expression ordinal dimension computed finite inside
        · simp [readAtom,computed,finite,inside] at read

theorem extract_sound (values : Valuation) (value : Value) (result : Result)
    (read : extract values value = .ok result) : Evaluates values value result := by
  change value.mapM (readAtom values) = .ok result at read
  induction value generalizing result with
  | nil =>
    simp only [List.mapM_nil] at read
    cases read
    exact .nil
  | cons atom rest ih =>
    simp only [List.mapM_cons] at read
    cases headRead : readAtom values atom with
    | error error => simp [headRead,bind,Except.bind] at read
    | ok head =>
      cases tailRead : rest.mapM (readAtom values) with
      | error error => simp [headRead,tailRead,bind,Except.bind] at read
      | ok tail =>
        simp only [headRead,tailRead,bind,Except.bind] at read
        have same : head :: tail = result := by
          exact Except.ok.inj read
        subst result
        exact .cons (readAtom_sound values atom head headRead) (ih tail tailRead)

end QleisliKernel.SourceTypes.SourceRuntimeOrdinary
