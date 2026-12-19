import QleisliKernel.SourceTypes.LexicalNatural
import QleisliKernel.SourceTypes.CallName
import QleisliKernel.SourceTypes.MemberFields
import QleisliKernel.SourceTypes

/-! Exact original lookup rows for actual Nat expressions and transitive
helper dependencies. An unused/global helper scan supplies no row permission;
only original expression calls and their original dependencies contribute.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.NaturalRows
open Finite Semantics.SourceNatural

private def route (sources : Sources) (caller : String) (path : Path) (key : NaturalCatalog.Key) :
    WorkM (List (String × String)) := do
  let resolution ← CallName.resolve sources caller (path.intersperse "::")
  guard (resolution.result.moduleName == key.moduleName &&
    resolution.result.declaration.name == key.declarationName &&
    resolution.result.declaration.kind == "static-fn") .request
  pure (ResolutionProvenance.sourceRows resolution.result)

def bindings (sources : Sources) (caller : String) (entries : List NaturalHelpers.Entry)
    (original : List (Path × NaturalCatalog.Key)) : WorkM (List (String × String)) := do
  if original.isEmpty then return []
  let direct ← original.mapM fun (path,key) => route sources caller path key
  let (needed,processed,rows) ← entries.foldlM (fun (needed,processed,rows) entry => do
    let key := entry.original.key
    exactWork (Exact.charge ((key.moduleName.utf8ByteSize+key.declarationName.utf8ByteSize+1)*
      (needed.length+processed.length+1)))
    if !needed.contains key then pure (needed,processed,rows) else do
      guard (!processed.contains key) .request
      let paths ← entry.original.calls.mapM fun (path,key) => route sources entry.original.key.moduleName path key
      pure (entry.original.calls.map (·.2) ++ needed,key :: processed,
        rows ++ [(entry.original.key.moduleName,entry.original.source)] ++ paths.flatten))
    (original.map (·.2),[],direct.flatten)
  exactWork (Exact.charge ((needed.length+1)*(processed.length+1)))
  guard (needed.all processed.contains) .request
  pure rows

def expression (sources : Sources) (caller : String) (entries : List NaturalHelpers.Entry)
    (scope : List String) (original : Expr) : WorkM (List (String × String)) := do
  let calls ← LexicalNatural.originalBindings sources caller entries scope original
  bindings sources caller entries calls

/-- Original finite type readers admit Bits widths as Nat expressions. This
separate dependency pass retains their helper paths without changing the
complete type tree or treating an unused global helper as a query. -/
def typeTokens (sources : Sources) (caller : String) (entries : List NaturalHelpers.Entry)
    (scope : List String) : Nat → List String → WorkM (List (String × String)) :=
  Nat.rec (fun tokens => if tokens.isEmpty then pure [] else throw .limit)
    (fun _ next tokens => do
      match tokens with
      | "Bits" :: "<" :: rest =>
        let (width,ending) := rest.span (· != ">")
        let ">" :: tail := ending | throw .request
        exactWork (Exact.charge (32*(width.length+1)))
        let original ← lift ((NaturalSyntax.read width).mapError fun _ => .request)
        let rows ← expression sources caller entries scope original
        return rows ++ (← next tail)
      | _ :: rest => next rest
      | [] => pure [])

private def declarationRows (sources : Sources) (entries : List NaturalHelpers.Entry)
    (owner source : String) (declaration : Declaration) : WorkM (List (String × String)) := do
  let helpers ← if declaration.kind == "struct" then
    typeTokens sources owner entries [] (declaration.body.length+1) declaration.body
    else pure []
  pure ((owner,source) :: helpers)

private def ownerRows (sources : Sources) (owner : String) : Sources :=
  (sources.toList.filter (fun row => row.1 == owner)).toArray

/-- Original lookup inspects only the named module. Filtering preserves
missing and ambiguous bindings as well as every successful declaration. -/
theorem lookup_ownerRows (sources : Sources) (owner name : String) :
    lookup (ownerRows sources owner) owner name = lookup sources owner name := by
  simp [lookup,originalBinding,ownerRows,List.filter_filter]

private def originDeclaration (sources : Sources) (origin : Semantics.FiniteCarrier.Origin) :
    WorkM Declaration := do
  -- Scan module names, retaining every match. Repeated owners are ambiguous
  -- even if both copies have identical bytes. Only one body is ever parsed.
  exactWork (Exact.charge (8*((sources.toList.map fun row => row.1.utf8ByteSize+1).sum+
    (sources.size+1)*(origin.moduleName.utf8ByteSize+1))))
  let selected := ownerRows sources origin.moduleName
  let [(_,source)] := selected.toList | throw .request
  exactWork (Exact.charge (8*(source.utf8ByteSize+origin.source.utf8ByteSize+1)))
  guard (source == origin.source) .request
  exactWork (Exact.charge (32*(source.utf8ByteSize+origin.moduleName.utf8ByteSize+
    origin.declarationName.utf8ByteSize+1)))
  let (_,declaration) ← lift ((lookup selected origin.moduleName origin.declarationName).mapError fun _ => .request)
  pure declaration

/-- Nominal fields use their own original closed scope. Exact source origins
in an already checked type forest identify those declarations; only actual
field-width helper calls and their dependency routes contribute rows. -/
def nominalOrigins (sources : Sources) (entries : List NaturalHelpers.Entry)
    (basis : Semantics.FiniteCarrier.Basis) : WorkM (List (String × String)) := do
  let rows ← basis.mapM fun atom => do
    let origin := match atom with
      | .enumeration origin _ | .record origin _ => some origin
      | _ => none
    match origin with
    | none => pure []
    | some origin =>
      let declaration ← originDeclaration sources origin
      let expected := match atom with | .record .. => "struct" | _ => "enum"
      guard (declaration.kind == expected) .request
      declarationRows sources entries origin.moduleName origin.source declaration
  pure rows.flatten

private def knownRecordRows (sources : Sources) (entries : List NaturalHelpers.Entry)
    (origin : Semantics.FiniteCarrier.Origin) (declaration : Declaration)
    (_original : lookup sources origin.moduleName origin.declarationName = .ok (origin.source,declaration)) :
    WorkM (List (String × String)) := do
  exactWork (Exact.charge (8*((declaration.body.map fun token => token.utf8ByteSize+1).sum +
    origin.moduleName.utf8ByteSize+1)))
  declarationRows sources entries origin.moduleName origin.source declaration

/-- The checked record already identifies its original outer declaration.
Only its field-width paths and nested nominal origins still need traversal. -/
def recordOrigins (sources : Sources) (entries : List NaturalHelpers.Entry)
    (origin : Semantics.FiniteCarrier.Origin) (definition : MemberFields.Record)
    (read : MemberFields.OriginalRead sources origin definition) : WorkM (List (String × String)) := do
  have facts := MemberFields.originalRead_facts read
  let original := definition.original
  have bound : lookup sources original.origin.moduleName original.origin.declarationName =
      .ok (original.origin.source,original.occurrence.declaration) := by
    change lookup sources definition.original.origin.moduleName definition.original.origin.declarationName = _
    unfold lookup
    rw [facts.2.original.original]
    simp [bind,Except.bind,pure,Except.pure,facts.1.recordKind,original]
  let head ← knownRecordRows sources entries original.origin original.occurrence.declaration bound
  let nested ← nominalOrigins sources entries original.basis.tail
  return head ++ nested

def typeRead (sources : Sources) (caller : String) (entries : List NaturalHelpers.Entry)
    (scope tokens : List String) (query : TypeRead sources) : WorkM (List (String × String)) := do
  let direct ← typeTokens sources caller entries scope (tokens.length+1) tokens
  let fields ← nominalOrigins sources entries query.basis
  pure (query.sourceRows ++ direct ++ fields)

def recordTypeRead (sources : Sources) (caller : String) (entries : List NaturalHelpers.Entry)
    (scope tokens : List String) (query : TypeRead sources)
    (origin : Semantics.FiniteCarrier.Origin) (definition : MemberFields.Record)
    (read : MemberFields.OriginalRead sources origin definition) (_basis : definition.original.basis = query.basis) :
    WorkM (List (String × String)) := do
  let direct ← typeTokens sources caller entries scope (tokens.length+1) tokens
  let fields ← recordOrigins sources entries origin definition read
  pure (query.sourceRows ++ direct ++ fields)

end QleisliKernel.SourceTypes.NaturalRows
