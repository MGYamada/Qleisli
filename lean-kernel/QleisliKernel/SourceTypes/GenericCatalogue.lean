import QleisliKernel.SourceTypes.GenericTypeTrace

/-! One whole-original-source audit for one exact Sources value. Runtime body
records are checked once, before any selected source projection. The audit
does not discharge finite injection, Meaning equality, actual provider-body or
inverse/control obligations, and grants no blanket dependency-row coverage.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.GenericCatalogue
open Finite GenericTypeTrace SourceEffectClosure

private def adapt {α : Type} (value : Except String α) : WorkM α :=
  lift (value.mapError fun _ => .request)

private def braceTerminated (tokens : List LocatedToken) : Bool :=
  let tokens := if tokens.head?.map (·.text) == some "pub" then tokens.drop 1 else tokens
  match tokens.map (·.text) with
  | "fn" :: _ | "enum" :: _ | "struct" :: _ => true
  | "static" :: "fn" :: _ | "classical" :: "fn" :: _ |
    "unitary" :: "fn" :: _ | "isometry" :: "fn" :: _ | "observe" :: "fn" :: _ => true
  | _ => false

/-- Split the complete original top level, retaining every token. Imports may
contain brace groups, so only declaration bodies terminate at a closing brace.
Unknown/trailing text cannot disappear through the declaration-name scanner. -/
private def splitPieces : Nat → Nat → List LocatedToken → List LocatedToken →
    List (List LocatedToken) → Except String (List (List LocatedToken)) :=
  Nat.rec (fun _ _ _ _ => throw "original module traversal capacity")
    (fun _ next depth pending tokens previous => do
      match tokens with
      | [] =>
        if depth == 0 && pending.isEmpty then pure previous.reverse
        else throw "incomplete original module item"
      | token :: rest =>
        let current := pending ++ [token]
        if token.text == "{" then next (depth+1) current rest previous
        else if token.text == "}" then
          if depth == 0 then throw "unmatched original module brace"
          else if depth == 1 && braceTerminated current then next 0 [] rest (current :: previous)
          else next (depth-1) current rest previous
        else if token.text == ";" && depth == 0 then next 0 [] rest (current :: previous)
        else next depth current rest previous)

abbrev Key := String × String × Bool

private def pieceKeys (tokens : List LocatedToken) : Except String (List Key) := do
  let isPublic := tokens.head?.map (·.text) == some "pub"
  let tokens := if isPublic then tokens.drop 1 else tokens
  let texts := tokens.map (·.text)
  match texts with
  | "use" :: tail =>
    if tail.getLast? != some ";" then throw "unterminated original import"
    let paths ← Imports.read tail.dropLast
    paths.mapM fun path => do
      let name :: _ := path | throw "empty original import"
      pure (name,"import",isPublic)
  | "static" :: "fn" :: name :: _ =>
    if !identifier name || texts.getLast? != some "}" then throw "invalid original static declaration"
    pure [(name,"static-fn",isPublic)]
  | "classical" :: "fn" :: name :: _ | "unitary" :: "fn" :: name :: _ |
    "isometry" :: "fn" :: name :: _ | "observe" :: "fn" :: name :: _ |
    "fn" :: name :: _ =>
    if !identifier name || texts.getLast? != some "}" then throw "invalid original function declaration"
    pure [(name,"fn",isPublic)]
  | "enum" :: name :: _ | "struct" :: name :: _ =>
    if !identifier name || texts.getLast? != some "}" then throw "invalid original nominal declaration"
    pure [(name,texts.headD "",isPublic)]
  | "meaning" :: name :: _ =>
    if !identifier name || texts.getLast? != some ";" then throw "invalid original Meaning declaration"
    pure [(name,"meaning",isPublic)]
  | _ => throw "unsupported original top-level item"

structure Module where
  owner : String
  source : String
  tokens : List LocatedToken
  lexed : lexLocated source = .ok tokens
  disabled : Bool
  policy : ModuleHeader.policyTokens (tokens.map (·.text)) = .ok disabled
  pieces : List (List LocatedToken)
  partition : splitPieces (tokens.length+1) 0 [] (if disabled then tokens.drop 5 else tokens) [] = .ok pieces
  keys : List Key
  classified : (pieces.mapM pieceKeys).map List.flatten = .ok keys
  catalogue : SourceCatalogue
  scanned : sourceCatalogue source = .ok catalogue
  complete : keys = catalogue.declarations.map (fun decl => (decl.name,decl.kind,decl.isPublic))
  unique : (catalogue.declarations.map (·.name)).eraseDups.length = catalogue.declarations.length

def readModule (row : String × String) : WorkM Module := do
  let (owner,source) := row
  exactWork (Exact.charge (64*(owner.utf8ByteSize+source.utf8ByteSize+1)))
  match lexed : lexLocated source with
  | .error _ => throw .request
  | .ok tokens =>
    match policy : ModuleHeader.policyTokens (tokens.map (·.text)) with
    | .error _ => throw .request
    | .ok disabled =>
      match partition : splitPieces (tokens.length+1) 0 [] (if disabled then tokens.drop 5 else tokens) [] with
      | .error _ => throw .request
      | .ok pieces =>
        match classified : (pieces.mapM pieceKeys).map List.flatten with
        | .error _ => throw .request
        | .ok keys =>
          match scanned : sourceCatalogue source with
          | .error _ => throw .request
          | .ok catalogue =>
            if complete : keys = catalogue.declarations.map (fun decl => (decl.name,decl.kind,decl.isPublic)) then
              if unique : (catalogue.declarations.map (·.name)).eraseDups.length = catalogue.declarations.length then
                pure ⟨owner,source,tokens,lexed,disabled,policy,pieces,partition,keys,classified,catalogue,scanned,complete,unique⟩
              else throw .request
            else throw .request

def runtimeIds (modules : List Module) : List DefId := modules.flatMap fun row =>
  (row.catalogue.declarations.filter (·.kind == "fn")).map fun declaration => (row.owner,declaration.name)

def auxiliaryIds (modules : List Module) : List (String × Declaration) := modules.flatMap fun row =>
  (row.catalogue.declarations.filter (·.kind != "fn")).map (row.owner,·)

def meaningIds (modules : List Module) : List (String × String) :=
  (auxiliaryIds modules).filterMap fun (owner,declaration) =>
    if declaration.kind == "meaning" then some (owner,declaration.name) else none

inductive Auxiliary (sources : Sources) where
  | helper (key : NaturalCatalog.Key) (entry : NaturalHelpers.Entry)
      (original : entry.original.key = key)
  | nominal (owner name : String) (catalogue : Members.Catalogue)
      (read : ∃ before after,(Members.readOriginal sources owner name).run before = (.ok catalogue,after))
  | record (owner name : String) (fields : MemberFields.Record)
      (read : ∃ before after,(MemberFields.readOriginalFields sources owner name).run before = (.ok fields,after))
  | meaning (owner name : String) (meaning : SourceMeaning.Checked sources (some owner) owner name)
  | imported (owner name : String) (resolved : Resolved)
      (read : ∃ before after,(resolveReference sources owner [name]).run before = (.ok resolved,after))

def Auxiliary.meanings {sources} : Auxiliary sources → List (SourceMeaning.Graph sources)
  | .meaning _ _ specification => [specification.graph]
  | _ => []

def readAuxiliary (sources : Sources) (helpers : NaturalHelpers.Checked sources)
    (item : String × Declaration) (meanings : Option (SourceMeaning.Prepared sources) := none) :
    WorkM (Auxiliary sources) := do
  let (owner,declaration) := item
  match declaration.kind with
  | "static-fn" =>
    let key : NaturalCatalog.Key := ⟨owner,declaration.name⟩
    let some entry := helpers.entries.find? (·.original.key == key) | throw .request
    if original : entry.original.key = key then pure (.helper key entry original) else throw .request
  | "enum" =>
    let catalogue ← NaturalAffine.witness (Members.readOriginal sources owner declaration.name)
    pure (.nominal owner declaration.name catalogue.val (by with_reducible exact catalogue.property))
  | "struct" =>
    let fields ← NaturalAffine.witness (MemberFields.readOriginalFields sources owner declaration.name)
    pure (.record owner declaration.name fields.val (by with_reducible exact fields.property))
  | "meaning" => pure (.meaning owner declaration.name (← SourceMeaning.readWithPrepared sources (some owner) owner declaration.name meanings))
  | "import" =>
    let resolved ← NaturalAffine.witness (resolveReference sources owner [declaration.name])
    pure (.imported owner declaration.name resolved.val (by with_reducible exact resolved.property))
  | _ => throw .request

def readModuleOriginals (sources : Sources) (row : Module) : WorkM (OrdinarySignature.Originals sources) := do
  exactWork (Exact.charge (16*((sources.toList.map fun source => source.1.utf8ByteSize+1).sum+row.owner.utf8ByteSize+1)))
  if bound : sources.toList.filter (fun source => source.1 == row.owner) = [(row.owner,row.source)] then
    let known : OrdinarySignature.KnownModule sources row.owner :=
      ⟨row.source,bound,row.tokens,row.lexed,row.disabled,row.policy,row.catalogue,row.scanned,row.source.toUTF8,rfl⟩
    OrdinarySignature.readKnownModule known
  else throw .request

def readOriginals (sources : Sources) (modules : List Module) : WorkM (OrdinarySignature.Originals sources) := do
  pure (← modules.mapM (readModuleOriginals sources)).flatten

def readModuleData (sources : Sources) (row : Module) : WorkM (SourceModules.Packed sources) := do
  exactWork (Exact.charge (16*((sources.toList.map fun source => source.1.utf8ByteSize+1).sum+
    row.owner.utf8ByteSize+1)))
  if bound : sources.toList.filter (fun source => source.1 == row.owner) = [(row.owner,row.source)] then
    have scanned : declarations row.source = .ok row.catalogue.declarations := by
      unfold declarations
      rw [row.scanned]
      rfl
    pure ⟨row.owner,⟨row.source,row.catalogue.declarations,bound,scanned,
      row.tokens,row.lexed,row.disabled,row.policy⟩⟩
  else throw .request

/-- Reuse exactly the complete scans already performed by readModule. The
prepared invocation checks table coverage without scanning a body again. -/
def readModules (sources : Sources) (modules : List Module) : WorkM (SourceModules.Prepared sources) := do
  SourceModules.prepare sources (← modules.mapM (readModuleData sources))

abbrev ParsedRecords (sources : Sources) := {records : List (BodyRecord sources) //
  ∀ index : Fin records.length, (records[index.val]'index.isLt).Parsed}

private def retainParsers {sources} (checked : List {body : BodyRecord sources // body.Parsed}) :
    ParsedRecords sources :=
  ⟨checked.map Subtype.val,fun index => by
    have bounded : index.val < checked.length := by simpa only [List.length_map] using index.isLt
    simpa only [List.getElem_map] using (checked[index.val]'bounded).property⟩

def readBodies (sources : Sources) (helpers : NaturalHelpers.Checked sources)
    (originals : OrdinarySignature.Originals sources) (ids : List DefId)
    (modules : Option (SourceModules.Prepared sources) := none)
    (meanings : Option (SourceMeaning.Prepared sources) := none) : WorkM (ParsedRecords sources) := do
  let context : DefinitionContext sources := ⟨helpers,some originals,modules,meanings⟩
  let prepared ← prepareDefinitions context
  let keys := prepared.entries.map (fun entry => (entry.owner,entry.name))
  let fields := ((ids ++ keys).map fun (owner,name) => owner.utf8ByteSize+name.utf8ByteSize+2).sum
  exactWork (Exact.charge (16*(fields+ids.length+keys.length+1)))
  -- The complete ordered cohort is already present. Check its actual key
  -- coverage once, then traverse those exact rows without repeated searches.
  -- RuntimeChecked.identified separately retains the resulting original order.
  let checked ← if ids == keys then
    prepared.entries.mapM fun entry => readBodyDefinition prepared entry.prepared
  else ids.mapM fun (owner,name) => readBodyPrepared prepared owner name
  return retainParsers checked

structure RuntimeChecked (sources : Sources) where
  modules : List Module
  moduleRead : ∃ before after,(sources.toList.mapM readModule).run before = (.ok modules,after)
  moduleNames : modules.map (·.owner) = sources.toList.map (·.1)
  uniqueModules : (modules.map (·.owner)).eraseDups.length = modules.length
  originals : OrdinarySignature.Originals sources
  originalsRead : ∃ before after,(readOriginals sources modules).run before = (.ok originals,after)
  originalsComplete : originals.map (fun original => (original.owner,original.name)) = runtimeIds modules
  modulesContext : SourceModules.Prepared sources
  modulesPrepared : ∃ before after,(readModules sources modules).run before = (.ok modulesContext,after)
  helpers : NaturalHelpers.Checked sources
  meaningsContext : SourceMeaning.Prepared sources
  meaningsPrepared : ∃ before after,
    (SourceMeaning.prepare sources (meaningIds modules)).run before = (.ok meaningsContext,after)
  records : List (BodyRecord sources)
  parsed : ∀ index : Fin records.length, (records[index.val]'index.isLt).Parsed
  bodiesRead : ∃ before after,
    (readBodies sources helpers originals (runtimeIds modules) (some modulesContext) (some meaningsContext)).run before =
      (.ok ⟨records,parsed⟩,after)
  identified : records.map (·.id) = runtimeIds modules
  cycles : ∃ before after,(checkCycles records).run before = (.ok (),after)
  all : AllInferred records records

def bodyOriginal {sources owner name} (body : BodyRecord sources)
    (sameOwner : body.owner = owner) (sameName : body.name = name) : OrdinarySignature.Original sources owner name := by
  rcases body with ⟨bodyOwner,bodyName,definition,prepared,tree,outcome,checked⟩
  cases sameOwner
  cases sameName
  exact definition.original.envelope

theorem bodyOriginal_heq {sources owner name} (body : BodyRecord sources)
    (sameOwner : body.owner = owner) (sameName : body.name = name) :
    HEq body.definition.original.envelope (bodyOriginal body sameOwner sameName) := by
  rcases body with ⟨bodyOwner,bodyName,definition,prepared,tree,outcome,checked⟩
  cases sameOwner
  cases sameName
  rfl

/-- Transport the retained parse through the unique original envelope at this
source, module and declaration. The parser equation accompanies the tree. -/
def parsedTree {sources owner name} (body : BodyRecord sources)
    (sameOwner : body.owner = owner) (sameName : body.name = name)
    (original : OrdinarySignature.Original sources owner name) (parsed : body.Parsed) :
    {tree : SourceSyntax.Tree original.occurrence.body //
      SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree} := by
  rcases body with ⟨_,_,definition,_,tree,_,_⟩
  cases sameOwner
  cases sameName
  have same := definition.original.envelope.sameSource original
  cases same
  exact ⟨tree,parsed⟩

structure Entry {sources} (catalogue : RuntimeChecked sources) {owner name}
    (original : OrdinarySignature.Original sources owner name) where
  index : Fin catalogue.records.length
  sameOriginal : HEq (catalogue.records[index.val]'index.isLt).definition.original.envelope original

def Entry.body {sources catalogue owner name original} (entry : @Entry sources catalogue owner name original) :
    BodyRecord sources := catalogue.records[entry.index.val]'entry.index.isLt

def Entry.inferred {sources catalogue owner name original} (entry : @Entry sources catalogue owner name original) :
    Inferred catalogue.records entry.body := catalogue.all.get entry.index

theorem sameParsedTree {sources owner name} (body : BodyRecord sources)
    (sameOwner : body.owner = owner) (sameName : body.name = name)
    (original : OrdinarySignature.Original sources owner name)
    (sameOriginal : HEq body.definition.original.envelope original)
    (retained : body.Parsed) (tree : SourceSyntax.Tree original.occurrence.body)
    (parsed : SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree) :
    HEq body.tree tree := by
  rcases body with ⟨_,_,definition,_,stored,_,_⟩
  cases sameOwner
  cases sameName
  have same := eq_of_heq sameOriginal
  cases same
  exact heq_of_eq (Except.ok.inj (retained.symm.trans parsed))

/-- The retained symbolic result applies to this exact original parser tree.
The checked definition and every obligation stay attached to its catalogue row. -/
def Entry.bindTree {sources catalogue owner name original} (entry : @Entry sources catalogue owner name original)
    (tree : SourceSyntax.Tree original.occurrence.body)
    (parsed : SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree) :
    WorkM (PLift (HEq entry.body.tree tree)) := do
  let body := entry.body
  exactWork (Exact.charge (16*(body.owner.utf8ByteSize+body.name.utf8ByteSize+
    owner.utf8ByteSize+name.utf8ByteSize+1)))
  if sameOwner : body.owner = owner then
    if sameName : body.name = name then
      return ⟨sameParsedTree body sameOwner sameName original entry.sameOriginal (catalogue.parsed entry.index) tree parsed⟩
    else throw .request
  else throw .request

structure BodyIndex {sources} (records : List (BodyRecord sources)) (owner name : String) where
  index : Fin records.length
  sameOwner : (records[index.val]'index.isLt).owner = owner
  sameName : (records[index.val]'index.isLt).name = name

def BodyIndex.body {sources records owner name} (entry : @BodyIndex sources records owner name) :
    BodyRecord sources :=
  records[entry.index.val]'entry.index.isLt

def BodyIndex.header {sources records owner name} (entry : @BodyIndex sources records owner name) :
    StaticHeaders.Original sources owner name := by
  let body := entry.body
  have sameOwner : body.owner = owner := entry.sameOwner
  have sameName : body.name = name := entry.sameName
  exact sameName ▸ sameOwner ▸ body.definition.original

/-- Read the metered key in a checked body table, retaining the dependent
owner and declaration indices for original-header and parser reuse. -/
def findBody {sources} (records : List (BodyRecord sources)) (owner name : String) :
    WorkM (Option (BodyIndex records owner name)) := do
  let keys := (records.map fun body => body.owner.utf8ByteSize+body.name.utf8ByteSize+1).sum
  exactWork (Exact.charge (32*(keys+(records.length+1)*(owner.utf8ByteSize+name.utf8ByteSize+1)+1)))
  let index := records.findIdx fun body => body.owner == owner && body.name == name
  if bounded : index < records.length then
    let body := records[index]'bounded
    if sameOwner : body.owner = owner then
      if sameName : body.name = name then
        return some ⟨⟨index,bounded⟩,sameOwner,sameName⟩
  return none

def lookup {sources owner name} (catalogue : RuntimeChecked sources)
    (original : OrdinarySignature.Original sources owner name) : WorkM (Entry catalogue original) := do
  -- Both originals already retain the actual canonical binding and singleton
  -- body equations. Only the record/key search executes here.
  let some entry ← findBody catalogue.records owner name | throw .request
  let selected := bodyOriginal entry.body entry.sameOwner entry.sameName
  have same := OrdinarySignature.Original.sameSource selected original
  pure ⟨entry.index,(bodyOriginal_heq entry.body entry.sameOwner entry.sameName).trans (heq_of_eq same)⟩

def checkMeaningReferences {sources} (catalogue : RuntimeChecked sources) (graph : SourceMeaning.Graph sources) :
    WorkM Unit := do
  for reference in graph.references do
    let original ← lookup catalogue reference.signature.original
    let effect := if reference.internalInference then original.inferred.inferredEffect
      else reference.signature.original.parsedHeader.effect.getD .observe
    guard (SourceEffect.rank effect ≤ SourceEffect.rank reference.expectedEffect) .request
  for reference in graph.classical do
    let original ← lookup catalogue reference.signature.original
    guard (!original.inferred.quantumUse) .request

def bodyMeanings {sources} (body : BodyRecord sources) : List (SourceMeaning.Graph sources) :=
  (body.definition.operations.flatMap (·.2.meanings) ++ body.outcome.meanings).map (·.meaning.graph)

/-- These are original obligations rather than evidence. Each requested
Meaning remains paired with its actual typed subject and supplying contexts;
ordinary control flow retains both arms and zero powers retain their child. -/
def bodyActivities {sources} (body : BodyRecord sources) : List (GenericOperation.Activity sources) :=
  body.definition.operations.flatMap (·.2.activities) ++ body.outcome.activities

def bodyDuties {sources} (body : BodyRecord sources) : List (GenericOperation.Duty sources) :=
  (bodyActivities body).filterMap GenericOperation.Activity.duty?

def bodyApplications {sources} (body : BodyRecord sources) : List (GenericOperation.ApplicationSource sources) :=
  (bodyActivities body).filterMap GenericOperation.Activity.application?

def bodyReferences {sources} (body : BodyRecord sources) : List DefId :=
  body.outcome.references ++ (bodyMeanings body).flatMap fun graph =>
    (graph.references.map fun reference =>
      (reference.resolution.result.moduleName,reference.resolution.result.declaration.name)) ++
    (graph.classical.map fun reference =>
      (reference.resolution.result.moduleName,reference.resolution.result.declaration.name))

/-- Project exact already-checked records by actual original reference edges.
This operation never rechecks a body and never includes an unrelated validated
declaration merely because it belongs to the same module or catalogue. -/
def selectRecordsWith {sources} (references : BodyRecord sources → List DefId) (records : List (BodyRecord sources)) :
    Nat → List DefId → List (BodyRecord sources) → WorkM (List (BodyRecord sources)) :=
  Nat.rec (fun pending selected => if pending.isEmpty then pure selected else throw .limit)
    (fun _ next pending selected => do
      exactWork (Exact.charge (16*(records.length+pending.length+selected.length+1)))
      match pending with
      | [] => pure selected
      | id :: rest =>
        if selected.any (·.id == id) then next rest selected else
          let some body := records.find? (·.id == id) | throw .request
          next (rest ++ references body) (selected ++ [body]))

def selectRecords {sources} (records : List (BodyRecord sources)) :=
  selectRecordsWith bodyReferences records

def Entry.relevanceFuel {sources catalogue owner name original}
    (_entry : @Entry sources catalogue owner name original) : Nat :=
  catalogue.records.length+(catalogue.records.map fun body => (bodyReferences body).length).sum+1

structure Projection {sources} (catalogue : RuntimeChecked sources) {owner name}
    (original : OrdinarySignature.Original sources owner name) where
  entry : Entry catalogue original
  records : List (BodyRecord sources)
  selected : ∃ before after,
    (selectRecords catalogue.records entry.relevanceFuel [entry.body.id] []).run before = (.ok records,after)

def project {sources owner name} (catalogue : RuntimeChecked sources)
    (original : OrdinarySignature.Original sources owner name) : WorkM (Projection catalogue original) := do
  let entry ← lookup catalogue original
  let records ← NaturalAffine.witness (selectRecords catalogue.records entry.relevanceFuel [entry.body.id] [])
  pure ⟨entry,records.val,by with_reducible exact records.property⟩

def Projection.inferredEffect {sources catalogue owner name original}
    (projection : @Projection sources catalogue owner name original) : Semantics.Raw.Effect :=
  projection.entry.inferred.inferredEffect

def Projection.quantumUse {sources catalogue owner name original}
    (projection : @Projection sources catalogue owner name original) : Bool := projection.entry.inferred.quantumUse

def Projection.sourceRows {sources catalogue owner name original}
    (projection : @Projection sources catalogue owner name original) : List (String × String) :=
  projection.records.flatMap fun body => body.definition.rows ++ body.outcome.rows

structure Checked (sources : Sources) extends RuntimeChecked sources where
  auxiliary : List (Auxiliary sources)
  auxiliaryRead : ∃ before after,
    ((auxiliaryIds modules).mapM (fun item => readAuxiliary sources helpers item (some meaningsContext))).run before = (.ok auxiliary,after)
  meaningReferences : ∃ before after,
    ((auxiliary.flatMap (·.meanings) ++ records.flatMap bodyMeanings).forM
      (checkMeaningReferences toRuntimeChecked)).run before = (.ok (),after)

def Checked.activities {sources} (catalogue : Checked sources) : List (GenericOperation.Activity sources) :=
  catalogue.records.flatMap bodyActivities

def Checked.duties {sources} (catalogue : Checked sources) : List (GenericOperation.Duty sources) :=
  catalogue.activities.filterMap GenericOperation.Activity.duty?

def Checked.applications {sources} (catalogue : Checked sources) : List (GenericOperation.ApplicationSource sources) :=
  catalogue.activities.filterMap GenericOperation.Activity.application?

/-- A closure decision refers to one actual catalogue occurrence, rather than
an arbitrary caller-supplied Meaning, descriptor or success Boolean. -/
structure DutyAt {sources} (catalogue : Checked sources) where
  index : Fin catalogue.duties.length
  status : GenericOperation.Status (catalogue.duties[index.val]'index.isLt).subject
  computed : ∃ before after,
    (GenericOperation.close (catalogue.duties[index.val]'index.isLt).subject).run before = (.ok status,after)

def DutyAt.duty {sources catalogue} (entry : @DutyAt sources catalogue) : GenericOperation.Duty sources :=
  catalogue.duties[entry.index.val]'entry.index.isLt

structure Duties {sources} (catalogue : Checked sources) where
  entries : List (DutyAt catalogue)
  every : entries.map (·.index) = List.finRange catalogue.duties.length

/-- Conversion proves only that an original subject is concrete. A native
consumer must separately establish every Meaning equation and demanded path;
unconsumed concrete duties cannot be promoted by catalogue or selected success. -/
def readDuties {sources} (catalogue : Checked sources) : WorkM (Duties catalogue) := do
  let activities := catalogue.activities
  let duties := activities.filterMap GenericOperation.Activity.duty?
  -- Projections visit the actual interleaved stream. Indexed lookups and the
  -- final range comparison are quadratic in the number of retained duties;
  -- source snapshots and supplier functions are not compared here.
  exactWork (Exact.charge (32*(activities.length+1)*(duties.length+1)+16*(duties.length+1)^2))
  let entries ← (List.finRange duties.length).mapM fun index => do
    let status ← NaturalAffine.witness
      (GenericOperation.close (duties[index.val]'index.isLt).subject)
    pure (⟨index,status.val,by
      simpa only [duties,activities,Checked.duties] using status.property⟩ : DutyAt catalogue)
  if every : entries.map (·.index) = List.finRange catalogue.duties.length then
    return ⟨entries,every⟩
  else throw .request

/-- All original declarations are audited before the caller may project a
selected body. Native gates must separately consume the retained concrete
Basis/Meaning/provider obligations, including dormant and unused occurrences. -/
def read (sources : Sources) : WorkM (Checked sources) := do
  guard (sources.size ≤ 128) .limit
  let bytes := (sources.toList.map fun row => row.1.utf8ByteSize+row.2.utf8ByteSize).sum
  guard (bytes ≤ 1048576) .limit
  let modules ← NaturalAffine.witness (sources.toList.mapM readModule)
  if moduleNames : modules.val.map (·.owner) = sources.toList.map (·.1) then
    if uniqueModules : (modules.val.map (·.owner)).eraseDups.length = modules.val.length then
      let originals ← NaturalAffine.witness (readOriginals sources modules.val)
      if originalsComplete : originals.val.map (fun original => (original.owner,original.name)) = runtimeIds modules.val then
        let modulesContext ← NaturalAffine.witness (readModules sources modules.val)
        let helpers ← NaturalHelpers.read sources
        let meanings ← NaturalAffine.witness (SourceMeaning.prepare sources (meaningIds modules.val))
        let auditedBodies ← NaturalAffine.witness
          (readBodies sources helpers originals.val (runtimeIds modules.val) (some modulesContext.val) (some meanings.val))
        let records := auditedBodies.val.val
        if identified : records.map (·.id) = runtimeIds modules.val then
          let cycles ← NaturalAffine.witness (checkCycles records)
          have cycleUnit : cycles.val = () := by cases cycles.val; rfl
          let all ← inferAll records records
          let runtime : RuntimeChecked sources :=
            ⟨modules.val,by with_reducible exact modules.property,moduleNames,uniqueModules,
              originals.val,by with_reducible exact originals.property,originalsComplete,
              modulesContext.val,by with_reducible exact modulesContext.property,helpers,
              meanings.val,by with_reducible exact meanings.property,records,auditedBodies.val.property,
              by with_reducible exact auditedBodies.property,identified,
              by with_reducible simpa only [cycleUnit] using cycles.property,all⟩
          let auxiliary ← NaturalAffine.witness
            ((auxiliaryIds modules.val).mapM (fun item => readAuxiliary sources helpers item (some meanings.val)))
          let meaningReferences ← NaturalAffine.witness
            ((auxiliary.val.flatMap (·.meanings) ++ records.flatMap bodyMeanings).forM (checkMeaningReferences runtime))
          have meaningUnit : meaningReferences.val = () := by cases meaningReferences.val; rfl
          pure ⟨runtime,auxiliary.val,by with_reducible exact auxiliary.property,
            by with_reducible simpa only [meaningUnit] using meaningReferences.property⟩
        else throw .request
      else throw .request
    else throw .request
  else throw .request

/-- Provider eligibility may reuse an exact original record from the completed
catalogue. The fresh alternative remains available to component callers; both
retain the actual original body check and neither uses selected type values. -/
inductive Inference {sources owner name} (original : OrdinarySignature.Original sources owner name) where
  | fresh (checked : GenericTypeTrace.Checked original)
  | catalogued (catalogue : Checked sources) (projection : Projection catalogue.toRuntimeChecked original)

def Inference.inferredEffect {sources owner name original}
    (inference : @Inference sources owner name original) : Semantics.Raw.Effect := match inference with
  | .fresh checked => checked.inferredEffect
  | .catalogued _ projection => projection.inferredEffect

def Inference.quantumUse {sources owner name original}
    (inference : @Inference sources owner name original) : Bool := match inference with
  | .fresh checked => checked.quantumUse
  | .catalogued _ projection => projection.quantumUse

def Inference.sourceRows {sources owner name original}
    (inference : @Inference sources owner name original) : List (String × String) := match inference with
  | .fresh checked => checked.sourceRows
  | .catalogued _ projection => projection.sourceRows

def inferOriginal {sources owner name} (original : OrdinarySignature.Original sources owner name)
    (catalogue : Option (Checked sources) := none) : WorkM (Inference original) := do
  match catalogue with
  | none => pure (.fresh (← GenericTypeTrace.readOriginal original))
  | some catalogue => pure (.catalogued catalogue (← project catalogue.toRuntimeChecked original))

end QleisliKernel.SourceTypes.GenericCatalogue
