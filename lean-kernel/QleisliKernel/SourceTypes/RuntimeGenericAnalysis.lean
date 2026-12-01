import QleisliKernel.SourceTypes.GenericBodyRecheck

/-! Original generic obligations for runtime bodies. A retained catalogue
supplies the audited result for the exact canonical parser tree. Arbitrary-tree
callers keep their own recheck. Both collect rows only along original call
references, and the no-catalogue entry still performs cold discovery.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.RuntimeGenericAnalysis
open Finite

private def rowsFrom {sources} (records : List (GenericTypeTrace.BodyRecord sources))
    (root : GenericTypeTrace.BodyRecord sources) : WorkM (List (GenericTypeTrace.BodyRecord sources)) := do
  let count := records.foldl (fun n row => n + row.outcome.references.length + 1) 0
  exactWork (Exact.charge (8*(count+root.outcome.references.length+1)))
  GenericCatalogue.selectRecordsWith (·.outcome.references) records (count+1) root.outcome.references [root]

open GenericTypeTrace (BodyRecord AllInferred)

structure Reachable (sources : Sources) where
  records : List (BodyRecord sources)
  parsed : ∀ body ∈ records, body.Parsed
  all : AllInferred records records

def Reachable.find {sources} (scope : Reachable sources) (owner name : String) :
    WorkM (Option (GenericCatalogue.BodyIndex scope.records owner name)) :=
  GenericCatalogue.findBody scope.records owner name

private theorem recordParsed {sources owner name original tree}
    (root : @GenericTypeTrace.Root sources owner name original tree)
    (parsed : SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree) :
    root.record.Parsed := by
  rcases root with ⟨definition,same,_,_⟩
  cases same
  exact parsed

private def reachableFrom {sources owner name original} (checked : @GenericTypeTrace.Checked sources owner name original)
    (parsed : SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok checked.tree) :
    Reachable sources :=
  ⟨checked.records,by
    intro body member
    obtain ⟨descendants,_,_,_,recordsOriginal⟩ := checked.discovered
    rw [recordsOriginal] at member
    rcases List.mem_cons.mp member with root | descendant
    · rw [root]
      exact recordParsed checked.root parsed
    · obtain ⟨found,_,same⟩ := List.mem_map.mp descendant
      exact same ▸ found.property,checked.all⟩

inductive Checked {sources owner name} (original : OrdinarySignature.Original sources owner name) where
  | fresh (checked : GenericTypeTrace.Checked original)
  | retained {catalogue : GenericCatalogue.Checked sources} {tree : SourceSyntax.Tree original.occurrence.body}
      (checked : GenericBodyRecheck.Checked catalogue original tree) (rows : List (GenericTypeTrace.BodyRecord sources))
      (selected : ∃ before after,(rowsFrom catalogue.records checked.root.record).run before = (.ok rows,after))
  | catalogued {catalogue : GenericCatalogue.Checked sources} {tree : SourceSyntax.Tree original.occurrence.body}
      (entry : GenericCatalogue.Entry catalogue.toRuntimeChecked original)
      (selectedEntry : ∃ before after,(GenericCatalogue.lookup catalogue.toRuntimeChecked original).run before =
        (.ok entry,after))
      (sameTree : HEq entry.body.tree tree)
      (inferred : GenericTypeTrace.Inferred catalogue.records entry.body)
      (sameInference : inferred = entry.inferred)
      (rows : List (GenericTypeTrace.BodyRecord sources))
      (selected : ∃ before after,(rowsFrom catalogue.records entry.body).run before = (.ok rows,after))
  | reachable (scope : Reachable sources) {tree : SourceSyntax.Tree original.occurrence.body}
      (entry : GenericCatalogue.BodyIndex scope.records owner name)
      (selectedEntry : ∃ before after,(scope.find owner name).run before = (.ok (some entry),after))
      (sameOriginal : HEq entry.body.definition.original.envelope original)
      (sameTree : HEq entry.body.tree tree)
      (rows : List (BodyRecord sources))
      (selected : ∃ before after,(rowsFrom scope.records entry.body).run before = (.ok rows,after))

def Checked.reachable? {sources owner name original} : @Checked sources owner name original → Option (Reachable sources)
  | .fresh checked => checked.canonical.map (fun parsed => reachableFrom checked parsed.down)
  | .reachable scope .. => some scope
  | _ => none

instance {sources owner name} {original : OrdinarySignature.Original sources owner name} :
    Coe (GenericTypeTrace.Checked original) (Checked original) := ⟨Checked.fresh⟩

def Checked.outcome {sources owner name original} : @Checked sources owner name original → GenericTypeTrace.Outcome sources
  | .fresh checked => checked.root.outcome
  | .retained checked .. => checked.root.outcome
  | .catalogued entry .. => entry.body.outcome
  | .reachable _ entry .. => entry.body.outcome

def Checked.inferredEffect {sources owner name original} : @Checked sources owner name original → Semantics.Raw.Effect
  | .fresh checked => checked.inferredEffect
  | .retained checked .. => checked.inferredEffect
  | .catalogued _ _ _ inferred .. => inferred.inferredEffect
  | .reachable scope entry .. => (scope.all.get entry.index).inferredEffect

def Checked.quantumUse {sources owner name original} : @Checked sources owner name original → Bool
  | .fresh checked => checked.quantumUse
  | .retained checked .. => checked.inferred.quantumUse
  | .catalogued _ _ _ inferred .. => inferred.quantumUse
  | .reachable scope entry .. => (scope.all.get entry.index).quantumUse

def Checked.sourceRows {sources owner name original} : @Checked sources owner name original → List (String × String)
  | .fresh checked => checked.sourceRows
  | .retained _ rows _ => rows.flatMap fun body => body.definition.rows ++ body.outcome.rows
  | .catalogued _ _ _ _ _ rows _ => rows.flatMap fun body => body.definition.rows ++ body.outcome.rows
  | .reachable _ _ _ _ _ rows _ => rows.flatMap fun body => body.definition.rows ++ body.outcome.rows

def Checked.basisObligations {sources owner name original} (checked : @Checked sources owner name original) :=
  checked.outcome.basisObligations

def Checked.computedObligations {sources owner name original} (checked : @Checked sources owner name original) :=
  checked.outcome.computedObligations

def Checked.recursiveCalls {sources owner name original} (checked : @Checked sources owner name original) :=
  checked.outcome.recursions

def read {sources owner name original} (instantiation : @StaticInstantiation.Checked sources owner name original)
    (tree : SourceSyntax.Tree original.occurrence.body) (catalogue : Option (GenericCatalogue.Checked sources)) :
    WorkM (Checked original) := do
  match catalogue with
  | none => return .fresh (← GenericTypeTrace.readWithTree instantiation tree)
  | some catalogue =>
    let checked ← GenericBodyRecheck.read catalogue original tree
    let rows ← NaturalAffine.witness (rowsFrom catalogue.records checked.root.record)
    return .retained checked rows.val (by with_reducible exact rows.property)

/-- The exact successful source parser permits reuse of the audited symbolic
body. Closed evaluation, original callee reads and native checks run as before. -/
def readParsed {sources owner name original} (instantiation : @StaticInstantiation.Checked sources owner name original)
    (tree : SourceSyntax.Tree original.occurrence.body)
    (parsed : SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree)
    (catalogue : Option (GenericCatalogue.Checked sources))
    (reachable : Option (Reachable sources) := none) : WorkM (Checked original) := do
  match catalogue with
  | none =>
    if let some scope := reachable then
      let found ← NaturalAffine.witness (scope.find owner name)
      if selected : found.val.isSome then
        let entry := found.val.get selected
        have selection : found.val = some entry := (Option.some_get selected).symm
        let originalBody := GenericCatalogue.bodyOriginal entry.body entry.sameOwner entry.sameName
        have sameOriginal : HEq entry.body.definition.original.envelope original :=
          (GenericCatalogue.bodyOriginal_heq entry.body entry.sameOwner entry.sameName).trans
            (heq_of_eq (originalBody.sameSource original))
        have parsedBody : entry.body.Parsed := scope.parsed entry.body (List.getElem_mem entry.index.isLt)
        have sameTree : HEq entry.body.tree tree :=
          GenericCatalogue.sameParsedTree entry.body entry.sameOwner entry.sameName original sameOriginal parsedBody tree parsed
        let rows ← NaturalAffine.witness (rowsFrom scope.records entry.body)
        return .reachable scope entry (by with_reducible simpa only [selection] using found.property)
          sameOriginal sameTree rows.val (by with_reducible exact rows.property)
    return .fresh (← GenericTypeTrace.readWithTree instantiation tree (canonical := some ⟨parsed⟩))
  | some catalogue =>
    -- The catalogue has already checked every Meaning reference. This reader
    -- retains the runtime call closure, so it needs only the exact entry here.
    let entry ← NaturalAffine.witness (GenericCatalogue.lookup catalogue.toRuntimeChecked original)
    let same ← entry.val.bindTree tree parsed
    let rows ← NaturalAffine.witness (rowsFrom catalogue.records entry.val.body)
    return .catalogued entry.val (by with_reducible exact entry.property) same.down
      entry.val.inferred rfl rows.val (by with_reducible exact rows.property)

end QleisliKernel.SourceTypes.RuntimeGenericAnalysis
