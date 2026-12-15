import Qleisli.HistoricalDenotation
import Qleisli.RawRepresentationTransport

/-! Recover the historical operation and basis representations from the same
artifact as the original ordinary QLV1 acceptance witness.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

namespace Qleisli.HistoricalRawBasisReview
open QleisliKernel QleisliKernel.Semantics
open RawRepresentationTransport

private def readRawOp : (op : Raw.Op) →
    Option { old : Qleisli.Semantics.RawLegacy.Raw.Op // encodeRawOp old = op }
  | .init0 output wire => some ⟨.init0 output wire,rfl⟩
  | .gate gate input output => some ⟨.gate gate input output,rfl⟩
  | .cnot control target controlOut targetOut => some ⟨.cnot control target controlOut targetOut,rfl⟩
  | .toffoli a b target aOut bOut targetOut => some ⟨.toffoli a b target aOut bOut targetOut,rfl⟩
  | .quantumIf control target controlOut targetOut zero one =>
    some ⟨.quantumIf control target controlOut targetOut zero one,rfl⟩
  | .split input left right leftBits => some ⟨.split input left right leftBits,rfl⟩
  | .join left right output => some ⟨.join left right output,rfl⟩
  | .liftBasis input output wires table => some ⟨.liftBasis input output wires table,rfl⟩
  | .applyUnitary input output steps => some ⟨.applyUnitary input output steps,rfl⟩
  | .certifiedCompute input output ancilla function uses logical =>
    some ⟨.certifiedCompute input output ancilla function uses logical,rfl⟩
  | .computeUseUncompute input output targets ancilla function uses =>
    some ⟨.computeUseUncompute input output targets ancilla function uses,rfl⟩
  | .structuralCompute .. | .packUnit .. | .unpackUnit .. => none

mutual
  private def readOp : (op : Observation.Op) →
      Option { old : Qleisli.Semantics.RawLegacy.Observation.Op // encodeOp old = op }
    | .pure op => do
      let old ← readRawOp op
      return ⟨.pure old.val,by simp only [encodeOp,old.property]⟩
    | .measure input output => some ⟨.measure input output,by rw [encodeOp]⟩
    | .reset input output wire => some ⟨.reset input output wire,by rw [encodeOp]⟩
    | .discard input => some ⟨.discard input,by rw [encodeOp]⟩
    | .constant value output => some ⟨.constant value output,by rw [encodeOp]⟩
    | .not input output => some ⟨.not input output,by rw [encodeOp]⟩
    | .xor left right output => some ⟨.xor left right output,by rw [encodeOp]⟩
    | .and left right output => some ⟨.and left right output,by rw [encodeOp]⟩
    | .branch cond left right quantum classical => do
      let leftOld ← readOps left
      let rightOld ← readOps right
      return ⟨.branch cond leftOld.val rightOld.val quantum classical,
        by simp only [encodeOp,leftOld.property,rightOld.property]⟩
  termination_by op => sizeOf op

  private def readOps : (ops : List Observation.Op) →
      Option { old : List Qleisli.Semantics.RawLegacy.Observation.Op // old.map encodeOp = ops }
    | [] => some ⟨[],rfl⟩
    | op :: rest => do
      let head ← readOp op
      let tail ← readOps rest
      return ⟨head.val :: tail.val,by simp only [List.map_cons,head.property,tail.property]⟩
  termination_by ops => sizeOf ops
end

private theorem readRawOp_encode (op : Qleisli.Semantics.RawLegacy.Raw.Op) :
    readRawOp (encodeRawOp op) = some ⟨op,rfl⟩ := by
  cases op <;> rfl

private theorem readOp_encode (op : Qleisli.Semantics.RawLegacy.Observation.Op) :
    (readOp (encodeOp op)).map Subtype.val = some op := by
  induction op using Qleisli.Semantics.RawLegacy.Observation.Op.rec
      (motive_2 := fun ops => (readOps (ops.map encodeOp)).map Subtype.val = some ops) with
  | pure op => rw [encodeOp.eq_1,readOp.eq_1,readRawOp_encode]; rfl
  | measure input output => rw [encodeOp.eq_2,readOp.eq_2]; rfl
  | reset input output wire => rw [encodeOp.eq_3,readOp.eq_3]; rfl
  | discard input => rw [encodeOp.eq_4,readOp.eq_4]; rfl
  | constant value output => rw [encodeOp.eq_5,readOp.eq_5]; rfl
  | not input output => rw [encodeOp.eq_6,readOp.eq_6]; rfl
  | xor left right output => rw [encodeOp.eq_7,readOp.eq_7]; rfl
  | and left right output => rw [encodeOp.eq_8,readOp.eq_8]; rfl
  | branch cond left right quantum classical ihLeft ihRight =>
    rw [encodeOp.eq_9,readOp.eq_9]
    cases hLeft : readOps (left.map encodeOp) <;> cases hRight : readOps (right.map encodeOp) <;>
      simp_all
  | nil => rw [List.map_nil,readOps.eq_1]; rfl
  | cons op ops ihOp ihOps =>
    rw [List.map_cons,readOps.eq_2]
    cases hOp : readOp (encodeOp op) <;> cases hOps : readOps (ops.map encodeOp) <;> simp_all

private theorem readOps_encode (ops : List Qleisli.Semantics.RawLegacy.Observation.Op) :
    (readOps (ops.map encodeOp)).map Subtype.val = some ops := by
  induction ops with
  | nil => rw [List.map_nil,readOps.eq_1]; rfl
  | cons op ops ih =>
    have head := readOp_encode op
    rw [List.map_cons,readOps.eq_2]
    cases hOp : readOp (encodeOp op) <;> cases hOps : readOps (ops.map encodeOp) <;> simp_all

def readProgram (program : Observation.Program) :
    Option { old : Qleisli.Semantics.RawLegacy.Observation.Program // encodeProgram old = program } := do
  let ops ← readOps program.operations
  return ⟨⟨program.inputs,program.classicalInputs,ops.val,program.outputs,
    program.classicalOutputs,program.effect⟩,by cases program; simp [encodeProgram,ops.property]⟩

theorem readProgram_encode (program : Qleisli.Semantics.RawLegacy.Observation.Program) :
    (readProgram (encodeProgram program)).map Subtype.val = some program := by
  cases program with
  | mk inputs classicalInputs ops outputs classicalOutputs effect =>
    have read := readOps_encode ops
    simp only [readProgram,encodeProgram]
    cases restore : readOps (ops.map encodeOp) <;> simp_all

private def readPrograms : (programs : List Observation.Program) →
    Option { old : List Qleisli.Semantics.RawLegacy.Observation.Program // old.map encodeProgram = programs }
  | [] => some ⟨[],rfl⟩
  | program :: programs => do
    let head ← readProgram program
    let tail ← readPrograms programs
    return ⟨head.val :: tail.val,by simp only [List.map_cons,head.property,tail.property]⟩

private def restoreEntry (entry : Qirf.Entry) (basis : HistoricalBasis.HistoricalAtoms) :
    HistoricalEntry :=
  ⟨basis,entry.implementation,entry.target,entry.implementationName,
    entry.specificationName,entry.sources⟩

private theorem restoreEntries_exact (entries : List Qirf.Entry)
    (signatures : List HistoricalBasis.HistoricalAtoms)
    (same : signatures.map HistoricalBasis.embed = entries.map (·.signature)) :
    (List.zipWith restoreEntry entries signatures).map encodeEntry = entries := by
  induction entries generalizing signatures with
  | nil => rfl
  | cons entry entries ih =>
    cases signatures with
    | nil => simp at same
    | cons signature signatures =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have current : encodeEntry (restoreEntry entry signature) = entry := by
        cases entry
        simp [restoreEntry,encodeEntry,head]
      simp only [List.zipWith_cons_cons,List.map_cons,current,ih signatures tail]

/-- Recover all original programs, entries, sources and both interface bases
from the same decoded artifact. New Raw constructors cannot be dropped or
mapped to a historical operation. -/
def readArtifact (artifact : Qirf.Artifact) :
    Option { old : LegacyArtifact // encodeArtifact old = artifact } := do
  let basis ← HistoricalBasis.readArtifact artifact
  let programs ← readPrograms artifact.programs.toList
  have encodedPrograms : programs.val.toArray.map encodeProgram = artifact.programs := by
    apply Array.toList_inj.mp
    simpa only [Array.toList_map,List.toList_toArray] using programs.property
  let entries := (List.zipWith restoreEntry artifact.entries.toList basis.signatures).toArray
  have encodedEntries : entries.map encodeEntry = artifact.entries := by
    apply Array.toList_inj.mp
    simpa only [entries,Array.toList_map,List.toList_toArray] using
      restoreEntries_exact _ _ basis.signaturesExact
  let old : LegacyArtifact :=
    ⟨programs.val.toArray,entries,artifact.sources,artifact.root,basis.rootInterface⟩
  return ⟨old,by simp only [encodeArtifact,old,encodedPrograms,encodedEntries,basis.rootInterfaceExact]⟩

private theorem readPrograms_complete (programs : List Qleisli.Semantics.RawLegacy.Observation.Program) :
    (readPrograms (programs.map encodeProgram)).isSome = true := by
  induction programs with
  | nil => rfl
  | cons program rest ih =>
    have head := readProgram_encode program
    rw [List.map_cons,readPrograms.eq_2]
    cases current : readProgram (encodeProgram program) <;>
      cases others : readPrograms (rest.map encodeProgram) <;> simp_all

/-- The reader succeeds for every historical artifact, including all its
dependency programs and both sides of every literal branch. -/
theorem readArtifact_complete (old : LegacyArtifact) :
    (readArtifact (encodeArtifact old)).isSome = true := by
  have basis : (HistoricalBasis.readArtifact (encodeArtifact old)).isSome = true := by
    apply HistoricalBasis.readArtifact_complete
      (artifact := encodeArtifact old)
      ⟨old.entries.toList.map (·.signature),old.rootInterface,?_,rfl⟩
    simp only [encodeArtifact,Array.toList_map,List.map_map]
    rfl
  have programs :
      (readPrograms (encodeArtifact old).programs.toList).isSome = true := by
    change (readPrograms (old.programs.map encodeProgram).toList).isSome = true
    rw [Array.toList_map]
    exact readPrograms_complete old.programs.toList
  unfold readArtifact
  cases signatures : HistoricalBasis.readArtifact (encodeArtifact old) <;>
    cases selected : readPrograms (encodeArtifact old).programs.toList <;> simp_all

open QleisliKernel.Protocol.Validity in
/-- The historical observation root is the unchanged original root selected
by the actual checker, with both protected properties and the trace equality. -/
theorem accepted_original_root {bytes : ByteArray} {hasRequest : Bool} {work left : Nat}
    (binding : Acceptance bytes hasRequest work left)
    (historical : { old : LegacyArtifact // encodeArtifact old = binding.artifact }) :
    ∃ program, historical.val.programs[historical.val.root]? = some program ∧
      binding.artifact.programs[binding.artifact.root]? = some (encodeProgram program) ∧
      Qleisli.Semantics.RawLegacy.Ownership.OwnershipSafe program ∧
      Qleisli.Semantics.RawLegacy.ClassicalScope.ScopeSafe program ∧
      Observation.read (encodeProgram program) =
        (Qleisli.Semantics.RawLegacy.Observation.read program).map encodeObservationPrepared := by
  obtain ⟨checked,_,meaning⟩ := Qleisli.Qirf.Validity.inspect_sound _ _ _ _ _ binding.accepted
  have current := meaning.root.original
  rw [← historical.property,originalRoot_preserved] at current
  cases original : historical.val.programs[historical.val.root]? with
  | none => simp [original] at current
  | some program =>
    have exactProgram : encodeProgram program = checked.root.program := by simpa [original] using current
    exact ⟨program,rfl,exactProgram ▸ meaning.root.original,
      (ownership_preserved program).mp (exactProgram.symm ▸ meaning.root.resources),
      (scope_preserved program).mp (exactProgram.symm ▸ meaning.root.scopes),
      wholeTrace_preserved program⟩

open QleisliKernel.Protocol.Validity in
/-- The same QLV1 witness also binds the requested historical table to the
selected historical Raw root. -/
theorem accepted_original_request {bytes : ByteArray} {work left : Nat}
    (binding : Acceptance bytes true work left) (request : Qirf.Validity.Request)
    (requested : binding.requirement = some request)
    (historical : { old : LegacyArtifact // encodeArtifact old = binding.artifact })
    (basis : { old : HistoricalBasis.HistoricalAtoms //
      HistoricalBasis.embed old = request.signature }) :
    (readRequest binding.requestBytes).run binding.afterArtifact =
      (.ok (some request),binding.afterRequest) ∧
    ∃ (program : Qleisli.Semantics.RawLegacy.Observation.Program)
      (checked : Qirf.Validity.Checked) (equation : Qirf.Validity.Equation),
      historical.val.programs[historical.val.root]? = some program ∧
      checked.root.program = encodeProgram program ∧
      Qleisli.Semantics.RawLegacy.Ownership.OwnershipSafe program ∧
      Qleisli.Semantics.RawLegacy.ClassicalScope.ScopeSafe program ∧
      checked.equation = some equation ∧
      historical.val.rootInterface = some (basis.val,basis.val) ∧
      (request.sources = none ∨ request.sources = some binding.artifact.sources) ∧
      HistoricalBasis.tableProgram basis.val request.target = some equation.target ∧
      Qleisli.Semantics.Qirf.FiniteContract checked.root.dependencies checked.root.program
        (HistoricalBasis.embed basis.val) request.target equation.actual := by
  obtain ⟨program,original,current,ownership,scope,_⟩ := accepted_original_root binding historical
  have decoded := binding.requestBound
  rw [requested] at decoded
  obtain ⟨checked,_,meaning⟩ := Qleisli.Qirf.Validity.inspect_sound _ _ _ _ _ binding.accepted
  have requestMeaning := meaning.requested
  rw [requested] at requestMeaning
  obtain ⟨equation,present,verified⟩ := requestMeaning
  refine ⟨decoded,program,checked,equation,original,Option.some.inj (meaning.root.original.symm.trans current),
    ownership,scope,present,?_,verified.sources,?_,?_⟩
  · have interface := congrArg Qirf.Artifact.rootInterface historical.property
    rw [verified.interface,← basis.property] at interface
    change historical.val.rootInterface.map (Prod.map HistoricalBasis.embed HistoricalBasis.embed) =
      some (HistoricalBasis.embed basis.val,HistoricalBasis.embed basis.val) at interface
    cases original : historical.val.rootInterface with
    | none => simp [original] at interface
    | some pair =>
      rcases pair with ⟨input,output⟩
      simp only [original,Option.map_some,Prod.map_apply,Option.some.injEq,Prod.mk.injEq] at interface
      exact congrArg some (Prod.ext (HistoricalBasis.embed_injective interface.1)
        (HistoricalBasis.embed_injective interface.2))
  · rw [← HistoricalBasis.tableProgram_embed,basis.property]
    exact verified.target
  · rw [basis.property]
    exact verified.contract

#print axioms readArtifact_complete
#print axioms accepted_original_root
#print axioms accepted_original_request

end Qleisli.HistoricalRawBasisReview
