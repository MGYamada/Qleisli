import Protocol.Validity
import Qleisli.QirfValidity

/-! Recover the historical basis constructors of an actual decoded QIRF
artifact. The compatibility check is evidence for proof maintenance.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

namespace Qleisli.HistoricalBasis
open QleisliKernel.Semantics.Finite

def historicalConstructor : Atom → Bool
  | .unit | .bit | .pair | .tuple _ => true
  | .bits _ => false

abbrev HistoricalAtom := { atom : Atom // historicalConstructor atom = true }
abbrev HistoricalAtoms := List HistoricalAtom

def embed (basis : HistoricalAtoms) : Basis := basis.map Subtype.val

private def recoverAtom (atom : Atom) : Option { old : HistoricalAtom // old.val = atom } :=
  if allowed : historicalConstructor atom = true then some ⟨⟨atom,allowed⟩,rfl⟩ else none

private def readList {Current Historical : Type} (encode : Historical → Current)
    (read : (value : Current) → Option { old : Historical // encode old = value }) :
    (values : List Current) → Option { old : List Historical // old.map encode = values }
  | [] => some ⟨[],rfl⟩
  | value :: rest => do
    let first ← read value
    let others ← readList encode read rest
    return ⟨first.val :: others.val,by simp only [List.map_cons,first.property,others.property]⟩

/-- Recover the exact original prefix tree, including all tuple arities. -/
def recover (basis : Basis) : Option { old : HistoricalAtoms // embed old = basis } :=
  readList Subtype.val recoverAtom basis

private theorem readList_encode {Current Historical : Type} (encode : Historical → Current)
    (read : (value : Current) → Option { old : Historical // encode old = value })
    (complete : ∀ value, read (encode value) = some ⟨value,rfl⟩) (values : List Historical) :
    readList encode read (values.map encode) = some ⟨values,rfl⟩ := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change readList encode read (encode value :: rest.map encode) = some ⟨value :: rest,rfl⟩
    rw [readList,complete,ih]
    rfl

theorem recover_embed (basis : HistoricalAtoms) : recover (embed basis) = some ⟨basis,rfl⟩ := by
  apply readList_encode
  rintro ⟨atom,historical⟩
  simp [recoverAtom,historical]

private def readInterface :
    (value : Option (Basis × Basis)) →
      Option { old : Option (HistoricalAtoms × HistoricalAtoms) //
        old.map (Prod.map embed embed) = value }
  | none => some ⟨none,rfl⟩
  | some (input,output) => do
    let first ← recover input
    let second ← recover output
    return ⟨some (first.val,second.val),by
      change some (embed first.val,embed second.val) = some (input,output)
      rw [first.property,second.property]⟩

structure ArtifactBasis (artifact : QleisliKernel.Qirf.Artifact) where
  signatures : List HistoricalAtoms
  rootInterface : Option (HistoricalAtoms × HistoricalAtoms)
  signaturesExact : signatures.map embed = artifact.entries.toList.map (·.signature)
  rootInterfaceExact : rootInterface.map (Prod.map embed embed) = artifact.rootInterface

def readArtifact (artifact : QleisliKernel.Qirf.Artifact) : Option (ArtifactBasis artifact) := do
  let signatures ← readList embed recover (artifact.entries.toList.map (·.signature))
  let rootInterface ← readInterface artifact.rootInterface
  return ⟨signatures.val,rootInterface.val,signatures.property,rootInterface.property⟩


private theorem readInterface_embed (basis : Option (HistoricalAtoms × HistoricalAtoms)) :
    (readInterface (basis.map (Prod.map embed embed))).isSome = true := by
  cases basis with
  | none => rfl
  | some pair =>
    rcases pair with ⟨input,output⟩
    simp only [Option.map_some,Prod.map_apply,readInterface,recover_embed]
    rfl

theorem readArtifact_complete {artifact : QleisliKernel.Qirf.Artifact} (basis : ArtifactBasis artifact) :
    (readArtifact artifact).isSome = true := by
  have entries : (readList embed recover (artifact.entries.toList.map (·.signature))).isSome = true := by
    rw [← basis.signaturesExact,readList_encode embed recover recover_embed]
    rfl
  have interface : (readInterface artifact.rootInterface).isSome = true := by
    rw [← basis.rootInterfaceExact]
    exact readInterface_embed basis.rootInterface
  unfold readArtifact
  cases selected : readList embed recover (artifact.entries.toList.map (·.signature)) <;>
    cases recovered : readInterface artifact.rootInterface <;> simp_all

open QleisliKernel.Protocol.Validity in
/-- The basis witness and both protected properties concern the original
artifact from one actual native success witness. -/
theorem acceptedOriginalRoot {bytes : ByteArray} {hasRequest : Bool} {work left : Nat}
    (binding : Acceptance bytes hasRequest work left) (basis : ArtifactBasis binding.artifact) :
    ∃ program, binding.artifact.programs[binding.artifact.root]? = some program ∧
      QleisliKernel.Semantics.Ownership.OwnershipSafe program ∧
      QleisliKernel.Semantics.ClassicalScope.ScopeSafe program ∧
      basis.signatures.map embed = binding.artifact.entries.toList.map (·.signature) ∧
      basis.rootInterface.map (Prod.map embed embed) = binding.artifact.rootInterface := by
  obtain ⟨checked,_,meaning⟩ := Qleisli.Qirf.Validity.inspect_sound _ _ _ _ _ binding.accepted
  exact ⟨checked.root.program,meaning.root.original,meaning.root.resources,meaning.root.scopes,
    basis.signaturesExact,basis.rootInterfaceExact⟩

end Qleisli.HistoricalBasis
