import Qleisli.FiniteBasisTransport
import Qleisli.HistoricalBasis

/-! Compare the candidate basis witness and the fixed continuity proof in
the same build. The fixed continuity replay uses its existing evidence.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

namespace Qleisli.HistoricalBasisReview
open Qleisli.HistoricalBasis
open QleisliKernel.Semantics.Finite

private def reviewedAtom (atom : FiniteBasisTransport.LegacyAtom) : HistoricalAtom :=
  ⟨FiniteBasisTransport.encodeAtom atom,by cases atom <;> rfl⟩

private theorem embed_reviewed (basis : List FiniteBasisTransport.LegacyAtom) :
    embed (basis.map reviewedAtom) = FiniteBasisTransport.encodeBasis basis := by
  simp only [embed,FiniteBasisTransport.encodeBasis,List.map_map]
  rfl

example (basis : List FiniteBasisTransport.LegacyAtom) :
    (recover (FiniteBasisTransport.encodeBasis basis)).isSome = true := by
  rw [← embed_reviewed basis,recover_embed]
  rfl

example (basis : List FiniteBasisTransport.LegacyAtom) :
    width (embed (basis.map reviewedAtom)) = FiniteBasisTransport.legacyWidth basis := by
  rw [embed_reviewed,FiniteBasisTransport.width_preserved]

example (basis : List FiniteBasisTransport.LegacyAtom) :
    QleisliKernel.Finite.basisValid (embed (basis.map reviewedAtom)) =
      FiniteBasisTransport.legacyValid basis := by
  rw [embed_reviewed,FiniteBasisTransport.basisValid_preserved]

example (basis : List FiniteBasisTransport.LegacyAtom) :
    QleisliKernel.Qirf.Validity.rootBasis (embed (basis.map reviewedAtom)) =
      FiniteBasisTransport.legacyRootValid basis := by
  rw [embed_reviewed,FiniteBasisTransport.rootBasis_preserved]

example (basis : List FiniteBasisTransport.LegacyAtom) (target : QleisliKernel.Qirf.Target) :
    QleisliKernel.Semantics.Qirf.targetProgram (embed (basis.map reviewedAtom)) target =
      FiniteBasisTransport.legacyTargetProgram basis target := by
  rw [embed_reviewed,FiniteBasisTransport.targetProgram_preserved]

example (bits : Nat) : (recover [.bits bits]).isSome = false := rfl

example : (recover [.unit]).isSome = true ∧ (recover [.bit]).isSome = true ∧
    (recover [.pair,.bit,.bit]).isSome = true ∧
    (recover [.tuple 3,.bit,.unit,.bit]).isSome = true := by decide

open QleisliKernel.Protocol.Validity in
example (bytes : ByteArray) (hasRequest : Bool) (work left : Nat)
    (ok : (check bytes).run work = (.ok hasRequest,left)) :
    ∃ binding : Acceptance bytes hasRequest work left, ∀ basis : ArtifactBasis binding.artifact,
      ∃ program, binding.artifact.programs[binding.artifact.root]? = some program ∧
        QleisliKernel.Semantics.Ownership.OwnershipSafe program ∧
        QleisliKernel.Semantics.ClassicalScope.ScopeSafe program ∧
        basis.signatures.map embed = binding.artifact.entries.toList.map (·.signature) ∧
        basis.rootInterface.map (Prod.map embed embed) = binding.artifact.rootInterface := by
  obtain ⟨binding⟩ := check_acceptance bytes hasRequest work left ok
  exact ⟨binding,acceptedOriginalRoot binding⟩


private def legacyAtom : HistoricalAtom → FiniteBasisTransport.LegacyAtom
  | ⟨.unit,_⟩ => .unit
  | ⟨.bit,_⟩ => .bit
  | ⟨.pair,_⟩ => .pair
  | ⟨.tuple arity,_⟩ => .tuple arity
  | ⟨.bits _,allowed⟩ => False.elim (by cases allowed)

private theorem legacyAtom_exact (value : HistoricalAtom) :
    FiniteBasisTransport.encodeAtom (legacyAtom value) = value.val := by
  rcases value with ⟨atom,allowed⟩
  cases atom <;> first | rfl | cases allowed

private def legacyBasis (basis : HistoricalAtoms) : List FiniteBasisTransport.LegacyAtom :=
  basis.map legacyAtom

private theorem legacyBasis_exact (basis : HistoricalAtoms) :
    FiniteBasisTransport.encodeBasis (legacyBasis basis) = embed basis := by
  simp only [legacyBasis,FiniteBasisTransport.encodeBasis,embed,List.map_map]
  apply List.map_congr_left
  intro atom _
  exact legacyAtom_exact atom

private def restoreEntry (entry : QleisliKernel.Qirf.Entry) (basis : HistoricalAtoms) :
    FiniteBasisTransport.LegacyEntry :=
  ⟨legacyBasis basis,entry.implementation,entry.target,entry.implementationName,
    entry.specificationName,entry.sources⟩

private theorem restoreEntries_exact (entries : List QleisliKernel.Qirf.Entry)
    (signatures : List HistoricalAtoms)
    (same : signatures.map embed = entries.map (·.signature)) :
    (List.zipWith restoreEntry entries signatures).map FiniteBasisTransport.encodeEntry = entries := by
  induction entries generalizing signatures with
  | nil => rfl
  | cons entry entries ih =>
    cases signatures with
    | nil => simp at same
    | cons signature signatures =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have current : FiniteBasisTransport.encodeEntry (restoreEntry entry signature) = entry := by
        cases entry
        simp [restoreEntry,FiniteBasisTransport.encodeEntry,legacyBasis_exact,head]
      simp only [List.zipWith_cons_cons,List.map_cons,current,ih signatures tail]

private def restoreArtifact {artifact : QleisliKernel.Qirf.Artifact} (basis : ArtifactBasis artifact) :
    FiniteBasisTransport.LegacyArtifact :=
  ⟨artifact.programs,(List.zipWith restoreEntry artifact.entries.toList basis.signatures).toArray,
    artifact.sources,artifact.root,basis.rootInterface.map (Prod.map legacyBasis legacyBasis)⟩

private theorem restoreArtifact_exact {artifact : QleisliKernel.Qirf.Artifact}
    (basis : ArtifactBasis artifact) : FiniteBasisTransport.encodeArtifact (restoreArtifact basis) = artifact := by
  have entries : ((List.zipWith restoreEntry artifact.entries.toList basis.signatures).toArray.map
      FiniteBasisTransport.encodeEntry) = artifact.entries := by
    apply Array.toList_inj.mp
    simpa only [Array.toList_map,List.toList_toArray] using
      restoreEntries_exact _ _ basis.signaturesExact
  have interface : ((basis.rootInterface.map (Prod.map legacyBasis legacyBasis)).map
      (fun (input,output) => (FiniteBasisTransport.encodeBasis input,
        FiniteBasisTransport.encodeBasis output))) = artifact.rootInterface := by
    rw [← basis.rootInterfaceExact]
    cases selected : basis.rootInterface with
    | none => rfl
    | some recovered =>
      rcases recovered with ⟨input,output⟩
      simp only [Option.map_some,Prod.map_apply,legacyBasis_exact]
  simp only [restoreArtifact,FiniteBasisTransport.encodeArtifact,entries,interface]

/-- The review adapter reconstructs the entire legacy artifact from the
successor's checked basis witness, including the verbatim original programs. -/
def readLegacyArtifact (artifact : QleisliKernel.Qirf.Artifact) :
    Option { original : FiniteBasisTransport.LegacyArtifact //
      FiniteBasisTransport.encodeArtifact original = artifact } :=
  (readArtifact artifact).map fun basis => ⟨restoreArtifact basis,restoreArtifact_exact basis⟩

open QleisliKernel.Protocol.Validity in
/-- An actual successful review read preserves both protected properties of
the decoded original root, with or without the native packet's request. -/
theorem accepted_recovered_legacy_root {bytes : ByteArray} {hasRequest : Bool} {work left : Nat}
    (binding : Acceptance bytes hasRequest work left)
    (historical : { original : FiniteBasisTransport.LegacyArtifact //
      FiniteBasisTransport.encodeArtifact original = binding.artifact })
    (success : readLegacyArtifact binding.artifact = some historical) :
    ∃ program, historical.val.programs[historical.val.root]? = some program ∧
      QleisliKernel.Semantics.Ownership.OwnershipSafe program ∧
      QleisliKernel.Semantics.ClassicalScope.ScopeSafe program := by
  unfold readLegacyArtifact at success
  cases read : readArtifact binding.artifact with
  | none => simp [read] at success
  | some basis =>
    simp only [read,Option.map_some,Option.some.injEq] at success
    subst historical
    obtain ⟨program,original,ownership,scope,_,_⟩ := acceptedOriginalRoot binding basis
    refine ⟨program,?_,ownership,scope⟩
    change (restoreArtifact basis).programs[(restoreArtifact basis).root]? = some program
    rw [← FiniteBasisTransport.originalRoot_preserved (restoreArtifact basis),restoreArtifact_exact]
    exact original

#print axioms accepted_recovered_legacy_root

end Qleisli.HistoricalBasisReview
