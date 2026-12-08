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

end Qleisli.HistoricalBasisReview
