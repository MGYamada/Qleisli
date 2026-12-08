import Qleisli

/-! Independent typed qualification of the historical Raw and basis reader.
Both protected properties apply to the original ordinary QLV1 root.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

open QleisliKernel QleisliKernel.Protocol.Validity QleisliKernel.Semantics
open Qleisli.RawRepresentationTransport

example (historical : LegacyArtifact) :
    (Qleisli.HistoricalRawBasisReview.readArtifact (encodeArtifact historical)).isSome = true :=
  Qleisli.HistoricalRawBasisReview.readArtifact_complete historical

example (request : Qirf.Validity.Request) (basis : List Qleisli.FiniteBasisTransport.LegacyAtom)
    (encoded : Qleisli.FiniteBasisTransport.encodeBasis basis = request.signature) :
    (Qleisli.HistoricalBasisReview.readLegacyRequestBasis request).isSome = true := by
  let atoms : Qleisli.HistoricalBasis.HistoricalAtoms :=
    basis.map fun atom => ⟨Qleisli.FiniteBasisTransport.encodeAtom atom,by cases atom <;> rfl⟩
  have image : Qleisli.HistoricalBasis.embed atoms = request.signature := by
    rw [← encoded]
    simp only [Qleisli.HistoricalBasis.embed,atoms,Qleisli.FiniteBasisTransport.encodeBasis,List.map_map]
    rfl
  unfold Qleisli.HistoricalBasisReview.readLegacyRequestBasis
  rw [Option.isSome_map,← image,Qleisli.HistoricalBasis.recover_embed]
  rfl

example (bytes : ByteArray) (hasRequest : Bool) (work left : Nat)
    (ok : (check bytes).run work = (.ok hasRequest,left)) :
    ∃ binding : Acceptance bytes hasRequest work left,
      ∀ historical : { old : LegacyArtifact // encodeArtifact old = binding.artifact },
        Qleisli.HistoricalRawBasisReview.readArtifact binding.artifact = some historical →
        ∃ program, historical.val.programs[historical.val.root]? = some program ∧
          binding.artifact.programs[binding.artifact.root]? = some (encodeProgram program) ∧
          Qleisli.Semantics.RawLegacy.Ownership.OwnershipSafe program ∧
          Qleisli.Semantics.RawLegacy.ClassicalScope.ScopeSafe program ∧
          Observation.read (encodeProgram program) =
            (Qleisli.Semantics.RawLegacy.Observation.read program).map encodeObservationPrepared := by
  obtain ⟨binding⟩ := check_acceptance bytes hasRequest work left ok
  exact ⟨binding,fun historical _ => Qleisli.HistoricalRawBasisReview.accepted_original_root binding historical⟩

example (bytes : ByteArray) (work left : Nat)
    (ok : (check bytes).run work = (.ok true,left)) :
    ∃ binding : Acceptance bytes true work left,
      ∀ (request : Qirf.Validity.Request) (_ : binding.requirement = some request)
        (historical : { old : LegacyArtifact // encodeArtifact old = binding.artifact })
        (basis : { old : List Qleisli.FiniteBasisTransport.LegacyAtom //
          Qleisli.FiniteBasisTransport.encodeBasis old = request.signature }),
        Qleisli.HistoricalRawBasisReview.readArtifact binding.artifact = some historical →
        Qleisli.HistoricalBasisReview.readLegacyRequestBasis request = some basis →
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
          Qleisli.FiniteBasisTransport.legacyTargetProgram basis.val request.target = some equation.target ∧
          Qleisli.Semantics.Qirf.FiniteContract checked.root.dependencies checked.root.program
            (Qleisli.FiniteBasisTransport.encodeBasis basis.val) request.target equation.actual := by
  obtain ⟨binding⟩ := check_acceptance bytes true work left ok
  exact ⟨binding,fun request supplied historical basis _ _ =>
    Qleisli.HistoricalRawBasisReview.accepted_original_request binding request supplied historical basis⟩
