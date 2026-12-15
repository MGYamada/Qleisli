import Qleisli.HistoricalRawBasisReview

/-! Independent typed qualification of the historical Raw and basis reader.
Both protected properties apply to the original ordinary QLV1 root.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

open QleisliKernel QleisliKernel.Protocol.Validity QleisliKernel.Semantics
open Qleisli.RawRepresentationTransport

example (historical : LegacyArtifact) :
    (Qleisli.HistoricalRawBasisReview.readArtifact (encodeArtifact historical)).isSome = true :=
  Qleisli.HistoricalRawBasisReview.readArtifact_complete historical

example (request : Qirf.Validity.Request) (basis : Qleisli.HistoricalBasis.HistoricalAtoms)
    (encoded : Qleisli.HistoricalBasis.embed basis = request.signature) :
    (Qleisli.HistoricalBasis.recover request.signature).isSome = true := by
  rw [← encoded,Qleisli.HistoricalBasis.recover_embed]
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
        (basis : { old : Qleisli.HistoricalBasis.HistoricalAtoms //
          Qleisli.HistoricalBasis.embed old = request.signature }),
        Qleisli.HistoricalRawBasisReview.readArtifact binding.artifact = some historical →
        Qleisli.HistoricalBasis.recover request.signature = some basis →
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
          Qleisli.HistoricalBasis.tableProgram basis.val request.target = some equation.target ∧
          Qleisli.Semantics.Qirf.FiniteContract checked.root.dependencies checked.root.program
            (Qleisli.HistoricalBasis.embed basis.val) request.target equation.actual := by
  obtain ⟨binding⟩ := check_acceptance bytes true work left ok
  exact ⟨binding,fun request supplied historical basis _ _ =>
    Qleisli.HistoricalRawBasisReview.accepted_original_request binding request supplied historical basis⟩

/- The encoder retains the original dependency implementation and target,
names, complete source list and both ordered root interfaces. -/
example (entry : HistoricalEntry) :
    encodeEntry entry =
      ⟨Qleisli.HistoricalBasis.embed entry.signature,entry.implementation,entry.target,
       entry.implementationName,entry.specificationName,entry.sources⟩ := rfl

example (old : LegacyArtifact) :
    encodeArtifact old =
      ⟨old.programs.map encodeProgram,old.entries.map encodeEntry,old.sources,old.root,
       old.rootInterface.map (Prod.map Qleisli.HistoricalBasis.embed Qleisli.HistoricalBasis.embed)⟩ := rfl

#print axioms Qleisli.HistoricalBasis.embed_injective
#print axioms Qleisli.HistoricalBasis.excludesAtomic
#print axioms Qleisli.HistoricalBasis.recover_embed
#print axioms Qleisli.HistoricalBasis.width_embed
#print axioms Qleisli.HistoricalBasis.table_embed
#print axioms Qleisli.HistoricalBasis.square_embed
#print axioms Qleisli.HistoricalBasis.squareInterface_exact
#print axioms Qleisli.HistoricalBasis.tableProgram_embed
#print axioms Qleisli.HistoricalBasis.acceptedDenotation
#print axioms Qleisli.HistoricalRawBasisReview.readArtifact_complete
#print axioms Qleisli.HistoricalRawBasisReview.accepted_original_root
#print axioms Qleisli.HistoricalRawBasisReview.accepted_original_request
