import Qleisli.HistoricalDenotation

/-! Fixed specialization of the recovered basis on the original caller.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

namespace Qleisli.RecoveredBasisReview
open HistoricalBasis QleisliKernel QleisliKernel.Protocol.Validity

example (bytes : ByteArray) (hasRequest : Bool) (work left : Nat)
    (ok : (check bytes).run work = (.ok hasRequest,left)) :
    ∃ (binding : Acceptance bytes hasRequest work left) (checked : Qirf.Validity.Checked),
      binding.artifact.programs[binding.artifact.root]? = some checked.root.program ∧
      Semantics.Ownership.OwnershipSafe checked.root.program ∧
      Semantics.ClassicalScope.ScopeSafe checked.root.program ∧
      Qirf.Validity.portInterfaceValid binding.artifact checked.root.program = true ∧
      ∀ (basis : ArtifactBasis binding.artifact) (request : Qirf.Validity.Request),
        binding.requirement = some request →
        ∃ (input : HistoricalAtoms) (equation : Qirf.Validity.Equation),
          (readRequest binding.requestBytes).run binding.afterArtifact =
            (.ok (some request),binding.afterRequest) ∧
          basis.rootInterface = some (input,input) ∧ embed input = request.signature ∧
          checked.equation = some equation ∧
          (request.sources = none ∨ request.sources = some binding.artifact.sources) ∧
          tableProgram input request.target = some equation.target ∧
          Qleisli.Semantics.Qirf.FiniteContract checked.root.dependencies checked.root.program
            (embed input) request.target equation.actual :=
  acceptedDenotation bytes hasRequest work left ok

example (atom : Semantics.Finite.Atom) :
    historicalConstructor atom = match atom with
      | .bits _ => false
      | _ => true := by
  cases atom <;> rfl

example (basis : HistoricalAtoms) : embed basis = basis.map Subtype.val := rfl

example (basis : HistoricalAtoms) (n : Nat) :
    Semantics.Finite.Atom.bits n ∉ embed basis := excludesAtomic basis n

example (basis : HistoricalAtoms) : recover (embed basis) = some ⟨basis,rfl⟩ :=
  recover_embed basis

example (basis : HistoricalAtoms) :
    Semantics.Finite.width (embed basis) = bitCount basis ∧
    Finite.basisValid (embed basis) = tableBasis basis ∧
    Qirf.Validity.rootBasis (embed basis) = squareBasis basis :=
  ⟨width_embed basis,table_embed basis,square_embed basis⟩

example (artifact : Qirf.Artifact) (basis : ArtifactBasis artifact)
    (program : Semantics.Observation.Program) :
    Qirf.Validity.interfaceValid artifact program = squareInterface basis.rootInterface program :=
  squareInterface_exact basis program

example (basis : HistoricalAtoms) (target : Qirf.Target) :
    Semantics.Qirf.targetProgram (embed basis) target = tableProgram basis target :=
  tableProgram_embed basis target

/-- Exercise the elaborator on the corresponding bad projections as well
as the correct ones. No success witness is assumed for an unrelated root. -/
example (bytes : ByteArray) (hasRequest : Bool) (work left : Nat)
    (ok : (check bytes).run work = (.ok hasRequest,left)) (_other : Qirf.Artifact) :
    ∃ (binding : Acceptance bytes hasRequest work left) (program : Semantics.Observation.Program),
      binding.artifact.programs[binding.artifact.root]? = some program ∧
      Semantics.Ownership.OwnershipSafe program ∧ Semantics.ClassicalScope.ScopeSafe program := by
  obtain ⟨binding,checked,selected,ownership,scope,_⟩ :=
    acceptedDenotation bytes hasRequest work left ok
  refine ⟨binding,checked.root.program,?_,?_⟩
  · fail_if_success exact (show _other.programs[_other.root]? = some checked.root.program from selected)
    exact selected
  · fail_if_success exact ownership
    fail_if_success exact scope
    exact ⟨ownership,scope⟩

example (input : HistoricalAtoms) (target : Qirf.Target) :
    Semantics.Qirf.targetProgram (embed input) target = tableProgram input target := by
  fail_if_success exact tableProgram_embed input.reverse target
  exact tableProgram_embed input target

end Qleisli.RecoveredBasisReview
