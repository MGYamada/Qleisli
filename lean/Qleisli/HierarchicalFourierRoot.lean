import Qleisli.HierarchicalWiring
import Qleisli.HierarchicalFiniteUnitary
import QleisliKernel.Hierarchical.FourierRoot
import Qleisli.HierarchicalFourierRoute

/-! Actual outer Fourier coefficients under the bound finite H equations.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
P0 actual-entry/request binding; P1 reusable routing/composition lemmas.
Complete resource typing and native/finite-reader correspondence are separate
obligations. No producer whole-circuit matrix or routing summary is assumed. -/

namespace Qleisli.HierarchicalFourierRoot
open QleisliKernel.Hierarchical
open Artifact HierarchicalOperators HierarchicalSemantics HierarchicalFourier
open HierarchicalUnitary HierarchicalFiniteEvaluation
open scoped BigOperators Matrix

theorem identity_matrix (n : Nat) (op : Operator)
    (ready : HierarchicalWiring.At n (List.range n) op) : matrixAt n n op = 1 := by
  ext output input
  have selected : HierarchicalWiring.select (List.range n) (List.ofFn input) = List.ofFn input := by
    simpa [HierarchicalWiring.select] using range_select (List.ofFn input)
  rw [matrixAt,ready.2.2.2.2 (List.ofFn output) (List.ofFn input) (by simp) (by simp)]
  simp only [selected,List.ofFn_inj]
  simp [Matrix.one_apply]

/-- The actual composite checker constructs a Fourier entry with the complete
requested unitary interface. Both sets of finite obligations are explicit. -/
theorem checkAll_unitary (leaves : Leaves Operator) (artifact : Artifact)
    (order : Array Nat) (request : FourierRoot.Request) (wiringOrder : Array Nat)
    (checked : FourierRoot.Checked)
    (accepted : FourierRoot.checkAll artifact order request wiringOrder = .ok checked)
    (implementations : ∀ r ∈ checked.artifact.state.requests.toList,
      HierarchicalFiniteUnitary.Leaf leaves r)
    (hadamards : HierarchicalFourierRoute.ScheduledEquations leaves artifact checked.binding) :
    ∃ fuel actual, physical algebra leaves artifact fuel artifact.entry.implementation = some actual ∧
      HierarchicalTyping.UnitaryInterface request.interface actual ∧
      matrixAt request.width request.width actual = fourier request.width := by
  obtain ⟨ha,hb,_⟩ := FourierRoot.checkAll_conditions artifact order request wiringOrder checked accepted
  obtain ⟨fuel,actual,evaluated,_,_,matrix⟩ := HierarchicalFourierRoute.inspectScheduled_evaluates leaves
    artifact artifact.entry.implementation request wiringOrder _ checked.binding hb hadamards
  have routed := (FourierRoot.inspectScheduled_conditions _ _ _ _ _ _ hb).2
  obtain ⟨_,_,_,d,found,aligned,_⟩ := FourierRoot.inspectRouted_conditions _ _ _ _ _ routed
  have unitary := HierarchicalFiniteUnitary.checked_denotation_unitary leaves artifact order
    checked.artifact ha implementations d found fuel actual evaluated
  have header := (FourierRoot.aligned_fields request d aligned).2.1
  exact ⟨fuel,actual,evaluated,header ▸ unitary,matrix⟩

/-- Both inverse laws, including any finite reference extension, for that same
actual checked Fourier value. No extra semantic environment is assumed. -/
theorem checkAll_reference_laws {R : Type} [Fintype R] [DecidableEq R]
    (leaves : Leaves Operator) (artifact : Artifact) (order : Array Nat)
    (request : FourierRoot.Request) (wiringOrder : Array Nat) (checked : FourierRoot.Checked)
    (accepted : FourierRoot.checkAll artifact order request wiringOrder = .ok checked)
    (implementations : ∀ r ∈ checked.artifact.state.requests.toList,
      HierarchicalFiniteUnitary.Leaf leaves r)
    (hadamards : HierarchicalFourierRoute.ScheduledEquations leaves artifact checked.binding) :
    ∃ fuel actual, physical algebra leaves artifact fuel artifact.entry.implementation = some actual ∧
      matrixAt request.width request.width actual = fourier request.width ∧
      let n := width request.interface.inputs
      let joint := Matrix.kronecker (matrixAt n n actual) (1 : Matrix R R ℂ)
      jointᴴ * joint = 1 ∧ joint * jointᴴ = 1 := by
  obtain ⟨fuel,actual,evaluated,unitary,matrix⟩ :=
    checkAll_unitary leaves artifact order request wiringOrder checked accepted implementations hadamards
  exact ⟨fuel,actual,evaluated,matrix,HierarchicalUnitary.reference_unitary unitary.1⟩

end Qleisli.HierarchicalFourierRoot
