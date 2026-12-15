import QleisliKernel.Raw.ObservationLayer

/-! Dependency agreement through the complete actual observing reader.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Raw.ObservationAgreement
open QleisliKernel QleisliKernel.Semantics.Finite
open QleisliKernel.Raw.EventTransport

theorem read_ops (left right : List Dependency) (fuel : Nat) :
    ∀ initial operations, OpsAgree left right fuel operations →
      ReadAgrees left right fuel (Semantics.Observation.readOps fuel initial operations) := by
  induction fuel with
  | zero =>
    intro initial operations same actual impossible
    change none = some actual at impossible
    cases impossible
  | succ fuel ih =>
    intro initial operations same
    rw [read_succ fuel initial operations]
    exact layer_agrees left right fuel (Semantics.Observation.readOps fuel) ih initial operations same

end QleisliKernel.Raw.ObservationAgreement
