import LegacyForward
import LegacyReverseDyadic

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std WP QleisliKernel

namespace RInfScalarResearch

def kernelLegacyCoordinates (a b c d : DenominatorPair) :
    Except RInfScalar.Error RInfScalar.LegacyCoordinates := do
  let coordinate (pair : DenominatorPair) := RInfScalar.legacyCoordinate pair.1.val pair.2.val
  return ⟨← coordinate a, ← coordinate b, ← coordinate c, ← coordinate d⟩

def toKernelLegacyResult :
    core.result.Result RustScalar.contract.exact.Exact RustScalar.contract.exact.ExactError →
      Except RInfScalar.Error RInfScalar.LegacyCoordinates
  | .Ok value => .ok (toKernelLegacy value)
  | .Err _ => .error .capacity

/-- Four exact Rust coordinate constructions have the same result as the Lean traversal. -/
theorem extracted_legacy_pack_agrees (a b c d : DenominatorPair) :
    RustScalar.contract.exact.Exact.from_dyadics (Array.make 4#usize [a, b, c, d]) ⦃ answer =>
      kernelLegacyCoordinates a b c d = toKernelLegacyResult answer ⦄ := by
  let pairs := Array.make 4#usize [a, b, c, d]
  have atA : Array.index_usize pairs 0#usize = .ok a := rfl
  have atB : Array.index_usize pairs 1#usize = .ok b := rfl
  have atC : Array.index_usize pairs 2#usize = .ok c := rfl
  have atD : Array.index_usize pairs 3#usize = .ok d := rfl
  unfold RustScalar.contract.exact.Exact.from_dyadics kernelLegacyCoordinates
  rw [atA, atB, atC, atD]
  simp only [Std.bind_ok]
  obtain ⟨an, ae⟩ := a
  obtain ⟨bn, be⟩ := b
  obtain ⟨cn, ce⟩ := c
  obtain ⟨dn, de⟩ := d
  dsimp only
  apply spec_bind (extracted_legacy_dyadic_agrees an ae)
  intro resultA sameA
  rw [sameA]
  cases resultA with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelLegacyDyadicResult, toKernelLegacyResult,
      Bind.bind, Except.bind, spec_ok]
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Bind.bind, Except.bind, toKernelLegacyDyadicResult]
    apply spec_bind (extracted_legacy_dyadic_agrees bn be)
    intro resultB sameB
    rw [sameB]
    cases resultB with
    | Err _ =>
      simp only [Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, toKernelLegacyDyadicResult, toKernelLegacyResult,
        Bind.bind, spec_ok]
    | Ok b =>
      simp only [Std.bind_ok, toKernelLegacyDyadicResult]
      apply spec_bind (extracted_legacy_dyadic_agrees cn ce)
      intro resultC sameC
      rw [sameC]
      cases resultC with
      | Err _ =>
        simp only [Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, toKernelLegacyDyadicResult, toKernelLegacyResult,
          Bind.bind, spec_ok]
      | Ok c =>
        simp only [Std.bind_ok, toKernelLegacyDyadicResult]
        apply spec_bind (extracted_legacy_dyadic_agrees dn de)
        intro resultD sameD
        rw [sameD]
        cases resultD <;>
          simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, toKernelLegacyDyadicResult, toKernelLegacyResult,
            Bind.bind, spec_ok, pure, Except.pure]
        rfl

#print axioms extracted_legacy_pack_agrees

end RInfScalarResearch
