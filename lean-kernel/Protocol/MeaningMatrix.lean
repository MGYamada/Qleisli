import QleisliKernel.Semantics.SourceMeaning
import Protocol.SourceUsage
import QleisliKernel.CoefficientParadigm

/-! Match source port codes and check exact coefficient wires against
the selected domain. Source equations live in Semantics.SourceMeaning.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceContracts
open Semantics.Exact Semantics.SourceMeaning

inductive Failure where
  | usage (reason : SourceUsage.Failure)
  | unsupported | capacity | binding | equation | missing | invalid | coefficient
  deriving BEq, DecidableEq, Repr

def space : Semantics.SymbolicBasis.Code → Except Failure Space
  | [.fixed .unit] => .ok .unit
  | [.fixed .bit] => .ok .bit
  | _ => .error .unsupported

def coordinates (matrix : Matrix) : Except Failure (List String) :=
  matrix.entries.mapM fun value => do
    let .ok s := RInfScalar.checkedFromLegacy (CoefficientParadigm.finiteCoordinates value)
      | throw .coefficient
    return RInfScalar.encode s

/-- These profiles encode the same finite entries. A broader carrier never
widens the supported source operations. Check the actual coefficient wires. -/
def admits (domain : CoefficientParadigm.Paradigm) (wire : String) : Bool :=
  wire.utf8ByteSize ≤ 256 && (CoefficientParadigm.check domain wire.toUTF8).isOk

theorem coefficient_checked {p wire} (accepted : admits p wire = true) :
    ∃ scalar : RInfScalar.Scalar, RInfScalar.decodeBytes wire.toUTF8 = .ok scalar ∧
      scalar.Canonical ∧ CoefficientParadigm.admits p scalar = true := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true _ _ |>.mp accepted
  cases h : CoefficientParadigm.check p wire.toUTF8 with
  | error _ =>
    rw [h] at ok
    change false = true at ok
    contradiction
  | ok member => exact ⟨member.scalar,member.decoded,member.canonical,member.inDomain⟩

end QleisliKernel.Protocol.SourceContracts
