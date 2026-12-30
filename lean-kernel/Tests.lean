import QleisliKernel
import QleisliKernel.Tests.FiniteRestriction
import QleisliKernel.Tests.SourceJudgmentFixture
import QleisliKernel.Tests.RawSector
import QleisliKernel.Tests.QirfSector
import QleisliKernel.Tests.HierarchyControl
import QleisliKernel.Tests.FourierWord
import QleisliKernel.Tests.ComputedSectors
import QleisliKernel.Tests.StructuralXor
import QleisliKernel.Tests.StructuralXorPredicate
import QleisliKernel.Tests.StructuralComputedUse
import QleisliKernel.Tests.StructuralComputedRaw
import QleisliKernel.Tests.NominalSector
import QleisliKernel.Tests.SectorArms
import QleisliKernel.Tests.SourceQuantum
import QleisliKernel.Tests.SourceEntries
import QleisliKernel.Tests.DependencySnapshots
import QleisliKernel.Tests.ArmBody
import QleisliKernel.Tests.QuantumMoves
import QleisliKernel.Tests.QuantumBody
import QleisliKernel.Tests.QuantumSequence
import QleisliKernel.Tests.RawOwnerFlow
import QleisliKernel.Tests.PureInterval
import QleisliKernel.Tests.SourceSequence
import QleisliKernel.Tests.SequenceSector
import QleisliKernel.Tests.CallSyntaxTests
import QleisliKernel.Tests.StatementSyntaxTests
import QleisliKernel.Tests.SourceLookupTests
import QleisliKernel.Tests.CallNameTests
import QleisliKernel.Tests.ModuleHeaderTests
import QleisliKernel.Tests.SourceContextTests
import QleisliKernel.Tests.SourceTraceTests
import QleisliKernel.Tests.SourceTraceCacheTests
import QleisliKernel.Tests.SourceCalls
import QleisliKernel.Tests.SourceRuntimeTrace
import QleisliKernel.Tests.GenericPhase
import QleisliKernel.Tests.MeaningTransfer
import QleisliKernel.Tests.OperationAccess
import QleisliKernel.Tests.OperationIRMeaning
import QleisliKernel.Tests.OperationOccurrences
import QleisliKernel.Tests.OperationReceipts
import QleisliKernel.Tests.QuantumPrimitiveArms
import QleisliKernel.Tests.SourceOperationForwarding
import QleisliKernel.Tests.SourceEffectClosure
import QleisliKernel.Tests.SourceNominalSyntax
import QleisliKernel.Tests.SourceNominal
import QleisliKernel.Tests.SourceRuntimeNominalValue
import QleisliKernel.Tests.SourceRuntimeTransform
import QleisliKernel.Tests.SourceStaticControlSyntax
import QleisliKernel.Tests.SourceStaticSelection
import QleisliKernel.Tests.RuntimeInterval
import QleisliKernel.Tests.RuntimeOwnerPhis
import QleisliKernel.Tests.RuntimeSourceBoundary
import QleisliKernel.Tests.RuntimePrimitiveAction
import QleisliKernel.Tests.RuntimeStaticPrimitive
import QleisliKernel.Tests.RuntimeStaticSequence
import QleisliKernel.Tests.RuntimeStaticNamed
import QleisliKernel.Tests.RuntimeStaticBasisNatNamed
import QleisliKernel.Tests.RuntimeStaticObservingNamed
import QleisliKernel.Tests.RuntimeStaticEvents
import QleisliKernel.Tests.RuntimeStaticBasisNatObserving
import QleisliKernel.Tests.RuntimeObservationAction
import QleisliKernel.Tests.GenericTypeTrace
import QleisliKernel.Tests.GenericBasisInstance
import QleisliKernel.Tests.SourceCallStack
import QleisliKernel.Tests.SourceMatchSyntax
import QleisliKernel.Tests.SourceRuntimeBasisBindings
import QleisliKernel.Tests.SourceRuntimeNominal
import QleisliKernel.Tests.SourceRuntimeOrdinary
import QleisliKernel.Tests.RuntimeStructuredRoot
import QleisliKernel.Tests.RuntimeMaterialization
import QleisliKernel.Tests.RuntimePureBody
import QleisliKernel.Tests.RuntimeProviderHeaders
import QleisliKernel.Tests.GenericCatalogue
import QleisliKernel.Tests.GenericDefinitionPrepared
import QleisliKernel.Tests.GenericOperation
import QleisliKernel.Tests.GenericDuties
import QleisliKernel.Tests.GenericActivities
import QleisliKernel.Tests.GenericOperationSubstitute
import QleisliKernel.Tests.GenericDutyQueue
import QleisliKernel.Tests.GenericDutyPrepared
import QleisliKernel.Tests.SourceMeaningOrdinary
import QleisliKernel.Tests.SourceMeaningAction
import QleisliKernel.Tests.RuntimePreparedSource
import QleisliKernel.Tests.RuntimeMeaningCaller
import QleisliKernel.Tests.RuntimeSelectionMeaning
import QleisliKernel.Tests.RuntimeOperationTree
import QleisliKernel.Tests.RuntimeOrdinaryBranchCalls
import QleisliKernel.Tests.RuntimeOriginalHistory
import QleisliKernel.Tests.SourceMeaningPrepared
import QleisliKernel.Tests.SourceClassicalExecution
import QleisliKernel.Tests.SourcePendingMeaning
import QleisliKernel.Tests.SourceDutySlots
import QleisliKernel.Tests.SourceDutyProviderFresh
import QleisliKernel.Tests.SourceDutyProviderBare
import QleisliKernel.Tests.SourceDutyProviderApplied
import QleisliKernel.Tests.SourceDutyProviderBareBody
import QleisliKernel.Tests.SourceDutyProviderLedger
import QleisliKernel.Tests.SourceDutyProviderLedgerApplied
import QleisliKernel.Tests.SourceDutyProviderHeader
import QleisliKernel.Tests.SourceDutyProviderBody
import QleisliKernel.Tests.GenericCatalogueOriginals
import QleisliKernel.Tests.SourceComputedSyntax
import QleisliKernel.Tests.SourceRuntimeMatch
import QleisliKernel.Tests.SourceRuntimeRecursion
import QleisliKernel.Tests.SourceRuntimeStatic
import QleisliKernel.Tests.ContextSectorStages
import QleisliKernel.Tests.ContextImportRows
import QleisliKernel.Tests.SourceImportRows
import QleisliKernel.Tests.SourceTypeSharing
import QleisliKernel.Tests.SourceRuntimeSetup
import QleisliKernel.Tests.SourceBodyRecheck
import QleisliKernel.Tests.SourceSuppliedLeaf
import QleisliKernel.Tests.ContextSource
import QleisliKernel.Tests.QuantumSelectionSyntax
import QleisliKernel.Tests.SourceRuntimeQif
import QleisliKernel.Tests.SourceRuntimeEmpty
import QleisliKernel.Tests.SourceRuntimeComputed
import Protocol.ExecutionView.CheckedQmatchV5
import QleisliKernel.Tests.SourceRuntimeRegisters
import QleisliKernel.Tests.SourceRuntimePatterns
import QleisliKernel.Tests.NaturalNames
import QleisliKernel.Tests.RuntimeOrdinarySSA
import QleisliKernel.Tests.RuntimeOrdinaryPhis
import QleisliKernel.Tests.RuntimeOrdinaryStreamedPhis
import QleisliKernel.Tests.RuntimeOrdinaryBody
import QleisliKernel.Tests.RuntimeOrdinaryInputs
import QleisliKernel.Tests.RuntimeOrdinaryHistories
import QleisliKernel.Tests.RuntimeBodyMixed
import QleisliKernel.Tests.RuntimeStructuralAction
import QleisliKernel.Tests.SourceMeaning
import QleisliKernel.Tests.StaticBasisActual
import QleisliKernel.Tests.StaticCallPremises
import QleisliKernel.Tests.StaticKinds
import QleisliKernel.Tests.StaticOperation
import QleisliKernel.Tests.SymbolicTypes
import QleisliKernel.Tests.TypeNaturalRows
import QleisliKernel.Tests.SourceBasisFunction
import QleisliKernel.Tests.PrimitiveActionTests
import QleisliKernel.Tests.RawTraceTests
import QleisliKernel.Tests.PhaseSourceContext
import QleisliKernel.Tests.SourceNaturalAliases
import QleisliKernel.Tests.OwnerBoundariesTests
import QleisliKernel.Tests.ContextSectorTests
import QleisliKernel.Tests.ContextSectorCost
import QleisliKernel.Tests.RawTraceCost
import QleisliKernel.Tests.RawTraceMeterTests
import QleisliKernel.Tests.CallCoordinateTests
import QleisliKernel.Tests.PreparedIntervalTests
import QleisliKernel.Tests.SequenceSectorSharingTests
import QleisliKernel.Tests.ContextIntervalContinuity
import QleisliKernel.Tests.OriginalSelectionContinuity
import QleisliKernel.Tests.RawTraceMeterContinuity
import QleisliKernel.Tests.RuntimeSignature
import QleisliKernel.Tests.RuntimeStaticHeader
import QleisliKernel.Tests.RuntimeStorage
import QleisliKernel.Tests.RuntimeCode
import QleisliKernel.Tests.RuntimeFamily
import Protocol.ExecutionView.CheckedQmatch
import Protocol.ExecutionView.StructuralComputed
import QleisliKernel.Tests.SourceMembers
import QleisliKernel.Tests.OrdinaryInputs
import QleisliKernel.Tests.WideScalar
import QleisliKernel.Qirf.ControlAccess
import Protocol.NativeContext.Bindings
import Protocol.SourceJudgment
import Protocol.StructuralLowering
import Protocol.SourceUsage
import Protocol.SourceContracts

/-! Pure kernel regressions. Copyright 2026 Qleisli Project Contributors. Apache-2.0. -/

open QleisliKernel

namespace IsometryVocabularyTests

-- Use the real public aliases in exhaustive patterns. Historical constructor
-- spellings below test compatibility; they are not a second canonical name.
namespace Raw
open QleisliKernel.Semantics.Raw
private def classify : Effect → Nat
  | .unitary => 0
  | .isometry => 1
  | .observe => 2
example : Effect.isometry = Effect.iso := rfl
example : classify .iso = 1 := rfl
example : classify .isometry = 1 := rfl
example : classify .unitary = 0 := rfl
example : classify .observe = 2 := rfl
end Raw

namespace Hierarchical
open QleisliKernel.Hierarchical.Artifact
private def classify : Effect → Nat
  | .unitary => 0
  | .isometry => 1
  | .observe => 2
example : Effect.isometry = Effect.iso := rfl
example : classify .iso = 1 := rfl
example : classify .isometry = 1 := rfl
example : classify .unitary = 0 := rfl
example : classify .observe = 2 := rfl
end Hierarchical

namespace QftGraph
open QleisliKernel.QftGraph
private def classify : Effect → Nat
  | .unitary => 0
  | .isometry => 1
  | .observe => 2
example : Effect.isometry = Effect.iso := rfl
example : classify .iso = 1 := rfl
example : classify .isometry = 1 := rfl
example : classify .unitary = 0 := rfl
example : classify .observe = 2 := rfl
end QftGraph

end IsometryVocabularyTests

namespace RawUnitTests
open QleisliKernel.Raw

-- One suspended physical owner, one empty owner and a consumed identity.
private def frame : Raw.State :=
  ⟨[⟨7,[3],1⟩,⟨8,[],0⟩],[7,8,5],[3],[3],true⟩

example : (Unit.pack {} 0).map (fun t => (t.state,t.events)) =
    .ok (⟨[⟨0,[],0⟩],[0],[],[],false⟩,[]) := by cbv
example : Unit.pack frame 5 = .error .invalid := by rfl
example : Unit.pack frame 7 = .error .invalid := by rfl
example : Unit.pack frame 4294967296 = .error .invalid := by rfl
example : Unit.unpack frame 7 = .error .invalid := by rfl
example : Unit.unpack frame 5 = .error .invalid := by rfl
example : (Unit.unpack frame 8).map (fun t => (t.state,t.events)) =
    .ok (⟨[⟨7,[3],1⟩],[7,8,5],[3],[3],true⟩,[]) := by cbv
example : ((Unit.pack frame 9).bind (fun t => Unit.unpack t.state 9)).map (·.state) =
    .ok {frame with seenTokens := [7,8,5,9]} := by cbv
-- An empty wire list never justifies an invalid recorded bit count.
example : Unit.unpack ⟨[⟨0,[],1⟩],[0],[],[],false⟩ 0 = .error .invalid := by rfl

-- The real dispatcher, including globally issued empty owners.
example : (Raw.dispatch [] frame (.packUnit 9)).map (fun t => (t.state,t.events)) =
    .ok (⟨[⟨7,[3],1⟩,⟨8,[],0⟩,⟨9,[],0⟩],[7,8,5,9],[3],[3],true⟩,[]) := by cbv
example : Raw.dispatch [] frame (.packUnit 5) = .error .invalid := by rfl
example : Raw.dispatch [] frame (.unpackUnit 7) = .error .invalid := by rfl
example : (Raw.dispatch [] frame (.unpackUnit 8)).map (·.state) =
    .ok (⟨[⟨7,[3],1⟩],[7,8,5],[3],[3],true⟩) := by cbv
example : (Raw.prepare [] ⟨[],[.packUnit 0,.unpackUnit 0],[],.unitary⟩).map (·.state.iso) =
    .ok false := by cbv
example : Raw.prepare [] ⟨[],[.packUnit 0,.unpackUnit 0,.packUnit 0],[0],.unitary⟩ =
    .error .invalid := by rfl
example : Raw.prepare [] ⟨[],[.packUnit 0,.unpackUnit 0,.unpackUnit 0],[],.unitary⟩ =
    .error .invalid := by rfl

end RawUnitTests

namespace ExactTests
open QleisliKernel.Semantics.Exact QleisliKernel.Exact

example : Coefficient.make 8 3 = .ok (.integer 1) := by cbv
example : Coefficient.make 0 4294967295 = .ok (.integer 0) := by cbv
example : Coefficient.make 1 127 = .error .arithmeticCapacity := by cbv
example : Coefficient.make 2 127 = .ok ⟨1, 126⟩ := by cbv
example : Coefficient.neg ⟨-(2 ^ 127), 0⟩ = .error .arithmeticCapacity := by cbv
example : (charge 3).run 2 = (.error (.workLimit 3), 2) := by cbv
example : (charge 3).run 4 = (.ok (), 1) := by cbv
example : Scalar.phase 4 ≠ Scalar.one := by decide
example : Matrix.identity 0 = .error .dimension := by cbv

end ExactTests

namespace SourceBudgetTests
open QleisliKernel QleisliKernel.Finite

-- Each receipt must pay for its own reference to the original row.
private def row : Qirf.Entry := ⟨[],0,.circuit 0,"impl","spec",[0]⟩
private def repeated : Qirf.Artifact := ⟨#[],#[row,row],#[("p","src")],0,none⟩

example : Qirf.sourceWork repeated = 10 := by cbv
example : (Qirf.reserveSources repeated (.separate 10)).run 0 =
    (.ok (.separate 0),0) := by cbv
example : (Qirf.reserveSources repeated (.separate 9)).run 100 =
    (.error (.sourceWorkLimit (exactWorkLimit - 9) 10),100) := by cbv
example : (Qirf.reserveSources repeated .shared).run 9 =
    (.error (.arithmetic (.workLimit 10)),9) := by cbv
example : (SourceBudget.start.run (throw .invalid : WorkM Unit)).run 1 =
    (.error .invalid,1) := by cbv

end SourceBudgetTests

namespace ControlAccessTests
open QleisliKernel.Semantics.Exact QleisliKernel.Semantics.Finite
open QleisliKernel.Semantics.Observation QleisliKernel.Qirf

-- These original bodies pass graph, ownership, interface and reconstruction
-- checks. No proposed matrix or producer acceptance flag is supplied.
private def body (bits : Nat) (steps : List Step) : Program :=
  ⟨[⟨0,List.range bits,bits⟩],[],[.pure (.applyUnitary 0 1 steps)],
    [1],[],.unitary⟩

private def original (signature : Basis) (steps : List Step) : Qirf.Artifact :=
  ⟨#[body (width signature) steps],#[],#[],0,some (signature,signature)⟩

private def accepts (artifact : Qirf.Artifact) (signature : Basis) (axes : List Nat) : Bool :=
  ((Qirf.ControlAccess.check artifact #[0] signature axes).run 2000000).1.isOk

private def pair : Basis := [.pair,.bit,.bit]
private def cnot : List Step := [⟨[],.monomial [0,1] [0,3,2,1] [0,0,0,0]⟩]
private def phase : List Step := [⟨[],.monomial [0,1] [0,1,2,3] [0,0,0,4]⟩]

example : accepts (original pair cnot) pair [0] = true := by decide +kernel
-- The target sector changes even though the complete operation is unitary.
example : accepts (original pair cnot) pair [1] = false := by decide +kernel
example : accepts (original pair phase) pair [0,1] = true := by decide +kernel
example : accepts (original [.bit] [⟨[],.hadamard 0⟩]) [.bit] [0] = false := by decide +kernel
example : accepts (original pair cnot) pair [0,0] = false := by decide +kernel
example : accepts (original pair cnot) pair [2] = false := by decide +kernel
example : accepts (original pair cnot) [.bits 2] [0] = false := by decide +kernel
-- A quantum Unit retains its logical owner and exact nontrivial phase.
example : accepts (original [.unit] [⟨[],.monomial [] [0] [4]⟩]) [.unit] [] = true := by decide +kernel
example : accepts {(original pair cnot) with root := 1} pair [0] = false := by decide +kernel
example : accepts {(original pair cnot) with programs := #[body 2 [⟨[],.hadamard 0⟩]]}
    pair [0] = false := by decide +kernel

-- A closed dependency is freshly checked against its original specification.
private def dependency (implementation : List Step) : Qirf.Artifact :=
  ⟨#[body 2 implementation,body 2 cnot,body 2 [⟨[],.contract [0,1] 0 false⟩]],
    #[⟨pair,0,.circuit 1,"implementation","specification",[]⟩],#[],2,some (pair,pair)⟩
example : ((Qirf.ControlAccess.check (dependency cnot) #[0,1,3,2] pair [0]).run 2000000).1.isOk = true :=
  by decide +kernel
example : ((Qirf.ControlAccess.check (dependency [⟨[],.hadamard 0⟩]) #[0,1,3,2] pair [0]).run 2000000).1.isOk = false :=
  by decide +kernel
example : ((Qirf.ControlAccess.check (original pair cnot) #[0] pair [0]).run 0).1.isOk = false := by cbv
example : ((Qirf.ControlAccess.check (original pair cnot) #[] pair [0]).run 2000000).1.isOk = false := by decide +kernel

-- Matrix cardinality and coordinate checks precede the sector traversal.
example : ((Qirf.ControlAccess.checkMatrix 1 ⟨2,2,[]⟩ [0]).run 2000000).1.isOk = false := by cbv
example : ((Qirf.ControlAccess.checkMatrix 0 ⟨1,1,[Scalar.one]⟩ [0]).run 2000000).1.isOk = false := by cbv

-- Multi-owner checks retain original ports; no packing wrapper is constructed.
private def separateCnot : Qirf.Artifact :=
  ⟨#[⟨[⟨0,[7],1⟩,⟨1,[19],1⟩],[],[.pure (.cnot 0 1 2 3)],
    [2,3],[],.unitary⟩],#[],#[],0,none⟩
private def acceptsOwners (artifact : Qirf.Artifact) (signatures : List Basis)
    (axes : List Nat) : Bool :=
  ((Qirf.ControlAccess.checkOwners artifact #[0] signatures axes).run 2000000).1.isOk
example : acceptsOwners separateCnot [[.bit],[.bit]] [0] = true := by decide +kernel
example : acceptsOwners separateCnot [[.bit],[.bit]] [1] = false := by decide +kernel
example : acceptsOwners separateCnot [[.bit],[.bit]] [0,0] = false := by decide +kernel
example : acceptsOwners separateCnot [[.bit],[.bit]] [2] = false := by decide +kernel
example : acceptsOwners separateCnot [[.pair,.bit,.bit]] [0] = false := by decide +kernel
example : acceptsOwners separateCnot [[.unit],[.bits 2]] [0] = false := by decide +kernel
example : acceptsOwners separateCnot [] [0] = false := by decide +kernel
example : acceptsOwners {separateCnot with programs :=
    #[⟨[⟨0,[7],1⟩,⟨1,[19],1⟩],[],[.pure (.cnot 0 1 2 3)],
      [3,2],[],.unitary⟩]} [[.bit],[.bit]] [0] = false := by decide +kernel
example : acceptsOwners {separateCnot with rootInterface := some (pair,pair)}
    [[.bit],[.bit]] [0] = false := by decide +kernel
example : acceptsOwners {separateCnot with programs :=
    #[⟨[⟨0,[7],1⟩,⟨1,[19],1⟩],[],[.pure (.gate .h 0 2)],
      [2,1],[],.unitary⟩]} [[.bit],[.bit]] [0] = false := by decide +kernel
-- Logical zero-width owners and their ordered partition are retained.
private def unitControl : Qirf.Artifact :=
  ⟨#[⟨[⟨0,[],0⟩,⟨1,[19],1⟩],[],
    [.pure (.applyUnitary 0 2 [⟨[],.monomial [] [0] [4]⟩])],
    [2,1],[],.unitary⟩],#[],#[],0,none⟩
example : acceptsOwners unitControl [[.unit],[.bit]] [] = true := by decide +kernel
example : acceptsOwners unitControl [[.bit],[.unit]] [] = false := by decide +kernel
example : acceptsOwners {unitControl with programs :=
    #[⟨[⟨0,[],0⟩,⟨1,[19],1⟩],[],
      [.pure (.applyUnitary 0 2 [⟨[],.monomial [] [0] [4]⟩])],
      [1,2],[],.unitary⟩]} [[.unit],[.bit]] [] = false := by decide +kernel
example : ((Qirf.ControlAccess.checkOwners separateCnot #[0] [[.bit],[.bit]] [0]).run 0).1.isOk = false := by cbv

end ControlAccessTests

namespace InterferenceTests
open QleisliKernel.Interference

example : Interference.normalize [.hadamard 0, .hadamard 0] = [] := by decide
example : Interference.normalize [.hadamard 0, .hadamard 1] =
    [.hadamard 0, .hadamard 1] := by decide
example : Interference.normalize [.hadamard 0, .hadamard 1, .hadamard 1, .hadamard 0] =
    [] := by decide
example : Interference.normalize [.diagonal [⟨[0], 16⟩, ⟨[0], 16⟩]] =
    [.diagonal [⟨[0], 32⟩]] := by decide +kernel
-- An unconditional half-turn must not disappear, even though probabilities agree.
example : Interference.normalize [.diagonal [⟨[], 128⟩]] =
    [.diagonal [⟨[], 128⟩]] := by decide +kernel
-- Invalid axes belong to the original IR validation, not this internal equality rule.
#guard Interference.normalize [.hadamard 1000000, .hadamard 1000000] == []
#guard Interference.normalize (List.replicate 4096 (.hadamard 15)) == []

end InterferenceTests

namespace QftTests

example : Qft.matchCircuit 1 [.hadamard 0] [0] = true := by decide
example : Qft.matchCircuit 0 [] [] = false := by decide
example : Qft.matchCircuit 9 [] [] = false := by decide
example : Qft.matchCompiledCircuit 2
    [.hadamard 1, .diagonal [⟨[0, 1], 32⟩, ⟨[0, 1], 32⟩], .hadamard 0]
    [1, 0] = true := by cbv
example : Qft.matchCompiledCircuit 2
    [.hadamard 1, .diagonal [⟨[0, 1], 192⟩], .hadamard 0]
    [1, 0] = false := by cbv
example : Qft.matchCompiledCircuit 2 (Qft.template 2) [0, 1] = false := by cbv
#guard Qft.matchCircuit 8 (Qft.template 8) (Qft.finalAxes 8)
#guard !(Qft.matchCircuit 3 (Qft.template 3) [0, 1, 2])
#guard !(Qft.matchCircuit 1 [.hadamard 1] [0])
#guard !(Qft.matchCircuit 2 [.hadamard 1, .diagonal [⟨[0, 1], 192⟩], .hadamard 0] [1, 0])
#guard (PathSum.compile 1 [.hadamard 0, .hadamard 0]).isSome
#guard (PathSum.compile 0 []).isSome
#guard (PathSum.compile 1 [.hadamard 1]).isNone
#guard (PathSum.compile 1 [.diagonal [⟨[0], 256⟩]]).isNone
#guard (PathSum.compile 1 [.diagonal [⟨[1], 16⟩]]).isNone

end QftTests

example : verify [] identitySummary identitySummary = true := by decide
example : verify [.x, .x] identitySummary identitySummary = true := by decide
example : verify [.phase 16, .phase 16] ⟨false, 0, 32⟩ ⟨false, 0, 32⟩ = true := by decide
example : verify [.phase 16, .phase 240] identitySummary identitySummary = true := by decide
example : verify [.phase 255, .phase 2] ⟨false, 0, 1⟩ ⟨false, 0, 1⟩ = true := by decide
example : verify [.x, .phase 16, .x, .phase 16] ⟨false, 16, 16⟩
    ⟨false, 16, 16⟩ = true := by decide
-- The same basis permutation and measurement probabilities are insufficient.
example : verify [.x, .phase 16, .x, .phase 16] ⟨false, 16, 16⟩
    identitySummary = false := by decide
-- Changing both circuit and provider claim cannot change the independent requirement.
example : verify [.x] ⟨true, 0, 0⟩ ⟨false, 0, 128⟩ = false := by decide
example : verify [.phase 16] ⟨false, 0, 32⟩ ⟨false, 0, 32⟩ = false := by decide
example : verify [.phase 32] ⟨false, 0, 32⟩ ⟨false, 0, 16⟩ = false := by decide
example : verify [.phase 256] identitySummary identitySummary = false := by decide
example : verify [] ⟨false, 0, 256⟩ ⟨false, 0, 256⟩ = false := by decide
example : verify [] identitySummary ⟨false, 256, 0⟩ = false := by decide
example : run [.x, .phase 16, .x, .phase 16] false 511 = ⟨false, 15⟩ := by decide
example : run [.x, .phase 16, .x, .phase 16] true 511 = ⟨true, 15⟩ := by decide

-- Exercise the native evaluator at the public word boundary; these are tests,
-- while verify_sound covers every accepted word independently of these cases.
#guard verify (List.replicate 4096 .x) identitySummary identitySummary
#guard !(verify (List.replicate 4097 .x) ⟨true, 0, 0⟩ ⟨true, 0, 0⟩)

open QleisliKernel.Dag QleisliKernel.Hierarchy

private def phaseLeaf (ticks : Nat) : Definition :=
  ⟨.bit, .leaf [.phase ticks], ⟨false, 0, ticks⟩⟩
private def identityRequest : Request := ⟨.bit, identitySummary⟩

#guard match check [phaseLeaf 16, ⟨.bit, .repeatOp 2 0, ⟨false, 0, 32⟩⟩]
    1 ⟨.bit, ⟨false, 0, 32⟩⟩ with
  | .ok stats => stats == ⟨2, 1, 26, 2, 2⟩
  | .error _ => false

#guard (check [phaseLeaf 16, ⟨.bit, .repeatOp 0 0, identitySummary⟩] 1 identityRequest).isOk
#guard !(check [phaseLeaf 256, ⟨.bit, .repeatOp 0 0, identitySummary⟩] 1 identityRequest).isOk
#guard !(check [⟨.bit, .repeatOp 0 0, identitySummary⟩] 0 identityRequest).isOk
#guard !(check [⟨.bit, .call 1 [0] [0], identitySummary⟩,
  ⟨.bit, .call 0 [0] [0], identitySummary⟩] 1 identityRequest).isOk
#guard !(check [phaseLeaf 32, ⟨.bit, .leaf [], identitySummary⟩] 1 identityRequest).isOk
#guard !(check [⟨.unit, .leaf [], identitySummary⟩,
  ⟨.bits0, .call 0 [0] [0], identitySummary⟩] 1 ⟨.bits0, identitySummary⟩).isOk
#guard (check [⟨.unit, .leaf [], identitySummary⟩,
  ⟨.unit, .call 0 [0] [0], identitySummary⟩] 1 ⟨.unit, identitySummary⟩).isOk
#guard !(check [⟨.unit, .leaf [], identitySummary⟩,
  ⟨.unit, .call 0 [] [], identitySummary⟩] 1 ⟨.unit, identitySummary⟩).isOk
-- The public pure API enforces aggregate work even without the byte-bounded decoder.
#guard match preflight (List.replicate 164
    ⟨.bit, .leaf (List.replicate 4096 .x), identitySummary⟩) 163 identityRequest with
  | .error failure => failure.kind == .limit
  | .ok _ => false

namespace LayoutTests
open QleisliKernel.Layout

private def ports : Interface := [⟨[.unit], []⟩, ⟨[.bit], [0]⟩,
  ⟨[.tuple 3, .bit, .unit, .bit], [1, 2]⟩]
private def moved : Rewire := ⟨ports,
  [⟨[.tuple 3, .bit, .unit, .bit], [0, 1]⟩, ⟨[.unit], []⟩, ⟨[.bit], [2]⟩],
  [2, 0, 1], [1, 2, 0]⟩
private def witness : Witness := ⟨[1, 2, 0], [2, 0, 1]⟩

example : basisWidth [.tuple 3, .bit, .unit, .bit] = some 2 := by decide
example : basisWidth [.tuple 2, .tuple 2, .bit, .unit, .bit] = some 2 := by decide
example : basisWidth [.tuple 1, .unit] = none := by decide
example : basisWidth [.unit, .unit] = none := by decide
example : basisWidth [.bits 13] = some 13 := by decide
example : basisWidth [.tuple 2, .bits 13, .bits 3] = some 16 := by decide
example : basisWidth [.bits 17] = none := by decide
example : basisWidth [.bits 0] = some 0 := by decide
example : Layout.check moved witness moved = .ok ⟨3, 3, 12, 2888⟩ := by rfl
example : Layout.check moved ⟨[0, 1, 2], [2, 0, 1]⟩ moved = .error .invalidIr := by rfl
example : Layout.check {moved with owners := [2, 1]} witness moved = .error .invalidIr := by rfl
example : Layout.check moved witness {moved with axes := [0, 1, 2]} = .error .contract := by rfl

-- Width-zero is not an empty owner list; the pure API independently checks limits.
#guard (Layout.check ⟨[⟨[.unit], []⟩], [⟨[.unit], []⟩], [0], []⟩ ⟨[0], []⟩
  ⟨[⟨[.unit], []⟩], [⟨[.unit], []⟩], [0], []⟩).isOk
#guard !(Layout.check ⟨[⟨[.unit], []⟩], [], [], []⟩ ⟨[], []⟩
  ⟨[⟨[.unit], []⟩], [], [], []⟩).isOk
#guard match Layout.check {moved with inputs := List.replicate 65 ⟨[.unit], []⟩}
    witness moved with
  | .error .limit => true
  | _ => false
#guard match Layout.check moved {witness with inverseOwners := List.replicate 65 0} moved with
  | .error .limit => true
  | _ => false

end LayoutTests

namespace LayoutDagTests
open QleisliKernel.Layout QleisliKernel.LayoutDag

private def ports : Interface := [⟨[.bit], [0]⟩, ⟨[.bit], [1]⟩, ⟨[.unit], []⟩]
private def identity : Certified := ⟨⟨ports, ports, [0, 1, 2], [0, 1]⟩, ⟨[0, 1, 2], [0, 1]⟩⟩
private def swapped : Certified := ⟨⟨ports, ports, [1, 0, 2], [1, 0]⟩, ⟨[1, 0, 2], [1, 0]⟩⟩
private def shared : List LayoutDag.Definition := [⟨.leaf swapped.layout, swapped⟩,
  ⟨.call 0 identity identity, swapped⟩, ⟨.then 1 1, identity⟩]

#guard (LayoutDag.check shared 2 identity.layout).isOk
#guard !(LayoutDag.check shared 2 swapped.layout).isOk
#guard !(LayoutDag.check shared 1 swapped.layout).isOk -- No unreachable declarations.
#guard !(LayoutDag.check [⟨.leaf swapped.layout, swapped⟩,
  ⟨.call 1 identity identity, swapped⟩] 1 swapped.layout).isOk
#guard !(LayoutDag.check [⟨.leaf swapped.layout, identity⟩] 0 identity.layout).isOk
#guard !(LayoutDag.check [⟨.leaf swapped.layout, swapped⟩,
  ⟨.call 0 {identity with witness := ⟨[0, 0, 2], [0, 1]⟩} identity, swapped⟩]
  1 swapped.layout).isOk
-- Public API leaves cannot bypass the byte decoder's capacity checks or hide in claims.
#guard match LayoutDag.preflight [⟨.leaf {identity.layout with axes := List.replicate 17 0},
    identity⟩] 0 identity.layout with
  | .error failure => failure.kind == .limit
  | .ok _ => false
#guard match LayoutDag.preflight (List.replicate 257 ⟨.leaf identity.layout, identity⟩)
    0 identity.layout with
  | .error failure => failure.kind == .limit
  | .ok _ => false

end LayoutDagTests

namespace PhaseLayoutTests
open QleisliKernel.PhasePolynomial QleisliKernel.PhaseLayout

private def ports : Layout.Interface := [⟨[.bit], [0]⟩, ⟨[.bit], [1]⟩, ⟨[.unit], []⟩]
private def identity : LayoutDag.Certified :=
  ⟨⟨ports, ports, [0, 1, 2], [0, 1]⟩, ⟨[0, 1, 2], [0, 1]⟩⟩
private def swapped : LayoutDag.Certified :=
  ⟨⟨ports, ports, [1, 0, 2], [1, 0]⟩, ⟨[1, 0, 2], [1, 0]⟩⟩
private def first : PhaseLayout.Definition :=
  ⟨⟨.leaf swapped.layout, swapped⟩, [⟨[0], 16⟩, ⟨[], 7⟩], [⟨[], 7⟩, ⟨[0], 16⟩]⟩
private def expected : PhaseLayout.Summary :=
  ⟨identity.layout, [⟨[], 14⟩, ⟨[0], 16⟩, ⟨[1], 16⟩]⟩
private def second : PhaseLayout.Definition :=
  ⟨⟨.then 0 0, identity⟩, [], expected.phases⟩

example : PhasePolynomial.normalize [⟨[0], 16⟩, ⟨[], 7⟩, ⟨[0], 240⟩] = [⟨[], 7⟩] := by decide +kernel
example : PhasePolynomial.normalize [⟨[], 255⟩, ⟨[], 2⟩] = [⟨[], 1⟩] := by decide +kernel
example : remap (fun i => 1 - i) [⟨[0, 1], 16⟩] = [⟨[0, 1], 16⟩] := by
  simp [remap]
#guard (PhaseLayout.check [first, second] 1 expected).isOk
#guard !(PhaseLayout.check [first, second] 1 {expected with phases := [⟨[0], 16⟩, ⟨[1], 16⟩]}).isOk
#guard !(PhaseLayout.check [{first with claimedPhases := []}, second] 1 expected).isOk
#guard !(PhaseLayout.check [first, {second with sourcePhases := [⟨[], 0⟩]}] 1 expected).isOk
#guard !(PhaseLayout.check [{first with sourcePhases := [⟨[0, 0], 16⟩]}] 0 first.claim).isOk
#guard !(PhaseLayout.check [{first with sourcePhases := [⟨[0], 256⟩]}] 0 first.claim).isOk
-- Invalid axes are rejected before computing binary condition keys, even through the pure API.
#guard !(PhaseLayout.check [{first with claimedPhases := [⟨[1000000], 1⟩]}] 0 first.claim).isOk
#guard match PhaseLayout.preflight
    [{first with sourcePhases := List.replicate 129 ⟨[0], 1⟩}] 0 first.claim with
  | .error failure => failure.kind == .limit
  | .ok _ => false
#guard match PhaseLayout.preflight [first] 0
    {first.claim with phases := List.replicate 129 ⟨[0], 1⟩} with
  | .error failure => failure.kind == .limit
  | .ok _ => false

end PhaseLayoutTests

namespace QftGraphTests
open QleisliKernel.QftGraph

private def single : List QftGraph.Definition :=
  [⟨boundary 1, .gate (.hadamard 0)⟩, ⟨boundary 1, .permute [0]⟩,
   ⟨boundary 1, .sequence 0 1⟩]
example : (QftGraph.check single 2 1).isSome = true := by cbv
example : (QftGraph.check single 2 0).isSome = false := by cbv
example : (QftGraph.check single 2 9).isSome = false := by cbv
example : (QftGraph.check single 3 1).isSome = false := by cbv
example : (QftGraph.check (single ++ [⟨boundary 1, .identity⟩]) 2 1).isSome = false := by cbv
example : (QftGraph.check (single.set 2 ⟨boundary 1, .sequence 1 0⟩) 2 1).isSome = false := by cbv
example : (QftGraph.check (single.set 0 ⟨{boundary 1 with effect := .observe},
    .gate (.hadamard 0)⟩) 2 1).isSome = false := by cbv
example : (QftGraph.check (single.set 0 ⟨{boundary 1 with inputs := [⟨[.bit], [0]⟩]},
    .gate (.hadamard 0)⟩) 2 1).isSome = false := by cbv
example : (QftGraph.check (single.set 0 ⟨boundary 1, .call 2 (interface 1) (interface 1)⟩)
    2 1).isSome = false := by cbv
#guard !(QftGraph.preflight (List.replicate 257 ⟨boundary 1, .identity⟩) 0).isSome

end QftGraphTests

namespace QpeTests
open QleisliKernel

example : ControlledPowers.check 8 7 (ControlledPowers.template 8 7) = true := by cbv
example : ControlledPowers.check 0 7 [] = false := by cbv
example : ControlledPowers.check 9 7 [] = false := by cbv
example : ControlledPowers.check 1 7 [⟨0,7,0,true⟩] = false := by cbv
example : ControlledPowers.check 1 7 [⟨0,8,1,true⟩] = false := by cbv
example : ControlledPowers.check 1 7 [⟨0,7,1,false⟩] = false := by cbv
example : ControlledPowers.check 1 7 [⟨1,7,1,true⟩] = false := by cbv
example : ControlledPowers.maximumUses (ControlledPowers.template 8 7) = 255 := by
  have bound := ControlledPowers.maximumUses_template 8 7
  change ControlledPowers.maximumUses (ControlledPowers.template 8 7) + 1 = 256 at bound
  omega
example (choices : Interference.Bits) :
    (PathSum.runFrom (Uniform.word 8) choices Uniform.zero).phase = 0 := by
  rw [Uniform.run_word]; rfl

private def single : List QftGraph.Definition :=
  [⟨QftGraph.boundary 1, .gate (.hadamard 0)⟩, ⟨QftGraph.boundary 1, .permute [0]⟩,
   ⟨QftGraph.boundary 1, .sequence 0 1⟩]
private def plan : Qpe.Plan := ⟨Qpe.header 1 1, [false], [.hadamard 0], [⟨0,7,1,true⟩], single, 2⟩
example : (Qpe.check 1 1 7 plan).isSome = true := by cbv
example : (Qpe.check 1 1 8 plan).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with precisionInitial := [true]}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with preparation := []}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with boundary := {plan.boundary with targetExit := .discard}}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with boundary := {plan.boundary with orientation := .forward}}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with boundary := {plan.boundary with classicalOutputs := [.bit]}}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with boundary := {plan.boundary with precisionOwner := 0}}).isSome = false := by cbv
example : (Qpe.check 1 1 7 {plan with boundary := {plan.boundary with precisionAxes := [0]}}).isSome = false := by cbv

end QpeTests

namespace SchemaTests
open QleisliKernel
private def proposal : Schema.Proposal :=
  ⟨"controlled-power/1", 1, [1,7], .power ⟨0,7,2,true⟩⟩
example : (Schema.check (.power 1 7) proposal).isSome = true := by decide
example : (Schema.check (.power 1 8) proposal).isSome = false := by cbv
example : (Schema.check (.power 1 7) {proposal with rule := "controlled-power/2"}).isSome = false := by cbv
example : (Schema.check (.power 1 7) {proposal with templateVersion := 2}).isSome = false := by cbv
example : (Schema.check (.power 1 7) {proposal with parameters := [1,7,0]}).isSome = false := by cbv
example : (Schema.check (.power 1 7) {proposal with witness := .power ⟨0,7,0,true⟩}).isSome = false := by decide
example : (Schema.check (.power 1 4294967296)
    ⟨"controlled-power/1",1,[1,4294967296],.power ⟨0,4294967296,2,true⟩⟩).isSome = false := by cbv
end SchemaTests

namespace HierarchicalGraphTests
open QleisliKernel.Hierarchical.Graph
example : (check #[[1], []] [0] #[1,0]).isOk = true := by cbv
example : (check #[[1], []] [0] #[0,1]).isOk = false := by cbv
example : (check #[[1], [0]] [0] #[1,0]).isOk = false := by cbv
example : (check #[[], []] [0] #[0,1]).isOk = false := by cbv
example : (check #[[], [0]] [1] #[0,0]).isOk = false := by cbv
end HierarchicalGraphTests

namespace HierarchicalArtifactTests
open QleisliKernel.Hierarchical
open Artifact

private def side : Side := ⟨#[⟨7,#[.bits 0],#[]⟩],#[]⟩
private def artifact : Artifact :=
  ⟨#[⟨⟨side,side⟩,.unitary,.rewire ⟨#[0],#[],#[]⟩⟩],
   #[⟨⟨side,side⟩,.identity⟩],#[⟨side,side,.identity⟩],
   #[⟨.equation,.rewire,#[],0,0,0,0,⟨1,#[],#[]⟩⟩],⟨0,0⟩⟩

example : index artifact ⟨.definition,1⟩ = none := by cbv
example : index artifact ⟨.meaning,0⟩ = some 1 := by cbv
example : (Body.repeatOp 0 9).references = #[⟨.definition,9⟩] := rfl
example : (prepare artifact #[0,1,2,3]).isOk = true := by decide +kernel
example : (prepare artifact #[3,0,1,2]).isOk = false := by cbv
example : (Graph.checkWithBudget #[[]] [0] #[0] 13).isOk = true := by cbv
example : (Graph.checkWithBudget #[[]] [0] #[0] 12).isOk = false := by cbv
example : (Ports.check side side ⟨#[0],#[],#[]⟩ 592).isOk = true := by decide +kernel
example : (Ports.check side side ⟨#[0],#[],#[]⟩ 591).isOk = false := by cbv
example : (Ports.check side side ⟨#[],#[],#[]⟩ 2000000).isOk = false := by cbv

end HierarchicalArtifactTests

namespace HierarchicalNodeTypingTests
open QleisliKernel.Hierarchical
open Artifact

private def side : Side := ⟨#[⟨0,#[.bit],#[0]⟩],#[]⟩
private def definition : Artifact.Definition := ⟨⟨side,side⟩,.unitary,.dyadicPhase 0 1 3⟩
private def data : Artifact := ⟨#[definition],#[],#[],#[],⟨0,0⟩⟩

example : NodeTyping.conditions data definition = true := by decide +kernel
example : NodeTyping.conditions data {definition with body := .dyadicPhase 1 1 3} = false := by cbv
example : (NodeTyping.check data 0 0).isOk = false := by cbv
example : NodeTyping.join .iso .observe = .observe := rfl

end HierarchicalNodeTypingTests

namespace HierarchicalContractTypingTests
open QleisliKernel.Hierarchical
open Artifact

private def side : Side := ⟨#[⟨0,#[.bits 1],#[0]⟩],#[]⟩
private def data : Artifact :=
  ⟨#[],#[⟨⟨side,side⟩,.qft 1⟩],#[⟨side,side,.identity⟩],#[],⟨0,0⟩⟩
example : (ContractTyping.check data ⟨.meaning,0⟩ 2000000).isOk = true := by decide +kernel
example : (ContractTyping.check data ⟨.encoding,0⟩ 2000000).isOk = true := by decide +kernel
example : (ContractTyping.check data ⟨.definition,0⟩ 2000000).isOk = false := by cbv
example : ContractTyping.meaningConditions data ⟨⟨side,side⟩,.phase 1 3⟩ = false := by cbv

end HierarchicalContractTypingTests

namespace HierarchicalStructuralTests
open QleisliKernel.Hierarchical
open Artifact
private def split : Interface :=
  ⟨⟨#[⟨0,#[.bits 1],#[7]⟩],#[]⟩,
    ⟨#[⟨1,#[.bit],#[7]⟩,⟨2,#[.bits 0],#[]⟩],#[]⟩⟩
example : (Structural.check (.takeBit 1 0) split 888).isOk = true := by decide +kernel
example : (Structural.check (.takeBit 1 0) split 887).isOk = false := by cbv
example : (Structural.check (.putBit 1 0) (Structural.swapped split) 888).isOk = true := by decide +kernel
example : (Structural.check (.takeBit 1 1) split 2000000).isOk = false := by cbv
example : (Structural.check .packEmptyBits ⟨⟨#[],#[]⟩,⟨#[⟨0,#[.bits 0],#[]⟩],#[]⟩⟩ 2000000).isOk = true := by decide +kernel
end HierarchicalStructuralTests

namespace CoherentPowerTests
open QleisliKernel
private def rotate (_ : Nat) (z : Int × Int) : Int × Int := (-z.2,z.1)
private def controls (bit : Bool) (axis : Nat) : Bool := axis == 0 && bit
private def state (_ : Bool) : Int × Int := (1,0)
example : ControlledPowers.coherentStage rotate controls state ⟨0,7,2,true⟩ false = (1,0) := by cbv
example : ControlledPowers.coherentStage rotate controls state ⟨0,7,2,true⟩ true = (-1,0) := by cbv
example : ControlledPowers.coherentRun rotate controls (ControlledPowers.template 1 7) state true = (0,1) := by cbv
end CoherentPowerTests

namespace HierarchicalPowerTests
open QleisliKernel.Hierarchical
open Artifact
private def target : Side := ⟨#[⟨0,#[.bits 1],#[7]⟩],#[]⟩
private def full : Side := ⟨#[⟨1,#[.bit],#[8]⟩,⟨0,#[.bits 1],#[7]⟩],#[]⟩
private def data : Artifact :=
  {definitions := #[⟨⟨target,target⟩,.unitary,.rewire ⟨#[0],#[0],#[]⟩⟩,
                    ⟨⟨target,target⟩,.unitary,.repeatOp 2 0⟩,
                    ⟨⟨full,full⟩,.unitary,.control 1 true⟩]
   meanings := #[⟨⟨target,target⟩,.identity⟩,⟨⟨target,target⟩,.power 0 2⟩,⟨⟨full,full⟩,.control 1 true⟩]
   encodings := #[⟨target,target,.identity⟩,⟨full,full,.identity⟩]
   proofs := #[⟨.equation,.rewire,#[],0,0,0,0,⟨1,#[],#[]⟩⟩,
               ⟨.equation,.schema "controlled-power/1",#[0],2,2,1,1,⟨1,#[1,0],#[]⟩⟩]
   entry := ⟨2,1⟩}
example : Power.implementationStage data 2 = some ⟨0,0,2,true⟩ := by cbv
example : (Power.inspect data 1 1 0 15633).isOk = true := by decide +kernel
example : (Power.inspect data 1 1 0 15632).isOk = false := by cbv
example : (Power.inspect data 1 0 0 2000000).isOk = false := by decide +kernel
example : (Power.inspect data 1 1 1 2000000).isOk = false := by decide +kernel
example : (Derivation.checkAll data (Array.range 10)).isOk = true := by decide +kernel
example : (Derivation.powerEntry data (Array.range 10) 1 0).isOk = true := by decide +kernel
example : (Derivation.powerEntry data (Array.range 10) 0 0).isOk = false := by decide +kernel
private def falseProvider : Artifact :=
  {data with proofs := data.proofs.mapIdx (fun i p => if i==0 then {p with rule := .finite} else p)}
example : (Power.inspect falseProvider 1 1 0 2000000).isOk = true := by decide +kernel
example : (Derivation.checkAll falseProvider (Array.range 10)).isOk = false := by decide +kernel
end HierarchicalPowerTests

-- Focused reshape sentinels complement the audit of every compiled declaration.
-- Future size-normalization/bit-segment theorems need their own sentinels when implemented.
/-- info: 'QleisliKernel.Reshape.check_encoding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms QleisliKernel.Reshape.check_encoding

/-- info: 'QleisliKernel.Reshape.check_reference_coefficients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms QleisliKernel.Reshape.check_reference_coefficients

namespace RawPureTests
open QleisliKernel.Semantics.Raw
private def identity (bits : Nat) : Program :=
  ⟨[⟨0,List.range bits,bits⟩],[],[0],.unitary⟩
-- These inspect metadata only: no maximum-size quantum matrix is generated.
example : (QleisliKernel.Raw.prepare [] (identity 12)).isOk = true := by decide +kernel
example : (QleisliKernel.Raw.prepare [] (identity 13)).isOk = true := by decide +kernel
example : (QleisliKernel.Raw.prepare [] (identity 256)).isOk = false := by decide +kernel
example : (QleisliKernel.Raw.prepare []
  ⟨[⟨0,List.range 12,12⟩,⟨1,(List.range 12).map (·+12),12⟩],[],[1,0],.unitary⟩).isOk = true := by decide +kernel
example : (QleisliKernel.Raw.prepare [] ⟨[⟨0,[],0⟩,⟨1,[],0⟩],[],[0],.unitary⟩).isOk = false := by decide +kernel
example : (QleisliKernel.Raw.prepare [] ⟨[⟨0,[],0⟩,⟨1,[],0⟩],[],[1,0],.unitary⟩).isOk = true := by decide +kernel
example : (QleisliKernel.Raw.prepare [] ⟨[],[.init0 0 1],[0],.unitary⟩).isOk = false := by decide +kernel
example : (QleisliKernel.Raw.prepare [] ⟨[⟨0,[0],1⟩],[.gate .h 0 0],[0],.unitary⟩).isOk = false := by decide +kernel
example : (QleisliKernel.Raw.eventMatrix [] (.init0 4294967295)).run 0 = (.error .limit,0) := by rfl
example : (QleisliKernel.Raw.eventMatrix [] (.circuit 4294967295 [])).run 0 = (.error .limit,0) := by rfl
example : (QleisliKernel.Raw.eventMatrix [] (.protectedComputed 12 (List.range 12) 12 1 [] [])).run 0 = (.error .limit,0) := by rfl

-- A controlled scalar on Unit must remain visible on the control qubit.
private def controlledUnitPhase : Program :=
  ⟨[⟨0,[17],1⟩,⟨1,[],0⟩],[.quantumIf 0 1 2 3 [] [.phase .minusOne]],[3,2],.unitary⟩
example : QleisliKernel.Semantics.RawTrace.run controlledUnitPhase =
    some ⟨⟨[⟨2,[17],1⟩,⟨3,[],0⟩],[17]⟩,
      [.circuit 1 [⟨[⟨0,true⟩],.monomial [] [0] [4]⟩],.reorder 1 [0]],1⟩ := by decide +kernel
example : (match (QleisliKernel.Raw.reconstruct [] controlledUnitPhase).run 100000 with
    | (.error _,_) => false
    | (.ok matrix,_) => (matrix.rows,matrix.cols,matrix.entries) ==
      (2,2,[QleisliKernel.Semantics.Exact.Scalar.one,.zero,.zero,
        ⟨.integer (-1),.integer 0,.integer 0,.integer 0⟩])) = true := by decide +kernel

-- Splitting and an empty owner do not erase final output-coordinate order.
private def reorderedSplit : Program :=
  ⟨[⟨5,[9,4],2⟩,⟨0,[],0⟩],[.split 5 1 2 1],[2,0,1],.unitary⟩
example : (QleisliKernel.Semantics.RawTrace.run reorderedSplit).map (·.events) =
    some [.reorder 2 [1,0]] := by decide +kernel
example : (match (QleisliKernel.Raw.reconstruct [] reorderedSplit).run 100000 with
    | (.error _,_) => false
    | (.ok matrix,_) => ((List.range 4).map fun column =>
        (List.range 4).filter fun row => matrix.entry row column == QleisliKernel.Semantics.Exact.Scalar.one) ==
      [[0],[2],[1],[3]]) = true := by decide +kernel

-- Original-trace refinement is independent of the six-bit dense profile.
example : (match QleisliKernel.Raw.prepare [] (identity 12) with
    | .error _ => false
    | .ok prepared => QleisliKernel.Semantics.RawTrace.run (identity 12) == some prepared.reference) = true := by decide +kernel
end RawPureTests

namespace RawObservationTests
open QleisliKernel.Semantics.Observation
-- Fast append-only histories and the old membership fallback agree even on
-- reordered/duplicate identities; scope pairs must remain exactly equal.
example : Raw.Observation.historySubset ([] : List Nat) [1] = true := by decide
example : Raw.Observation.historySubset [1,2] [1,2,3] = true := by decide
example : Raw.Observation.historySubset [1,2] [2,1,3] = true := by decide
example : Raw.Observation.historySubset [1,1] [1] = true := by decide
example : Raw.Observation.historySubset [1,2] [1,3] = false := by decide
example : Raw.Observation.historySubset [(1,0),(2,1)] [(2,1),(1,0)] = true := by decide
example : Raw.Observation.historySubset [(1,0)] [(1,1)] = false := by decide
private def nested : Nat → List Op
  | 0 => []
  | n+1 => [.branch 0 (nested n) [] [] []]
private def program (depth : Nat) : Program :=
  ⟨[],[0],nested depth,[],[0],.unitary⟩
private def accepts (value : Program) : Bool :=
  match (QleisliKernel.Raw.Observation.verify [] value).run 1000000 with
  | (.ok _,_) => true
  | _ => false
-- Depth and owner sentinels inspect structure only; no quantum matrices.
example : accepts (program 64) = true := by decide +kernel
example : accepts (program 65) = false := by decide +kernel
example : accepts ⟨[⟨0,[],0⟩],[0],[.branch 0 [] [] [] []],[],[],.unitary⟩ = false := by decide +kernel
example : accepts ⟨[⟨0,[],0⟩],[0],
    [.branch 0 [] [] [⟨0,0,1,[]⟩] []],[1],[],.unitary⟩ = true := by decide +kernel
end RawObservationTests


/- Bounded engineering arithmetic regressions only; these issue no program,
Meaning, capability, cleanup, resource or constitutional acceptance. -/
namespace EngineeringArithmeticTests
open QleisliKernel.Semantics.Exact QleisliKernel.Engineering.Pure

private def id2 : Matrix := ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,Scalar.one]⟩
private def diagonal (phase : Int) : Matrix :=
  ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,QleisliKernel.Exact.Scalar.phase phase]⟩
private def scalarMatrix (phase : Int) : Matrix := ⟨1,1,[QleisliKernel.Exact.Scalar.phase phase]⟩
private def budget : Coefficient := ⟨7,3⟩
private def succeeds (a u : Matrix) (e : Coefficient) (work : Nat := 200000) : Bool :=
  ((checkMatrices a u e).run work).1.isOk

-- The seven independently recorded exact host cases.
example : succeeds (diagonal 1) id2 budget = true := by decide +kernel
example : succeeds (diagonal 1) id2 ⟨1,1⟩ = false := by decide +kernel
example : succeeds (diagonal 7) (diagonal 1) budget = false := by decide +kernel
example : succeeds (scalarMatrix 4) (scalarMatrix 0) (.integer 1) = false := by decide +kernel
example : succeeds (diagonal 1) (diagonal 1) (.integer 0) = true := by decide +kernel
private def tensorT : Matrix := ⟨4,4,[
  Scalar.one,Scalar.zero,Scalar.zero,Scalar.zero,
  Scalar.zero,QleisliKernel.Exact.Scalar.phase 1,Scalar.zero,Scalar.zero,
  Scalar.zero,Scalar.zero,Scalar.one,Scalar.zero,
  Scalar.zero,Scalar.zero,Scalar.zero,QleisliKernel.Exact.Scalar.phase 1]⟩
private def id4 : Matrix := ⟨4,4,[
  Scalar.one,Scalar.zero,Scalar.zero,Scalar.zero,
  Scalar.zero,Scalar.one,Scalar.zero,Scalar.zero,
  Scalar.zero,Scalar.zero,Scalar.one,Scalar.zero,
  Scalar.zero,Scalar.zero,Scalar.zero,Scalar.one]⟩
example : succeeds tensorT id4 budget = false := by decide +kernel
example : succeeds (diagonal 2) id2 ⟨7,2⟩ = true := by decide +kernel

-- Rectangular acceptance and shape rejection, without maximum-size cases.
private def prepare0 : Matrix := ⟨2,1,[Scalar.one,Scalar.zero]⟩
private def phasedPrepare : Matrix := ⟨2,1,[QleisliKernel.Exact.Scalar.phase 1,Scalar.zero]⟩
example : succeeds prepare0 prepare0 (.integer 0) = true := by decide +kernel
example : succeeds phasedPrepare prepare0 budget = true := by decide +kernel
example : succeeds prepare0 ⟨1,2,[Scalar.one,Scalar.zero]⟩ budget = false := by decide +kernel

-- Malformed inputs, too-small complex-phase bounds, invalid precision and work fail closed.
example : succeeds ⟨2,2,[Scalar.one]⟩ id2 budget = false := by decide +kernel
example : succeeds ⟨0,1,[]⟩ (scalarMatrix 0) budget = false := by decide +kernel
example : succeeds ⟨1,1,[⟨⟨2,1⟩,.integer 0,.integer 0,.integer 0⟩]⟩
    (scalarMatrix 0) budget = false := by decide +kernel
example : succeeds (scalarMatrix 2) (scalarMatrix 0) (.integer 1) = false := by decide +kernel
example : succeeds id2 id2 (.integer (-1)) = false := by decide +kernel
example : succeeds id2 id2 ⟨2,1⟩ = false := by decide +kernel
example : succeeds id2 id2 (.integer (2^100)) = false := by decide +kernel
example : succeeds id2 id2 (.integer 0) 0 = false := by decide +kernel
example : succeeds id2 id2 (.integer 0) 10000001 = true := by decide +kernel
private def signResult (a b : Coefficient) : Option Bool :=
  match realNonneg a b with | .ok answer => some answer | .error _ => none
example : signResult (.integer 1) (.integer (-1)) = some false := by decide +kernel
example : signResult (.integer (-1)) (.integer 1) = some true := by decide +kernel
example : (match realNonneg (.integer (2^100)) (.integer (-1)) with
    | .error .arithmeticCapacity => true | _ => false) = true := by decide +kernel


end EngineeringArithmeticTests


namespace EngineeringArtifactTests
open QleisliKernel QleisliKernel.Semantics.Exact QleisliKernel.Semantics.Finite
open QleisliKernel.Semantics.Observation QleisliKernel.Qirf.EngineeringPure

private def identityMatrix : Matrix := ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,Scalar.one]⟩
private def phaseMatrix (exponent : Nat) : Matrix :=
  ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,QleisliKernel.Exact.Scalar.phase exponent]⟩
private def body (steps : List Step) : Program :=
  ⟨[⟨0,[0],1⟩],[],[.pure (.applyUnitary 0 1 steps)],[1],[],.unitary⟩
private def original (basis : Basis) (steps : List Step) : Qirf.Artifact :=
  ⟨#[body steps],#[],#[],0,some (basis,basis)⟩
private def phaseSteps (exponent : Nat) : List Step :=
  [⟨[],.monomial [0] [0,1] [0,exponent]⟩]
private def leaf (basis : Basis) (steps : List Step) (required : Matrix) : LeafRequest :=
  ⟨original basis steps,#[0],⟨0,[0],1⟩,⟨1,[0],1⟩,required⟩
private def compare : QleisliKernel.Qirf.EngineeringPure.Request :=
  ⟨[.bit],[.bit],leaf [.bit] [] identityMatrix,
    leaf [.bit] (phaseSteps 1) (phaseMatrix 1),⟨7,3⟩⟩
private def accepts (request : QleisliKernel.Qirf.EngineeringPure.Request)
    (work : Nat := 2000000) : Bool :=
  ((QleisliKernel.Qirf.EngineeringPure.check request).run work).1.isOk

-- I versus T has squared Frobenius error 2-sqrt(2); 7/8 is sufficient.
example : accepts compare = true := by decide +kernel
-- An exact equality case still returns the engineering-only Checked type.
example : accepts {compare with ideal := compare.actual,epsilon := ⟨0,0⟩} = true := by decide +kernel
example : accepts {compare with epsilon := ⟨1,1⟩} = false := by decide +kernel
-- T-dagger is valid against its own exact request, but differs from T by more
-- than the same 7/8 engineering budget. Standalone validity is insufficient.
example : ((Qirf.PureLeaf.check (original [.bit] (phaseSteps 7)) #[0]
    [.bit] [.bit] ⟨0,[0],1⟩ ⟨1,[0],1⟩ (phaseMatrix 7)).run 2000000).1.isOk = true :=
  by decide +kernel
example : accepts {compare with actual := leaf [.bit] (phaseSteps 7) (phaseMatrix 7)} = false :=
  by decide +kernel
-- The original T body cannot be paired with an identity matrix assertion.
example : accepts {compare with ideal := {compare.ideal with required := identityMatrix}} = false :=
  by decide +kernel
-- Changing a body cannot reuse its old requested matrix even at a loose bound.
example : accepts {compare with ideal :=
    {compare.ideal with artifact := original [.bit] (phaseSteps 7)}} = false := by decide +kernel
example : accepts {compare with actual :=
    {compare.actual with output := ⟨1,[1],1⟩}} = false := by decide +kernel
-- Bits<1> and Bit each have width one and valid separate exact leaves. Their
-- full root interfaces cannot satisfy the same common Basis request.
example : ((Qirf.PureLeaf.check (original [.bits 1] []) #[0]
    [.bits 1] [.bits 1] ⟨0,[0],1⟩ ⟨1,[0],1⟩ identityMatrix).run 2000000).1.isOk = true :=
  by decide +kernel
example : accepts {compare with ideal := leaf [.bits 1] [] identityMatrix} = false := by decide +kernel
private def hiddenBody (effect : QleisliKernel.Semantics.Raw.Effect) : Program :=
  ⟨[⟨0,[0],1⟩],[],[.measure 0 0,.pure (.init0 1 1)],[1],[],effect⟩
private def hiddenObserve : Qirf.Artifact :=
  ⟨#[hiddenBody .unitary],#[],#[],0,none⟩
-- Measurement is internal: no public classical output exposes the false pure
-- label. Correcting only the effect makes ordinary native root validity pass.
private def correctlyObserving : Qirf.Artifact :=
  {hiddenObserve with programs := hiddenObserve.programs.map fun program =>
    {program with effect := .observe}}
-- Effect checking itself detects hidden observation before any port-interface
-- gate or pure matrix reconstruction. All three have the identical body.
example : ((Raw.Observation.verify [] (hiddenBody .observe)).run 2000000).1.isOk = true :=
  by decide +kernel
example : ((Raw.Observation.verify [] (hiddenBody .unitary)).run 2000000).1.isOk = false :=
  by decide +kernel
example : ((Raw.Observation.verify [] (hiddenBody .iso)).run 2000000).1.isOk = false :=
  by decide +kernel
example : ((Qirf.Validity.checkRoot correctlyObserving #[0]).run 2000000).1.isOk = true :=
  by decide +kernel
example : ((Qirf.Validity.checkRoot hiddenObserve #[0]).run 2000000).1.isOk = false :=
  by decide +kernel
-- Pure-leaf candidates additionally assert their full quantum Basis interface;
-- their rejection cannot be supplied merely by a missing pure root interface.
private def pureHiddenObserve : Qirf.Artifact :=
  {hiddenObserve with rootInterface := some ([.bit],[.bit])}
example : accepts {compare with actual :=
    {compare.actual with artifact := pureHiddenObserve,output := ⟨1,[1],1⟩}} = false := by decide +kernel
private def falselyIsometric : Qirf.Artifact :=
  {hiddenObserve with programs := hiddenObserve.programs.map fun program =>
    {program with effect := .iso}}
example : ((Qirf.Validity.checkRoot falselyIsometric #[0]).run 2000000).1.isOk = false :=
  by decide +kernel
private def pureFalselyIsometric : Qirf.Artifact :=
  {falselyIsometric with rootInterface := some ([.bit],[.bit])}
example : accepts {compare with actual :=
    {compare.actual with artifact := pureFalselyIsometric,output := ⟨1,[1],1⟩}} = false := by decide +kernel
example : accepts compare 0 = false := by decide +kernel
example : accepts {compare with actual := {compare.actual with order := #[]}} = false :=
  by decide +kernel

-- A genuine rectangular Unit -> Bit preparation uses distinct common ports.
private def preparation : Qirf.Artifact :=
  ⟨#[⟨[⟨0,[],0⟩],[],[.pure (.unpackUnit 0),.pure (.init0 1 0)],[1],[],.iso⟩],
    #[],#[],0,some ([.unit],[.bit])⟩
private def preparedLeaf : LeafRequest :=
  ⟨preparation,#[0],⟨0,[],0⟩,⟨1,[0],1⟩,⟨2,1,[Scalar.one,Scalar.zero]⟩⟩
private def rectangular : QleisliKernel.Qirf.EngineeringPure.Request :=
  ⟨[.unit],[.bit],preparedLeaf,preparedLeaf,⟨0,0⟩⟩
example : accepts rectangular = true := by decide +kernel
example : accepts {rectangular with codomain := [.bits 1]} = false := by decide +kernel

end EngineeringArtifactTests

/- Complete instrument engineering checks are separate from exact equality,
pure capabilities, cleanup, resource evidence and native/public acceptance. -/
namespace EngineeringInstrumentTests
open QleisliKernel.Semantics.Exact QleisliKernel.Engineering.Instrument

private def oneCell (value : Scalar) : Matrix := ⟨1,1,[value]⟩
private def half : Scalar := ⟨⟨1,1⟩,.integer 0,.integer 0,.integer 0⟩
private def actualUnit : List Raw.InstrumentEquality.History :=
  [⟨[false],oneCell half⟩,⟨[false],oneCell half⟩,
   ⟨[false],oneCell half⟩,⟨[true],oneCell half⟩]
private def idealUnit : List Raw.InstrumentEquality.History :=
  [⟨[false],oneCell Scalar.one⟩,⟨[true],oneCell Scalar.zero⟩]
private def quarter : Coefficient := ⟨1,2⟩
private def acceptsUnit (epsilon : Coefficient) (majorants : List Coefficient)
    (work : Nat := 2000000) : Bool :=
  ((checkHistories 1 1 1 actualUnit idealUnit epsilon majorants).run work).1.isOk

-- Unnormalized branch probabilities are 3/4 and 1/4, against 1 and 0.
-- The independently predicted sufficient bound is 1/2, not a squared budget.
example : acceptsUnit ⟨1,1⟩ [quarter,quarter] = true := by decide +kernel
example : acceptsUnit quarter [quarter,quarter] = false := by decide +kernel
example : acceptsUnit ⟨1,1⟩ [quarter,.integer 0] = false := by decide +kernel
example : acceptsUnit (.integer 0) [.integer 0,.integer 0] = false := by decide +kernel
example : acceptsUnit (.integer 2) [quarter] = false := by decide +kernel
example : acceptsUnit (.integer 2) [quarter,quarter,quarter] = false := by decide +kernel
example : acceptsUnit (.integer 2) [⟨2,3⟩,quarter] = false := by decide +kernel
example : acceptsUnit (.integer 2) [.integer (-1),quarter] = false := by decide +kernel
example : acceptsUnit (.integer (-1)) [quarter,quarter] = false := by decide +kernel
example : acceptsUnit ⟨0,1⟩ [quarter,quarter] = false := by decide +kernel
example : acceptsUnit (.integer (2^126)) [.integer (2^126),quarter] = false := by decide +kernel
example : acceptsUnit ⟨1,1⟩ [quarter,quarter] 0 = false := by decide +kernel

-- All four coordinates matter. The two off-diagonal Choi coefficients of T
-- differ from identity by conjugate nonreal values, each bounded by 7/8.
private def id2 : Matrix := ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,Scalar.one]⟩
private def t : Matrix :=
  ⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,QleisliKernel.Exact.Scalar.phase 1]⟩
private def phaseMajorants (budget : Coefficient) : List Coefficient :=
  (cells 2 2 [[false]]).map fun cell =>
    if (cell.row == 0 && cell.col == 0 && cell.otherRow == 1 && cell.otherCol == 1) ||
       (cell.row == 1 && cell.col == 1 && cell.otherRow == 0 && cell.otherCol == 0)
    then budget else .integer 0
private def phaseAccepts (budget epsilon : Coefficient) : Bool :=
  ((checkHistories 2 2 1 [⟨[false],t⟩] [⟨[false],id2⟩]
      epsilon (phaseMajorants budget)).run 2000000).1.isOk
example : phaseAccepts ⟨7,3⟩ ⟨7,2⟩ = true := by decide +kernel
example : phaseAccepts ⟨1,1⟩ ⟨7,2⟩ = false := by decide +kernel
example : phaseAccepts ⟨7,3⟩ ⟨7,3⟩ = false := by decide +kernel
private def minusId : Matrix := ⟨2,2,[
  QleisliKernel.Exact.Scalar.phase 4,Scalar.zero,Scalar.zero,QleisliKernel.Exact.Scalar.phase 4]⟩
-- Equal instruments may have different pure global phases: this success
-- supplies no pure phase agreement or coherent-control permission.
example : ((checkHistories 2 2 1 [⟨[false],minusId⟩] [⟨[false],id2⟩]
    (.integer 0) (List.replicate 16 (.integer 0))).run 2000000).1.isOk = true := by decide +kernel
private def halfId : Matrix := ⟨2,2,[half,Scalar.zero,Scalar.zero,half]⟩
private def residualActual : List Raw.InstrumentEquality.History :=
  [⟨[false],halfId⟩,⟨[false],halfId⟩,⟨[false],halfId⟩,⟨[true],halfId⟩]
private def residualMajorants : List Coefficient :=
  (cells 2 2 [[false],[true]]).map fun cell =>
    if cell.row == cell.col && cell.otherRow == cell.otherCol then quarter else .integer 0
-- Every residual density-matrix coordinate remains present. This sufficient
-- coefficient bound is conservative: its sum is 2, while the exact norm is 1/2.
example : ((checkHistories 2 2 1 residualActual [⟨[false],id2⟩]
    (.integer 2) residualMajorants).run 2000000).1.isOk = true := by decide +kernel
example : ((checkHistories 2 2 1 residualActual [⟨[false],id2⟩]
    (.integer 1) residualMajorants).run 2000000).1.isOk = false := by decide +kernel
private def resetHistories : List Raw.InstrumentEquality.History :=
  [⟨[false],⟨2,2,[Scalar.one,Scalar.zero,Scalar.zero,Scalar.zero]⟩⟩,
   ⟨[false],⟨2,2,[Scalar.zero,Scalar.one,Scalar.zero,Scalar.zero]⟩⟩]
-- Reset and identity both return false with probability one; an entangled
-- input distinguishes their residual channels, so zero distance must refuse.
example : ((checkHistories 2 2 1 resetHistories [⟨[false],id2⟩]
    (.integer 0) (List.replicate 16 (.integer 0))).run 2000000).1.isOk = false := by decide +kernel
-- Invalid matrices, public labels, and omitted/impossible outcomes refuse.
example : ((checkHistories 1 1 1 [] idealUnit (.integer 2) [quarter,quarter]).run 2000000).1.isOk =
    false := by decide +kernel
example : ((checkHistories 1 1 1 [⟨[],oneCell half⟩] idealUnit (.integer 2) [quarter,quarter]).run
    2000000).1.isOk = false := by decide +kernel
example : ((checkHistories 1 1 1 [⟨[false],⟨1,1,[]⟩⟩] idealUnit (.integer 2) [quarter,quarter]).run
    2000000).1.isOk = false := by decide +kernel

open QleisliKernel.Semantics.Observation
private def randomBody : Program := ⟨[⟨0,[],0⟩],[],
  [.pure (.unpackUnit 0),.pure (.init0 1 1),.pure (.gate .h 1 2),.measure 2 0,
   .pure (.init0 3 2),.pure (.gate .h 3 4),.measure 4 1,.and 0 1 2],[],[2],.observe⟩
private def falseBody : Program := ⟨[⟨0,[],0⟩],[],
  [.pure (.unpackUnit 0),.pure (.init0 1 1),.measure 1 2],[],[2],.observe⟩
private def artifact (body : Program) : Qirf.Artifact := ⟨#[body],#[],#[],0,none⟩
private def request : Qirf.EngineeringInstrument.Request :=
  ⟨artifact randomBody,#[0],artifact falseBody,#[0],⟨[.unit],[.bit]⟩,
    ⟨[.unit],[.bit]⟩,⟨"actual","ideal",[]⟩,⟨1,1⟩,[quarter,quarter]⟩
private def originalAccepts (value : Qirf.EngineeringInstrument.Request) : Bool :=
  ((Qirf.EngineeringInstrument.check value).run 2000000).1.isOk
example : originalAccepts request = true := by decide +kernel
example : originalAccepts {request with epsilon := quarter} = false := by decide +kernel
example : originalAccepts {request with expectedSignature := ⟨[.bits 0],[.bit]⟩} = false := by decide +kernel
example : originalAccepts {request with expectedSignature := ⟨[.unit],[.bits 1]⟩} = false := by decide +kernel
example : originalAccepts {request with actualOrder := #[]} = false := by decide +kernel
example : originalAccepts {request with actual := artifact {randomBody with effect := .unitary}} =
    false := by decide +kernel
example : originalAccepts {request with actual := artifact {randomBody with effect := .iso}} =
    false := by decide +kernel
example : originalAccepts {request with actual := artifact {randomBody with operations := randomBody.operations.drop 1}} =
    false := by decide +kernel
-- The unchanged exact gate still rejects this nonzero difference.
example : ((Qirf.InstrumentContract.check request.actual request.actualOrder request.expected
    request.expectedOrder request.actualSignature request.expectedSignature request.identity).run
    2000000).1.isOk = false := by decide +kernel
end EngineeringInstrumentTests


/-! Small executable carrier/encoding regressions for #64. These do not check
source syntax, original-body equations, qmatch, protocol integration or ownership.
The largest generated matrix is 8x6 (three physical bits), below the six-bit
finite profile; rejected huge widths never enumerate a code.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace FiniteCarrierExamples
open QleisliKernel.Semantics.FiniteCarrier QleisliKernel.Semantics.Exact

deriving instance DecidableEq for Except

def origin : Origin := ⟨"labels","Tri","pub enum Tri { A, B, C }"⟩
def tri : Basis := [.enumeration origin ["A","B","C"]]
def four : Basis := [.enumeration ⟨"labels","Four","pub enum Four { A, B, C, D }"⟩ ["A","B","C","D"]]
def emptyRecord : Basis := [.record ⟨"labels","Empty","pub struct Empty {}"⟩ []]
def one : Basis := [.enumeration ⟨"labels","One","pub enum One { Only }"⟩ ["Only"]]

def value {α : Type} (action : QleisliKernel.Finite.WorkM α) := (action.run 1000000).1

example : layout tri = some ⟨2,[0,1,2]⟩ := by decide
example : layout four = some ⟨2,[0,1,2,3]⟩ := by decide
example : dimension tri = some 3 ∧ dimension four = some 4 := by decide

def embedding : Matrix := ⟨4,3,([1,0,0, 0,1,0, 0,0,1, 0,0,0] : List Int).map fun n =>
  ⟨.integer n,.integer 0,.integer 0,.integer 0⟩⟩

example : value (QleisliKernel.FiniteCarrier.code tri) = .ok embedding := by decide
example : ((QleisliKernel.Exact.Matrix.isometryWork embedding).run 1000000).1 = .ok true := by decide

-- Complete nominal trees stay distinct even when physical matrices coincide.
def reordered : Basis := [.enumeration origin ["B","A","C"]]
example : tri ≠ reordered := by decide
example : layout tri = layout reordered := by decide
example : one ≠ [.unit] ∧ one ≠ [.bits 0] ∧ one ≠ emptyRecord := by decide
example : layout one = some singleton ∧ layout emptyRecord = some singleton := by decide
example : value (QleisliKernel.FiniteCarrier.code emptyRecord) = .ok ⟨1,1,[Scalar.one]⟩ := by decide

def record : Basis :=
  .record ⟨"labels","Tagged","pub struct Tagged { tag: Tri, flag: Bit }"⟩ ["tag","flag"] :: tri ++ [.bit]
def reversedRecord : Basis :=
  [.record ⟨"labels","Reversed","pub struct Reversed { flag: Bit, tag: Tri }"⟩ ["flag","tag"],.bit] ++ tri

example : layout record = some ⟨3,[0,1,2,4,5,6]⟩ := by decide
example : dimension record = some 6 := by decide
example : layout reversedRecord = some ⟨3,[0,1,2,3,4,5]⟩ := by decide
example : layout record ≠ layout reversedRecord := by decide
example : value (QleisliKernel.FiniteCarrier.code record) =
    .ok (encoding ⟨3,[0,1,2,4,5,6]⟩) := by decide +kernel

example : value (QleisliKernel.FiniteCarrier.read [.enumeration origin []]) = .error .invalid := by decide
example : value (QleisliKernel.FiniteCarrier.read [.enumeration origin ["A","A"]]) = .error .invalid := by decide
example : value (QleisliKernel.FiniteCarrier.read [.record origin ["a","b"],.bit]) = .error .invalid := by decide
example : value (QleisliKernel.FiniteCarrier.read [.tuple 1,.bit]) = .error .invalid := by decide
example : value (QleisliKernel.FiniteCarrier.read [.bits 100000]) = .error .limit := by decide
example : ((QleisliKernel.FiniteCarrier.read tri).run 0).1 =
    .error (.arithmetic (.workLimit 129)) := by decide

#print axioms QleisliKernel.FiniteCarrier.read_reference
#print axioms QleisliKernel.FiniteCarrier.code_conditions

end FiniteCarrierExamples

/-! Original-body equations on proper finite code spaces; no native or source
API is enabled. Largest new physical matrix: 4x4 (two bits).
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace CarrierBodyExamples
open QleisliKernel QleisliKernel.Semantics.Exact
open QleisliKernel.Semantics.CarrierInterface QleisliKernel.Semantics.Finite
open QleisliKernel.Semantics.Observation

private def matrix (rows cols : Nat) (values : List Int) : Matrix :=
  ⟨rows,cols,values.map fun n => ⟨.integer n,.integer 0,.integer 0,.integer 0⟩⟩
private def cycle : Matrix := matrix 3 3 [0,0,1, 1,0,0, 0,1,0]
private def identity3 : Matrix := matrix 3 3 [1,0,0, 0,1,0, 0,0,1]
private def input : Owner := ⟨⟨0,[7,19],2⟩,FiniteCarrierExamples.tri⟩
private def output : Owner := ⟨⟨1,[7,19],2⟩,FiniteCarrierExamples.tri⟩
private def interface : Interface := ⟨[input],[output],.unitary⟩
private def body (steps : List Step) : Program :=
  ⟨[input.port],[],[.pure (.applyUnitary 0 1 steps)],[1],[],.unitary⟩
private def step (axes permutation phases : List Nat) : List Step :=
  [⟨[],.monomial axes permutation phases⟩]
private def cycleSteps : List Step := step [0,1] [1,2,0,3] [0,0,0,0]
private def artifact (steps : List Step) : Qirf.Artifact :=
  ⟨#[body steps],#[],#[],0,none⟩
private def accepts (data : Qirf.Artifact) (attached required : Interface)
    (logical : Matrix) (order : Array Nat := #[0]) (work : Nat := 2000000) : Bool :=
  ((Qirf.Carrier.check data order attached required logical).run work).1.isOk

example : accepts (artifact cycleSteps) interface interface cycle = true := by decide +kernel
example : accepts (artifact []) interface interface identity3 = true := by decide +kernel
-- Caller-visible Isometry remains Isometry after checking a square pure map.
example : ((Qirf.Carrier.check (artifact []) #[0]
    {interface with publicEffect := .iso} {interface with publicEffect := .iso} identity3).run 2000000).1.map
    (fun checked => checked.interface.publicEffect) = .ok .iso := by decide +kernel
-- A physically valid four-cycle leaks the third logical basis state out of
-- the three-state code. Equal width and whole-space unitarity do not suffice.
example : accepts (artifact (step [0,1] [1,2,3,0] [0,0,0,0]))
    interface interface cycle = false := by decide +kernel
example : accepts (artifact (step [0,1] [1,2,0,3] [0,0,1,0]))
    interface interface cycle = false := by decide +kernel
example : accepts (artifact (step [1,0] [1,2,0,3] [0,0,0,0]))
    interface interface cycle = false := by decide +kernel
example : accepts (artifact cycleSteps) interface interface identity3 = false := by decide +kernel

private def threeToFour : Interface :=
  {interface with outputs := [⟨output.port,FiniteCarrierExamples.four⟩],publicEffect := .iso}
example : accepts (artifact []) threeToFour threeToFour FiniteCarrierExamples.embedding = true :=
  by decide +kernel
-- The same physical 4x4 identity is not a logical 3->4 Unitary operation.
example : accepts (artifact []) {threeToFour with publicEffect := .unitary}
    {threeToFour with publicEffect := .unitary} FiniteCarrierExamples.embedding = false :=
  by decide +kernel
example : accepts (artifact []) threeToFour interface identity3 = false := by decide +kernel
-- Same code matrix, different original variant order: stale interface refuses.
example : accepts (artifact cycleSteps) interface
    {interface with inputs := [⟨input.port,FiniteCarrierExamples.reordered⟩]} cycle = false :=
  by decide +kernel
example : accepts (artifact cycleSteps) interface
    {interface with outputs := [⟨⟨1,[19,7],2⟩,FiniteCarrierExamples.tri⟩]} cycle = false :=
  by decide +kernel
example : accepts (artifact cycleSteps) {interface with publicEffect := .observe}
    {interface with publicEffect := .observe} cycle = false := by decide +kernel

-- Fresh dependency checking retains original implementations/specifications.
private def dependency (implementation : List Step) : Qirf.Artifact :=
  ⟨#[body implementation,body cycleSteps,body [⟨[],.contract [0,1] 0 false⟩]],
    #[⟨[.bits 2],0,.circuit 1,"implementation","specification",[]⟩],#[],2,none⟩
example : accepts (dependency cycleSteps) interface interface cycle #[0,1,3,2] = true :=
  by decide +kernel
example : accepts (dependency []) interface interface cycle #[0,1,3,2] = false :=
  by decide +kernel
example : accepts (dependency cycleSteps) interface interface cycle #[0,1,2,3] = false :=
  by decide +kernel

-- An empty record remains an owner despite contributing no matrix axes. Its
-- scalar phase acts on the complete live frame and must not disappear.
private def empty : Owner := ⟨⟨0,[],0⟩,FiniteCarrierExamples.emptyRecord⟩
private def bit : Owner := ⟨⟨1,[19],1⟩,[.bit]⟩
private def zeroInterface : Interface := ⟨[empty,bit],[{empty with port := ⟨2,[],0⟩},bit],.unitary⟩
private def scalarBody : Program :=
  ⟨[empty.port,bit.port],[],[.pure (.applyUnitary 0 2 [⟨[],.monomial [] [0] [4]⟩])],
    [2,1],[],.unitary⟩
private def scalar : Qirf.Artifact := ⟨#[scalarBody],#[],#[],0,none⟩
private def minusIdentity : Matrix := matrix 2 2 [-1,0,0,-1]
example : accepts scalar zeroInterface zeroInterface minusIdentity = true := by decide +kernel
example : accepts scalar zeroInterface zeroInterface (matrix 2 2 [1,0,0,1]) = false :=
  by decide +kernel
private def dropped : Interface := ⟨[bit],[bit],.unitary⟩
example : accepts scalar dropped dropped minusIdentity = false := by decide +kernel
example : accepts scalar zeroInterface
    {zeroInterface with inputs := [⟨empty.port,[.unit]⟩,bit]} minusIdentity = false :=
  by decide +kernel
example : accepts scalar {zeroInterface with outputs := [bit,⟨⟨2,[],0⟩,empty.basis⟩]}
    {zeroInterface with outputs := [bit,⟨⟨2,[],0⟩,empty.basis⟩]} minusIdentity = false :=
  by decide +kernel

-- Hidden observation may not acquire a pure carrier label, whether the raw
-- label is honest or falsely Unit/Isometry. No public result exposes it.
private def observing (effect : Semantics.Raw.Effect) : Qirf.Artifact :=
  ⟨#[⟨[bit.port],[],[.discard 1,.pure (.init0 2 23)],[2],[],effect⟩],#[],#[],0,none⟩
private def observingInterface : Interface := ⟨[bit],[⟨⟨2,[23],1⟩,[.bit]⟩],.iso⟩
example : accepts (observing .observe) observingInterface observingInterface
    (matrix 2 2 [1,0,0,1]) = false := by decide +kernel
example : accepts (observing .unitary) observingInterface observingInterface
    (matrix 2 2 [1,0,0,1]) = false := by decide +kernel
example : accepts (observing .iso) observingInterface observingInterface
    (matrix 2 2 [1,0,0,1]) = false := by decide +kernel
example : accepts (artifact cycleSteps) interface interface cycle #[] = false := by decide +kernel
example : accepts (artifact cycleSteps) interface interface cycle #[0] 0 = false := by decide +kernel
-- Width metadata cannot substitute for the complete original wire list.
example : ((Qirf.Carrier.ownerCode [{input with port := ⟨0,[7],2⟩}]).run 2000000).1.isOk = false :=
  by decide +kernel
-- Concatenation would form a valid pair, but the first owner's incomplete
-- tree may not steal the second owner's Unit node to finish its own shape.
private def stolen : List Owner :=
  [⟨⟨0,[0],1⟩,[.pair,.bit]⟩,⟨⟨1,[1],1⟩,[.unit,.bit]⟩]
example : Semantics.FiniteCarrier.layout (forest stolen) = some ⟨2,[0,1,2,3]⟩ := by decide
example : ((QleisliKernel.FiniteCarrier.code (forest stolen)).run 2000000).1.isOk = true :=
  by decide +kernel
example : ((Qirf.Carrier.ownerCode stolen).run 2000000).1.isOk = false :=
  by decide +kernel

#print axioms Qirf.Carrier.ownerCode_conditions
#print axioms Qirf.Carrier.readOwners_conditions
#print axioms Qirf.Carrier.check_postcondition
end CarrierBodyExamples

namespace CarrierSourceExamples
open Semantics.FiniteCarrier

def text := "// enum Tri { Wrong }\npub enum Tri { A, B, C, }\n/* struct Box { wrong: Bit } */\npub struct Box { pub tag: Tri, flag: Bit }\nstruct Empty {}\nclassical fn f(x: Bit) -> Bit { x }"
def sources : SourceTypes.Sources := #[("labels",text)]
def tri : Basis := [.enumeration ⟨"labels","Tri",text⟩ ["A","B","C"]]
def boxType : Basis := .record ⟨"labels","Box",text⟩ ["tag","flag"] :: tri ++ [.bit]
def value {α : Type} (action : Finite.WorkM α) := (action.run 10000000).1
def refused {α : Type} (action : Finite.WorkM α) := !(value action).isOk

example : value (SourceTypes.check sources tri) = .ok () := by decide +kernel
example : value (SourceTypes.check sources boxType) = .ok () := by decide +kernel
example : value (SourceTypes.check sources [.record ⟨"labels","Empty",text⟩ []]) = .ok () := by decide +kernel
example : refused (SourceTypes.check sources [.enumeration ⟨"labels","Tri",text⟩ ["A","C","B"]]) := by decide +kernel
example : refused (SourceTypes.check sources [.enumeration ⟨"labels","Tri",text⟩ ["A","B","C","D"]]) := by decide +kernel
example : refused (SourceTypes.check sources [.enumeration ⟨"other","Tri",text⟩ ["A","B","C"]]) := by decide +kernel
example : refused (SourceTypes.check sources [.enumeration ⟨"labels","f",text⟩ ["A","B","C"]]) := by decide +kernel
example : refused (SourceTypes.check sources [.enumeration ⟨"labels","Tri",text ++ " "⟩ ["A","B","C"]]) := by decide +kernel
example : refused (SourceTypes.check sources (.record ⟨"labels","Box",text⟩ ["flag","tag"] :: [.bit] ++ tri)) := by decide +kernel
example : refused (SourceTypes.check sources (.record ⟨"labels","Box",text⟩ ["tag","flag"] :: [.bits 2,.bit])) := by decide +kernel
example : refused (SourceTypes.check #[("labels",text),("labels",text)] tri) := by decide +kernel
example : refused (SourceTypes.check #[("labels",text ++ "\nenum Tri { D }")] tri) := by decide +kernel

-- Reserved words must be refused in the actual independently reconstructed
-- declaration/member positions, not only by the ordinary Rust parser.
def reservedDeclaration := "pub enum match { A }"
example : value (SourceTypes.check #[("labels",reservedDeclaration)]
    [.enumeration ⟨"labels","match",reservedDeclaration⟩ ["A"]]) = .error .request := by decide +kernel
def reservedVariant := "pub enum Label { match }"
example : value (SourceTypes.check #[("labels",reservedVariant)]
    [.enumeration ⟨"labels","Label",reservedVariant⟩ ["match"]]) = .error .request := by decide +kernel
def reservedField := "pub struct Label { match: Unit }"
example : value (SourceTypes.check #[("labels",reservedField)]
    [.record ⟨"labels","Label",reservedField⟩ ["match"],.unit]) = .error .request := by decide +kernel

-- qmatch is also reserved by the shared source grammar. These assertions
-- exercise the actual independent declaration/member reader.
def reservedQmatchDeclaration := "pub enum qmatch { A }"
example : value (SourceTypes.check #[("labels",reservedQmatchDeclaration)]
    [.enumeration ⟨"labels","qmatch",reservedQmatchDeclaration⟩ ["A"]]) = .error .request := by decide +kernel
def reservedQmatchVariant := "pub enum Label { qmatch }"
example : value (SourceTypes.check #[("labels",reservedQmatchVariant)]
    [.enumeration ⟨"labels","Label",reservedQmatchVariant⟩ ["qmatch"]]) = .error .request := by decide +kernel
def reservedQmatchField := "pub struct Label { qmatch: Unit }"
example : value (SourceTypes.check #[("labels",reservedQmatchField)]
    [.record ⟨"labels","Label",reservedQmatchField⟩ ["qmatch"],.unit]) = .error .request := by decide +kernel

def nested := "pub struct Pair { flags: (Bit, Bits<0>), tag: labels::Tri }"
def nestedType : Basis := [.record ⟨"main","Pair",nested⟩ ["flags","tag"],.pair,.bit,.bits 0] ++ tri
example : value (SourceTypes.check (sources.push ("main",nested)) nestedType) = .ok () := by decide +kernel
example : value (SourceTypes.literalWidth "6") = .ok 6 := by decide
example : value (SourceTypes.literalWidth "7") = .error .limit := by decide
example : value (SourceTypes.literalWidth "00") = .error .request := by decide
example : value (SourceTypes.literalWidth "0006") = .error .request := by decide
example : value (SourceTypes.literalWidth "0007") = .error .request := by decide
example : value (SourceTypes.literalWidth "0x") = .error .request := by decide

def noncanonicalDecimal := "struct Word { bits: Bits<02> }"
example : refused (SourceTypes.check #[("main",noncanonicalDecimal)]
    [.record ⟨"main","Word",noncanonicalDecimal⟩ ["bits"],.bits 2]) := by decide +kernel
def recursive := "struct Loop { again: Loop }"
example : refused (SourceTypes.check #[("main",recursive)]
    [.record ⟨"main","Loop",recursive⟩ ["again"],.unit]) := by decide +kernel
def imported := "use labels::{Tri}; struct Box { tag: Tri }"
example : value (SourceTypes.check (sources.push ("main",imported))
    (.record ⟨"main","Box",imported⟩ ["tag"] :: tri)) = .ok () := by decide +kernel
example : (SourceTypes.lex "/* enum X {} /* nested */ */ enum Y { A }").isOk := by decide
example : !(SourceTypes.lex "/* unfinished").isOk := by decide
example : !(SourceTypes.lex "enum X { A }\r").isOk := by decide
example : (SourceTypes.lex "enum X { A }\r\n").isOk := by decide
example : (SourceTypes.lex "// enum X { A }\nenum Y { B }") =
    .ok ["enum","Y","{","B","}"] := by decide

-- Imported spellings must reconstruct the original declaration, not a facade.
def facade := "pub use labels::{Tri};"
def qualifiedFacade := "struct Box { tag: bridge::Tri }"
def importedFacade := "use bridge::Tri; struct Box { tag: Tri }"
def aliasSources : SourceTypes.Sources := sources.push ("bridge",facade)
def box (source : String) (child : Basis := tri) : Basis :=
  .record ⟨"main","Box",source⟩ ["tag"] :: child
example : value (SourceTypes.check (aliasSources.push ("main",qualifiedFacade))
    (box qualifiedFacade)) = .ok () := by decide +kernel
example : value (SourceTypes.check (aliasSources.push ("main",importedFacade))
    (box importedFacade)) = .ok () := by decide +kernel
example : refused (SourceTypes.check (aliasSources.push ("main",importedFacade))
    (box importedFacade [.enumeration ⟨"bridge","Tri",facade⟩ ["A","B","C"]])) := by decide +kernel
example : refused (SourceTypes.check (aliasSources.push ("main",importedFacade))
    (box importedFacade [.enumeration ⟨"labels","Tri",text⟩ ["C","B","A"]])) := by decide +kernel
example : refused (SourceTypes.check (sources.push ("main",importedFacade))
    (box importedFacade)) := by decide +kernel
-- A private import is visible unqualified in its own module, never a member.
def privateFacade := "use labels::Tri; struct Box { tag: Tri }"
example : value (SourceTypes.check (sources.push ("main",privateFacade))
    (box privateFacade)) = .ok () := by decide +kernel
example : refused (SourceTypes.check ((sources.push ("bridge",privateFacade)).push ("main",qualifiedFacade))
    (box qualifiedFacade)) := by decide +kernel
def selfQualified := "use labels::Tri; struct Box { tag: main::Tri }"
example : refused (SourceTypes.check (sources.push ("main",selfQualified))
    (box selfQualified)) := by decide +kernel
-- Canonical lookup has no category, visibility or same-width fallback.
def privateType := "enum Tri { A, B, C }"
example : refused (SourceTypes.check #[("labels",privateType),("main",imported)]
    (box imported [.enumeration ⟨"labels","Tri",privateType⟩ ["A","B","C"]])) := by decide +kernel
example : refused (SourceTypes.check #[("labels",privateType),("bridge",facade),("main",importedFacade)]
    (box importedFacade [.enumeration ⟨"labels","Tri",privateType⟩ ["A","B","C"]])) := by decide +kernel
-- Public self-reexports cannot promote even an otherwise same-module private type.
def selfPromoted := "enum Tri { A, B, C } pub use labels::Tri;"
example : refused (SourceTypes.check #[("labels",selfPromoted),("main",imported)]
    (box imported [.enumeration ⟨"labels","Tri",selfPromoted⟩ ["A","B","C"]])) := by decide +kernel
def wrongCategory := "pub classical fn Tri(x: Bit) -> Bit { x }"
example : refused (SourceTypes.check #[("labels",wrongCategory),("main",imported)]
    (box imported)) := by decide +kernel
def collision := "use labels::Tri; enum Tri { A, B, C } struct Box { tag: Tri }"
example : refused (SourceTypes.check (sources.push ("main",collision))
    (box collision)) := by decide +kernel
def duplicate := "use labels::{Tri,Tri}; struct Box { tag: Tri }"
example : refused (SourceTypes.check (sources.push ("main",duplicate))
    (box duplicate)) := by decide +kernel
def cycleA := "pub use bridge::Tri;"
def cycleB := "pub use labels::Tri;"
example : refused (SourceTypes.check #[("labels",cycleA),("bridge",cycleB),("main",imported)]
    (box imported)) := by decide +kernel
-- Module qualification never treats a local declaration as a module alias.
def moduleShadow := "enum bridge { Only } struct Box { tag: bridge::Tri }"
example : value (SourceTypes.check (aliasSources.push ("main",moduleShadow))
    (box moduleShadow)) = .ok () := by decide +kernel
-- Nested/grouped paths retain source order and contextual std module keywords.
def importPaths (text : String) := SourceTypes.lex text >>= SourceTypes.Imports.read
example : importPaths "a::{b::{Tri,Four,},One},c::Empty" = .error "unexpected import separator" := by decide
example : importPaths "{a::{b::{Tri,Four,},One},c::Empty,}" =
    .ok [["Tri","b","a"],["Four","b","a"],["One","a"],["Empty","c"]] := by decide
example : importPaths "std::{basis::Tri,observe::Tri,classical::Tri}" =
    .ok [["Tri","basis","std"],["Tri","observe","std"],["Tri","classical","std"]] := by decide
example : !(importPaths "a::{}").isOk := by decide
example : !(importPaths "a::{Tri,,Four}").isOk := by decide
example : !(importPaths "a::{Tri,::Four}").isOk := by decide
example : !(importPaths "a::Tri as Other").isOk := by decide
example : !(importPaths "a::*").isOk := by decide
example : !(importPaths "::a::Tri").isOk := by decide
example : !(importPaths "a::_").isOk := by decide
example : !(importPaths "a::basis::Tri").isOk := by decide
example : !(SourceTypes.Imports.read ((List.replicate 65 "{") ++ ["a","::","Tri"] ++
    List.replicate 65 "}")).isOk := by decide

end CarrierSourceExamples


namespace CarrierSourceCoverageExamples
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
set_option Elab.async false

open Semantics.FiniteCarrier Semantics.CarrierInterface Semantics.Exact

private def original := "pub enum Tri { A, B, C }"
private def basis : Basis := [.enumeration ⟨"labels","Tri",original⟩ ["A","B","C"]]
private def owner : Owner := ⟨⟨0,[0,1],2⟩,basis⟩
private def interface : Interface := ⟨[owner],[owner],.unitary⟩
private def identity : Matrix := ⟨3,3,[1,0,0,0,1,0,0,0,1].map fun n =>
  ⟨.integer n,.integer 0,.integer 0,.integer 0⟩⟩
-- The actual root has no circuit evidence. Its declarations are consumed only
-- by the typed source reader, not by an invented self-comparison dependency.
private def artifact (rows : Array (String × String)) : Qirf.Artifact :=
  ⟨#[⟨[owner.port],[],[],[0],[],.unitary⟩],#[],rows,0,none⟩
private def data := artifact #[("labels",original)]
private def rows := Qirf.Carrier.sourceRows interface interface
private def request : Protocol.Carrier.Request := ⟨interface,interface,identity⟩
private def typed (value : Qirf.Artifact) (required : Protocol.Carrier.Request := request) := do
  Protocol.Carrier.checkSources value.sources required
  Qirf.Carrier.check value #[0] required.attached required.required required.logical
private def accepts {α : Type} (action : Finite.WorkM α) : Bool :=
  (action.run 2000000).1.isOk

-- Source-coverage rejection tests use the actual checker postconditions.
-- The carrier proof follows the retained root check; the typed proof passes
-- the source check's actual remaining work to the carrier check.
private theorem ordinary_refuses (value : Qirf.Artifact) (order : Array Nat)
    (coverage : Qirf.Validity.sourcesUsed value = false) (work : Nat) :
    ((Qirf.Validity.checkRoot value order).run work).1.isOk = false := by
  cases checked : (Qirf.Validity.checkRoot value order).run work with
  | mk result left =>
    cases result with
    | error error => rfl
    | ok root =>
      have facts := Qirf.Validity.checkRoot_postcondition value order root work left checked
      have impossible : (true : Bool) = false := facts.sources.symm.trans coverage
      cases impossible

private theorem carrier_refuses (value : Qirf.Artifact) (order : Array Nat)
    (attached required : Interface) (logical : Matrix)
    (coverage : Qirf.Validity.sourcesUsedWithSources value
      (Qirf.Carrier.sourceRows attached required) = false) (work : Nat) :
    ((Qirf.Carrier.check value order attached required logical).run work).1.isOk = false := by
  cases checked : (Qirf.Carrier.check value order attached required logical).run work with
  | mk result left =>
    cases result with
    | error error => rfl
    | ok accepted =>
      have facts := Qirf.Carrier.check_postcondition value order attached required logical
        accepted work left checked
      obtain ⟨beforeRoot,afterRoot,root⟩ := facts.root
      obtain ⟨afterCharges,checkedRoot⟩ := Qirf.Carrier.sourceRoot_result value order
        attached required accepted.root beforeRoot afterRoot root
      have actual := Qirf.Validity.checkRootWithSources_postcondition value order
        (Qirf.Carrier.sourceRows attached required) accepted.root afterCharges afterRoot checkedRoot
      have impossible : (true : Bool) = false := actual.sources.symm.trans coverage
      cases impossible

private theorem typed_refuses (value : Qirf.Artifact) (required : Protocol.Carrier.Request)
    (refuses : ∀ work, ((Qirf.Carrier.check value #[0] required.attached
      required.required required.logical).run work).1.isOk = false) (work : Nat) :
    ((typed value required).run work).1.isOk = false := by
  change ((Protocol.Carrier.checkSources value.sources required >>=
    fun _ => Qirf.Carrier.check value #[0] required.attached required.required
      required.logical).run work).1.isOk = false
  rw [Finite.bind_run]
  cases sourceStep : (Protocol.Carrier.checkSources value.sources required).run work with
  | mk result remaining =>
    cases result with
    | error error => rfl
    | ok sourceValue => exact refuses remaining

example : Qirf.Validity.sourcesUsed data = false := by decide_cbv
example : Qirf.Validity.sourcesUsedWithSources data rows = true := by decide_cbv
example : accepts (Qirf.Validity.checkRoot data #[0]) = false := by
  change ((Qirf.Validity.checkRoot data #[0]).run 2000000).1.isOk = false
  exact ordinary_refuses data #[0] (by decide_cbv) 2000000

-- Expose the actual owner-code result before reducing the rest of the check.
-- Reducing the dependent witness directly repeats the original computation.
private theorem shared_witness {α : Type} {action : Finite.WorkM α} {before after : Nat} {value : α}
    (ok : action.run before = (.ok value,after)) :
    (Finite.SourceBudget.shared.run (SourceTypes.NaturalAffine.witness action)).run before =
      (.ok (⟨value,before,after,ok⟩,.shared),after) := by
  have step : (SourceTypes.NaturalAffine.witness action).run before =
      (.ok ⟨value,before,after,ok⟩,after) := by
    simp only [ExceptT.run,SourceTypes.NaturalAffine.witness]
    split <;> rename_i _ _ h <;> have result := ok.symm.trans h <;> cases result
    rfl
  simp only [Finite.SourceBudget.run,ExceptT.run] at *
  rw [step]
  rfl

example : accepts (typed data) = true := by
  have originalChecked :
      (Protocol.Carrier.checkSources data.sources request).run 2000000 = (.ok (),1998448) := by cbv
  have input : (Qirf.Carrier.ownerCode interface.inputs).run 1998448 =
      (.ok (encoding ⟨2,[0,1,2]⟩),1997768) := by cbv
  have output : (Qirf.Carrier.ownerCode interface.outputs).run 1997768 =
      (.ok (encoding ⟨2,[0,1,2]⟩),1997088) := by cbv
  unfold accepts typed
  rw [Finite.bind_run,originalChecked]
  change ((Qirf.Carrier.check data #[0] interface interface identity).run 1998448).1.isOk = true
  unfold Qirf.Carrier.check
  rw [Finite.bind_run,shared_witness input]
  simp only
  rw [Finite.bind_run,shared_witness output]
  simp only
  decide_cbv

-- The policy compares complete module/text rows, not labels or width alone.
example : Qirf.Validity.sourcesUsedWithSources
    (artifact #[("other",original)]) rows = false := by decide_cbv
example : Qirf.Validity.sourcesUsedWithSources
    (artifact #[("labels","pub enum Tri { A, C, B }")]) rows = false := by decide_cbv
example : accepts (typed (artifact #[("other",original)])) = false := by decide_cbv
example : accepts (typed (artifact #[("",original)])) = false := by decide_cbv
example : accepts (Qirf.Validity.checkRootWithSources
    (artifact #[("",original)]) #[0] [("",original)]) = false := by decide_cbv
example : accepts (typed (artifact #[("labels","pub enum Tri { A, C, B }")])) = false :=
  by decide_cbv
-- Unrelated and helper-only dependencies are not nominal-origin references.
private def helper := "pub static fn width() -> Nat {1}"
example : Qirf.Validity.sourcesUsedWithSources
    (artifact #[("labels",original),("helper",helper)]) rows = false := by decide_cbv
example : accepts (typed (artifact #[("labels",original),("helper",helper)])) = false :=
  by
    have coverage : Qirf.Validity.sourcesUsedWithSources
        (artifact #[("labels",original),("helper",helper)])
        (Qirf.Carrier.sourceRows request.attached request.required) = false := by decide_cbv
    change ((typed (artifact #[("labels",original),("helper",helper)]) request).run 2000000).1.isOk = false
    exact typed_refuses (artifact #[("labels",original),("helper",helper)]) request
      (fun remaining => carrier_refuses (artifact #[("labels",original),("helper",helper)])
        #[0] request.attached request.required request.logical coverage remaining) 2000000
-- An exact row reference cannot launder a fabricated nominal member order.
private def reordered : Owner :=
  ⟨owner.port,[.enumeration ⟨"labels","Tri",original⟩ ["A","C","B"]]⟩
private def badInterface : Interface := ⟨[reordered],[reordered],.unitary⟩
example : accepts (typed data ⟨badInterface,badInterface,identity⟩) = false := by decide_cbv

#print axioms ordinary_refuses
#print axioms carrier_refuses
#print axioms typed_refuses
#print axioms Qirf.checkGraphReceipts_freshWithSources
#print axioms Qirf.Validity.checkRootWithSources_postcondition
#print axioms Qirf.Carrier.sourceRoot_result
end CarrierSourceCoverageExamples

#print axioms SourceTypes.nominal_original
#print axioms SourceTypes.check_original_declarations
#print axioms Protocol.Carrier.check_binding
#print axioms Protocol.ExecutionView.CheckedCarrier.check_binding
#print axioms Protocol.ExecutionView.CheckedCarrier.Binding.root_safe
#print axioms Protocol.NativeContext.run_carrier_binding

namespace SourceNaturalSyntaxExamples
open Semantics.SourceNatural
-- Existing Nat syntax/reference only. Callback names have no original helper
-- authority until separate source binding and generic obligations are checked.
-- Large values/depth examples below are metadata, not quantum cases.
def parsed (text : String) := SourceTypes.lex text >>= SourceTypes.NaturalSyntax.read


def n := Expr.number
example : parsed "2+3*2-6" = .ok (.sub (.add (n 2) (.mul (n 3) (n 2))) (n 6)) := by rfl
example : parsed "8-3-3" = .ok (.sub (.sub (n 8) (n 3)) (n 3)) := by rfl
example : parsed "(1+2)*2-4" = .ok (.sub (.mul (.add (n 1) (n 2)) (n 2)) (n 4)) := by rfl
example : parsed "previous[3]()" = .ok (.call ["previous"] [n 3]) := by rfl
example : parsed "helper::p[add[1,1](),(3-1)]()"
    = .ok (.call ["helper","p"] [.call ["add"] [n 1,n 1],.sub (n 3) (n 1)]) := by rfl
example : parsed "f()" = .ok (.call ["f"] []) := by rfl
example : parsed "f[]()" = .ok (.call ["f"] []) := by rfl
example : parsed "f[1,2]()+3" = .ok (.add (.call ["f"] [n 1,n 2]) (n 3)) := by rfl
example : parsed "std::classical::f[1]()" = .ok (.call ["std","classical","f"] [n 1]) := by rfl
example : parsed "n" = .ok (.name ["n"]) := by rfl
example : (SourceTypes.NaturalSyntax.decimal "170141183460469231731687303715884105727").toOption =
    some 170141183460469231731687303715884105727 := by decide +kernel
example : !(SourceTypes.NaturalSyntax.decimal "170141183460469231731687303715884105728").isOk := by decide +kernel
example : (["", "00", "02", "+1", "-1", "1 2", "1**2", "1+", "(1", "1)",
    "f[1,]()", "f(1)", "f[1]", "f[1]()()", "f[1)", "f::", "_", "a::basis[1]()"].all
    (fun text => !(parsed text).isOk)) := by decide +kernel
example : (parsed (String.intercalate "+" (List.replicate 128 "1"))).isOk := by decide +kernel
example : !(parsed (String.intercalate "+" (List.replicate 129 "1"))).isOk := by decide +kernel
example : (parsed (String.ofList (List.replicate 63 '(') ++ "1" ++
    String.ofList (List.replicate 63 ')'))).isOk := by decide +kernel
example : !(parsed (String.ofList (List.replicate 64 '(') ++ "1" ++
    String.ofList (List.replicate 64 ')'))).isOk := by decide +kernel

def emptyNames : Names := fun _ => none
def emptyCalls : Calls := fun _ _ => none
def mathematical (text : String) := (parsed text).toOption >>= evaluate 128 emptyNames emptyCalls
example : mathematical "2+3*2-6" = some 2 := by decide +kernel
example : mathematical "4294967295+1-4294967294" = some 2 := by decide +kernel
example : mathematical "1-2+3" = none := by decide +kernel
example : mathematical "previous[3]()" = none := by decide +kernel
example : Value emptyNames emptyCalls (.sub (.add (n 2) (.mul (n 3) (n 2))) (n 6)) 2 :=
  evaluate_value 128 emptyNames emptyCalls _ _ (by decide +kernel)
#print axioms evaluate_value

end SourceNaturalSyntaxExamples

namespace SourceNaturalAffineExamples
open QleisliKernel
open Semantics.SourceAffine
open SourceTypes

def value {α : Type} (action : Finite.WorkM α) := (action.run 10000000).1

def row (constant : Int) (coefficients : List Int) : Form := ⟨constant,coefficients⟩
def x := row 0 [1]
def y := row 0 [0,1]
def found (rows : List Form) : Except Finite.Error Bool :=
  match value (NaturalConstraints.check rows) with
  | .ok none => .ok false
  | .ok (some _) => .ok true
  | .error error => .error error

def observed (rows : List Form) : Option Bool := (found rows).toOption

-- Metadata and symbolic arithmetic only; no quantum matrix/case is generated.
example : value (NaturalAffine.add x (row 2 [3])) = .ok (row 2 [4]) := by rfl
example : value (NaturalAffine.sub x x) = .ok (row 0 [0]) := by rfl
example : value (NaturalAffine.multiply (row 2 [0]) x) = .ok (row 0 [2]) := by rfl
example : !(value (NaturalAffine.multiply x x)).isOk := by rfl
example : !(value (NaturalAffine.multiply x y)).isOk := by rfl
example : value (NaturalAffine.constant 0 4294967296) = .ok (row 4294967296 []) := by rfl
example : value (NaturalAffine.add (row 170141183460469231731687303715884105727 []) (row 1 [])) =
    .error .limit := by rfl
example : value (NaturalAffine.sub (row (-170141183460469231731687303715884105728) [])
    (row (-170141183460469231731687303715884105728) [])) = .error .limit := by rfl
example : !(value (NaturalAffine.multiply (row 0 (List.replicate 33 0)) x)).isOk := by rfl
example : !(value (NaturalAffine.parameter 0 0)).isOk := by rfl
example : value (NaturalAffine.parameter 2 1) = .ok y := by rfl
example : observed [] = some false := by decide +kernel
example : observed [row 1 []] = some true := by decide +kernel
example : observed [row (-1) []] = some false := by decide +kernel
example : observed [row 0 [-1],row 1 [-1],row 0 [1]] = some true := by decide +kernel
example : observed [row 0 [-1],row 1 [-1],row (-2) [1]] = some false := by decide +kernel
-- Rational relaxation deliberately supplies no integer-feasibility promise.
example : observed [row 0 [-1],row (-1) [2],row 1 [-2]] = some false := by decide +kernel
example : observed [row 0 [-1,1,0],row 0 [0,-1,1],row 0 [0,0,-1],row 1 [1,0,0]] =
    some true := by decide +kernel
example : observed [row 2 [-2],row 0 [2]] = some true := by decide +kernel
example : !(found [row 0 [],x]).isOk := by rfl
example : !(found [row 0 (List.replicate 33 0)]).isOk := by rfl
open QleisliKernel SourceTypes Semantics.SourceAffine
open NaturalPredicates

def result {α : Type} (action : Finite.WorkM α) := (action.run 10000000).1

def form (c : Int) (cs : List Int) : Form := ⟨c,cs⟩
def n := form 0 [1]
def number (c : Int) := form c [0]
def possible (a : Int) (op : Comparison) (b : Int) : Bool :=
  (result (do feasible (← comparison (form a []) op (form b [])))).toOption.getD false

def implied (guard : Comparison) (bound : Int) (op : Comparison) (other : Int) : Bool :=
  (result (do
    let context ← comparison n guard (number bound)
    implies context n op (number other))).isOk

-- All six exact predicates, with both polarities. These are scalar metadata.
example : [possible 0 .eq 0,possible 0 .ne 1,possible 0 .le 1,
  possible 0 .lt 1,possible 1 .ge 0,possible 1 .gt 0] = List.replicate 6 true := by decide +kernel
example : [possible 0 .eq 1,possible 1 .ne 1,possible 1 .le 0,
  possible 1 .lt 1,possible 0 .ge 1,possible 0 .gt 0] = List.replicate 6 false := by decide +kernel
example : implied .ge 1 .ge 1 := by decide +kernel
example : implied .gt 0 .ge 1 := by decide +kernel
example : !implied .ge 0 .ge 1 := by decide +kernel
example : !implied .ge 1 .ge 2 := by decide +kernel
example : implied .eq 2 .ne 1 := by decide +kernel
example : !implied .ne 1 .gt 1 := by decide +kernel
example : (result (do
  let nonnegative ← comparison n .ge (number 0)
  let distinct ← comparison n .ne (number 1)
  let positive ← comparison n .ge (number 1)
  let first ← conjunction nonnegative distinct
  let context ← conjunction first positive
  implies context n .ge (number 2))).isOk := by decide +kernel
example : (result (comparison (form (-170141183460469231731687303715884105728) [])
  .le (form 0 []))).isOk = false := by decide +kernel
example : ((comparison n .ge (number 1)).run 1).1.isOk = false := by decide +kernel

def helper (source : String) : Except String NaturalHeaders.Helper := do
  let [declaration] ← declarations source | throw "one declaration required"
  NaturalHeaders.read declaration

def shape (source : String) : Option (List String × Nat) :=
  (helper source).toOption.map fun h => (h.parameters,h.premises.length)

def validHelper : String :=
  "pub static fn previous[const n:Nat]() -> Nat requires n >= 1 {n-1}"
example : shape validHelper = some (["n"],1) := by decide +kernel
example : shape "static fn value() -> Nat {2}" = some ([],0) := by decide +kernel
example : shape "static fn value[]() -> Nat {2}" = some ([],0) := by decide +kernel
example : shape "static fn swap[const n:Nat,const m:Nat,]() -> Nat requires pair[n,m]() != pair[m,n](), n >= 0, {n+m}" =
  some (["n","m"],2) := by decide +kernel
example : shape "static fn test[const n:Nat]() -> Nat requires n == 1,n != 2,n < 3,n <= 4,n > 0,n >= 1 {n}" =
  some (["n"],6) := by decide +kernel
example : !(helper "static fn bad(q:Bit) -> Nat {1}").isOk := by decide +kernel
example : !(helper "static fn bad[const n:Basis]() -> Nat {1}").isOk := by decide +kernel
example : !(helper "static fn bad[const n:Nat,const n:Nat]() -> Nat {n}").isOk := by decide +kernel
example : !(helper "static fn bad() -> Bits<1> {1}").isOk := by decide +kernel
example : !(helper "static fn bad() -> Nat requires {1}").isOk := by decide +kernel
example : !(helper "static fn bad() -> Nat {00}").isOk := by decide +kernel
example : !(helper "fn bad() -> Nat {1}").isOk := by decide +kernel
example : !(declarations "static fn bad() -> Nat;").isOk := by decide +kernel
example : !(declarations "static fn bad() -> Nat {").isOk := by decide +kernel
-- Same original binding/category/visibility rules for both consumers.
def canonical (sources : Sources) (caller : String) (path : List String) :=
  (result (resolveReference sources caller path)).toOption.map fun r =>
    (r.moduleName,r.declaration.name,r.declaration.kind)
example : canonical #[ ("defs",validHelper),("exports","pub use defs::previous;"),
  ("main","use exports::previous;")] "main" ["previous"] =
  some ("defs","previous","static-fn") := by decide +kernel
example : canonical #[ ("defs","static fn hidden() -> Nat {1}"),
  ("main","use defs::hidden;")] "main" ["hidden"] = none := by decide +kernel
example : canonical #[ ("defs",validHelper),("private","use defs::previous;")]
  "main" ["private","::","previous"] = none := by decide +kernel
example : canonical #[ ("main",validHelper ++ " fn previous() -> Bit {0}")]
  "main" ["previous"] = none := by decide +kernel
end SourceNaturalAffineExamples


namespace OrdinaryValueKernelTests
open QleisliKernel.Semantics.OrdinaryValue

-- Exercise the public pure-kernel import without requiring the Mathlib bridge.
example : Represents [] [.unit] .unit .unit := .unit
example : Represents [] [.bits 0] (.bits []) (.bits []) := .bits [] [] .nil
example : ¬ Represents [] [.unit] (.bits []) (.bits []) := by
  intro represented
  cases represented
example : littleEndian [false,true] = 2 := rfl
example : Represents [] [.pair,.unit,.unit] (.pair .unit .unit) (.pair .unit .unit) :=
  Represents.copy (Represents.unit : Represents [] [.unit] .unit .unit)

end OrdinaryValueKernelTests


/-! Small reductions of the actual transport definitions. These are data and
framing checks; complete source/body acceptance is checked separately.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Tests.QmatchTransport
open Lean Protocol

private def port (bits : Nat) : Json := Json.mkObj
  [("token",.num 10),("wires",.arr #[]),("bits",.num bits)]

private def owner (bits : Nat) : Json := Json.mkObj
  [("port",port bits),("basis",.arr #[Json.mkObj [("tag",.str "unit")]])]

private def interface (bits : Nat) (effect : String := "unitary") : Json := Json.mkObj
  [("inputs",.arr #[owner bits]),("outputs",.arr #[owner bits]),("public_effect",.str effect)]

private def request (arms : List Json) (source : Json) (extras : List (String × Json) := [])
    (version : Nat := 4) : Json :=
  let position := Json.mkObj [("offset",.num 137),("start",.num 0),("count",.num 1)]
  let site := Json.mkObj [("attached",interface 0),("required",interface 0),
    ("position",position),("arms",.arr arms.toArray)]
  Json.mkObj ([("format",.str "qleisli.qmatch-request"),("version",.num version),
    ("profile",.str Qmatch.profile),("source",source),
    ("positions",.arr #[position]),("sites",.arr #[site])] ++ extras)

private def source : Json := Json.mkObj
  [("module",.str "same"),("function",.str "choose")]

private def legacySource : Json := Json.mkObj
  [("module",.str "same"),("function",.str "choose"),("offset",.num 137)]

private def arm (evidence : Nat) : Json := Json.mkObj
  [("evidence",.num evidence),("controlled",.num 2)]

-- Port storage is u8, independently of the smaller semantic physical bounds.
example : (Carrier.readInterface (interface 255)).isOk = true := by decide +kernel
example : (Carrier.readInterface (interface 256)).isOk = false := by decide +kernel
example : (Carrier.readInterface (interface 0 "observe")).isOk = true := by decide +kernel
example : (Carrier.readInterface (interface 0 "iso")).isOk = false := by decide +kernel

example : ((Qmatch.decode (request [arm 0] source)).run 1000).1.isOk = true := by decide +kernel
example : (((Qmatch.decode (request [arm 0] source)).run 1000).1.toOption.map fun decoded =>
    (decoded.source.moduleName, decoded.source.functionName,
      decoded.positions.map (fun position => (position.offset,position.start,position.count)),
      decoded.sites.map (fun site => (site.position.offset,site.position.start,site.position.count)))) =
    some ("same","choose",[(137,0,1)],[(137,0,1)]) := by rfl
example : ((Qmatch.decode (request [] source)).run 1000).1.isOk = false := by decide +kernel
example : ((Qmatch.decode (request [arm 4294967296] source)).run 1000).1.isOk = false := by decide +kernel
example : ((Qmatch.decode (request [arm 0] source [("accepted",.bool true)])).run 1000).1.isOk = false := by decide +kernel
example : ((Qmatch.decode (request [arm 0] legacySource)).run 1000).1.isOk = false := by decide +kernel

-- Even a current-shaped request cannot select the retired v3 contract.
example : ((Qmatch.decode (request [arm 0] source [] 3)).run 1000).1.isOk = false := by decide +kernel

-- The retired single-site wire shape cannot regain acceptance through a fallback.
private def legacyRequest : Json := Json.mkObj
  [("format",.str "qleisli.qmatch-request"),("version",.num 2),
    ("profile",.str "finite-source-qmatch-named-v2"),
    ("attached",interface 0),("required",interface 0),
    ("source",legacySource),("arms",.arr #[arm 0])]
example : ((Qmatch.decode legacyRequest).run 1000).1.isOk = false := by decide +kernel

private def framedInput (scope : ExecutionView.Packet.Scope) : ExecutionView.Packet.Input :=
  ⟨.e2026,scope,ByteArray.empty,ByteArray.empty,ByteArray.empty,[]⟩

example : (ExecutionView.CheckedQmatch.input (framedInput .inspection)).run 1000 =
    (.error .packet,1000) := rfl
example : (ExecutionView.CheckedQmatch.input (framedInput .caller)).run 1000 =
    (.error .packet,1000) := rfl

-- An unframed view is refused before source checking, not accepted as a receipt.
example : (ExecutionView.CheckedQmatch.check ByteArray.empty ByteArray.empty).run 1000 =
    (.error .invalidView,1000) := rfl

#print axioms Protocol.Qirf.readAll_original
#print axioms Qmatch.check_binding
#print axioms ExecutionView.CheckedQmatch.check_binding
#print axioms ExecutionView.CheckedQmatch.Binding.root_safe
#print axioms ExecutionView.CheckedQmatch.run_binding
end QleisliKernel.Tests.QmatchTransport

namespace QleisliKernel.Tests.StructuralComputedTransport
open Qirf SourceTypes SourceRuntimeContext Protocol.ExecutionView
open StructuralComputed

private def source := "#![no_implicit_prelude]\n" ++
  "classical fn both((a,b):(Bit,Bit))->Bit{a and b}\n" ++
  "pub unitary fn route(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>" ++
  "{with_computed(q,both){|flag|phase[1,1](flag)}}"

private def stepJson := "{\"controls\":[{\"index\":0,\"when_one\":true},{\"index\":1,\"when_one\":true}]," ++
  "\"action\":{\"tag\":\"monomial\",\"indices\":[2],\"permutation\":[1,0],\"phases\":[0,0]}}"

private def text := "{\"tag\":\"structural_compute\",\"source\":10,\"source_out\":12,\"scratch\":4," ++
  "\"forward\":[" ++ stepJson ++ "],\"inverse\":[" ++ stepJson ++ "]," ++
  "\"uses\":[{\"tag\":\"protected_gate\",\"bit\":{\"region\":\"ancilla\",\"index\":0},\"gate\":\"z\"}]}"

private def steps : List Semantics.Finite.Step :=
  [⟨[⟨0,true⟩,⟨1,true⟩],.monomial [2] [1,0] [0,0]⟩]
private def packet : StructuralComputedRaw.Packet := ⟨10,12,4,steps,steps,[.protectedGate ⟨.ancilla,0⟩ .z]⟩
private def entryPort : Semantics.Raw.Port := ⟨10,[8,2],2⟩
private def exitPort : Semantics.Raw.Port := ⟨12,[8,2],2⟩

private def probe (body : String) (candidate : StructuralComputedRaw.Packet)
    (input output : Semantics.Raw.Port) : Gate.CheckM Unit := do
  let source ← Gate.native (SourceRuntimeTrace.read #[("main",source)] "main" "route")
  let [Event.computed event _] := source.events | throw .packet
  let original ← Gate.native (StructuralXorPredicate.read event)
  let history : RuntimeStructuralAction.SourceState := ⟨[⟨event.input,entryPort⟩],[event.input],event.nextOrdinal⟩
  let raw : Raw.State := {live := [entryPort],seenTokens := [10],seenWires := [8,2],frame := [2,8]}
  let candidate ← Gate.lift ((encode (view candidate input output)).mapError fun _ => .encoding)
  let _ ← check original history {quantum := raw} body.toUTF8 candidate
  return ()

private def failure (body : String) (candidate : StructuralComputedRaw.Packet) (input output : Semantics.Raw.Port) :
    Option Gate.Error :=
  match ((probe body candidate input output).run exactWorkLimit).1 with
  | .ok _ => none
  | .error error => some error

#guard (decode text.toUTF8).toOption == some packet
#guard failure text packet entryPort exitPort == none
#guard failure text {packet with inverse := []} entryPort exitPort == some .decodedView
#guard failure text packet {entryPort with wires := [2,8]} exitPort == some .decodedView
#guard failure text packet entryPort {exitPort with token := 13} == some .decodedView
#guard failure (text.replace "structural_compute" "compute_use_uncompute") packet entryPort exitPort == some .packet
#guard failure (text.replace "\"scratch\":4" "\"scratch\":4,\"function\":[0,0,0,1]") packet entryPort exitPort == some .packet
#guard failure (text.replace "\"scratch\":4" "\"scratch\":4294967296") packet entryPort exitPort == some .packet
#guard failure (text.replace "\"scratch\":4" "\"scratch\":6,\"scratch\":4") packet entryPort exitPort == some .packet
#guard failure (text.replace "\"phases\":[0,0]" "\"phases\":[4,4]") packet entryPort exitPort == some (.native .equation)

end QleisliKernel.Tests.StructuralComputedTransport

namespace QleisliKernel.Tests.WorkspaceTarget
open Protocol.ExecutionView CheckedQmatchV5 Target.CanonicalOpenQasmPlacement

private def fixtureDigit (byte : UInt8) : UInt8 := if byte ≤ 57 then byte-48 else byte-87

private def sourcePacket (fixture : String) : ByteArray :=
  let digits := fixture.toUTF8.data.filter (· != 10)
  ⟨(List.range (digits.size/2)).toArray.map fun i =>
    (16 : UInt8)*fixtureDigit digits[2*i]! + fixtureDigit digits[2*i+1]!⟩

private def placement (packet : ByteArray) (text : String) (plans : List WorkspaceAlignment) :
    Gate.CheckM (List (Nat × Nat) × List Nat) := do
  let ⟨_,original⟩ ← CheckedQmatchV5.run packet
  let target ← Gate.native (Target.CanonicalOpenQasmResources.check text.toUTF8 3)
  let checked ← Gate.native (original.checkPlacement target (fun _ _ => false) [1] [] plans [])
  return (checked.segments.map (fun (segment : Segment _) => (segment.start,segment.length)),target.circuit.measurements)

private def plans : List WorkspaceAlignment :=
  [⟨[.original,.original],1,some 1⟩,⟨[.original,.original,.optimized 3 1],1,none⟩]

private def legacyFixturePacket : ByteArray :=
  sourcePacket (String.join [
    "514c5633ea07000001000000830c0000300e00000000000000000000514c563157060000200600007b2265766964656e",
    "6365223a5b5d2c22666f726d6174223a22716c6569736c692e66696e6974652d6972222c2270726f66696c65223a2266",
    "696e6974652d6d65616e696e672d7631222c2270726f6772616d73223a5b7b22636c6173736963616c5f696e70757473",
    "223a5b5d2c22636c6173736963616c5f6f757470757473223a5b312c305d2c226465636c617265645f65666665637422",
    "3a226f627365727665222c226f7065726174696f6e73223a5b7b226f7574707574223a302c22746167223a227061636b",
    "5f756e6974227d2c7b22696e707574223a302c226f7574707574223a312c226f75747075745f7769726573223a5b305d",
    "2c227461626c65223a5b305d2c22746167223a226c6966745f6261736973227d2c7b22616e63696c6c615f7769726573",
    "223a5b315d2c2266756e6374696f6e223a5b302c305d2c226c6f676963616c5f7374657073223a5b7b22616374696f6e",
    "223a7b22746167223a22686164616d617264222c22746172676574223a307d2c22636f6e74726f6c73223a5b5d7d5d2c",
    "22736f75726365223a312c22736f757263655f6f7574223a322c22746167223a226365727469666965645f636f6d7075",
    "7465222c227573655f7374657073223a5b7b22616374696f6e223a7b22746167223a22686164616d617264222c227461",
    "72676574223a307d2c22636f6e74726f6c73223a5b5d7d5d7d2c7b226f7574707574223a332c22746167223a22706163",
    "6b5f756e6974227d2c7b22696e707574223a332c226f7574707574223a342c226f75747075745f7769726573223a5b32",
    "5d2c227461626c65223a5b305d2c22746167223a226c6966745f6261736973227d2c7b2267617465223a2268222c2269",
    "6e707574223a342c226f7574707574223a352c22746167223a2267617465227d2c7b22696e707574223a352c226f7574",
    "707574223a362c227374657073223a5b7b22616374696f6e223a7b22696e6469636573223a5b305d2c227065726d7574",
    "6174696f6e223a5b302c315d2c22706861736573223a5b302c345d2c22746167223a226d6f6e6f6d69616c227d2c2263",
    "6f6e74726f6c73223a5b5d7d5d2c22746167223a226170706c795f756e6974617279227d2c7b2267617465223a226822",
    "2c22696e707574223a362c226f7574707574223a372c22746167223a2267617465227d2c7b226c656674223a322c226f",
    "7574707574223a382c227269676874223a372c22746167223a226a6f696e227d2c7b22696e707574223a382c226f7574",
    "707574223a392c227374657073223a5b7b22616374696f6e223a7b22746167223a22686164616d617264222c22746172",
    "676574223a307d2c22636f6e74726f6c73223a5b5d7d5d2c22746167223a226170706c795f756e6974617279227d2c7b",
    "22696e707574223a392c226c656674223a31302c226c6566745f62697473223a312c227269676874223a31312c227461",
    "67223a2273706c6974227d2c7b22696e707574223a31302c226f7574707574223a302c22746167223a226d6561737572",
    "655f7a227d2c7b22696e707574223a31312c226f7574707574223a312c22746167223a226d6561737572655f7a227d5d",
    "2c227175616e74756d5f696e70757473223a5b5d2c227175616e74756d5f6f757470757473223a5b5d7d5d2c22726f6f",
    "74223a302c22726f6f745f696e74657266616365223a6e756c6c2c22736f7572636573223a5b7b2270617468223a226d",
    "61696e222c2274657874223a2223215b6e6f5f696d706c696369745f7072656c7564655d5c753030306169736f6d6574",
    "727920666e207a65726f28292d3e513c4269743e7b626173697320756e697428282929206173205f207b307d7d5c7530",
    "3030616f62736572766520666e206d61696e28292d3e284269742c426974297b5c7530303061202020206c657420713d",
    "636c65616e287a65726f28292c68297b7c646174612c736372617463687c28682864617461292c73637261746368297d",
    "3b5c7530303061202020206c65742028712c64293d646972747928712c682870686173655b312c315d2868287a65726f",
    "28292929292c68297b7c646174612c736372617463687c28682864617461292c73637261746368297d3b5c7530303061",
    "202020206c657420613d6d6561737572655f7a2871293b206c657420623d6d6561737572655f7a2864293b2028622c61",
    "295c75303030617d5c7530303061227d5d2c2276657273696f6e223a327d0a7b22626f64696573223a5b5d2c22627261",
    "6e63686573223a5b5d2c2263616c6c73223a5b7b22626f6479223a7b22626f64696573223a5b5d2c226272616e636865",
    "73223a5b5d2c2263616c6c73223a5b5d2c22706f736974696f6e73223a5b7b22636f756e74223a312c226f6666736574",
    "223a35372c227374617274223a307d2c7b22636f756e74223a312c226f6666736574223a35312c227374617274223a31",
    "7d5d2c227265666572656e636573223a5b5d2c227369746573223a5b5d7d2c22706f736974696f6e223a7b22636f756e",
    "74223a322c226f6666736574223a3132322c227374617274223a307d7d2c7b22626f6479223a7b22626f64696573223a",
    "5b5d2c226272616e63686573223a5b5d2c2263616c6c73223a5b5d2c22706f736974696f6e73223a5b7b22636f756e74",
    "223a312c226f6666736574223a35372c227374617274223a307d2c7b22636f756e74223a312c226f6666736574223a35",
    "312c227374617274223a317d5d2c227265666572656e636573223a5b5d2c227369746573223a5b5d7d2c22706f736974",
    "696f6e223a7b22636f756e74223a322c226f6666736574223a3230332c227374617274223a337d7d5d2c22666f726d61",
    "74223a22716c6569736c692e716d617463682d72657175657374222c22706f736974696f6e73223a5b7b22636f756e74",
    "223a322c226f6666736574223a3132322c227374617274223a307d2c7b22636f756e74223a312c226f6666736574223a",
    "3131362c227374617274223a327d2c7b22636f756e74223a322c226f6666736574223a3230332c227374617274223a33",
    "7d2c7b22636f756e74223a312c226f6666736574223a3230312c227374617274223a357d2c7b22636f756e74223a312c",
    "226f6666736574223a3139302c227374617274223a367d2c7b22636f756e74223a312c226f6666736574223a3138382c",
    "227374617274223a377d2c7b22636f756e74223a332c226f6666736574223a3138302c227374617274223a387d2c7b22",
    "636f756e74223a312c226f6666736574223a3236302c227374617274223a31317d2c7b22636f756e74223a312c226f66",
    "66736574223a3238302c227374617274223a31327d5d2c2270726f66696c65223a2266696e6974652d736f757263652d",
    "62617369732d636f6e746578742d7635222c227265666572656e636573223a5b5d2c2272756e74696d65223a7b226465",
    "636c61726174696f6e223a226d61696e222c22666f726d6174223a22716c6569736c692e72756e74696d652d726f6f74",
    "2d72657175657374222c22696e7075745f726f7773223a5b5b5d5d2c22696e7075745f73746f72616765223a5b5d2c22",
    "6d6f64756c65223a226d61696e222c22706172616d6574657273223a5b5d2c2270726f66696c65223a2266696e697465",
    "2d72756e74696d652d726f6f742d7632222c227075626c69635f656666656374223a226f627365727665222c22726573",
    "756c74223a5b7b2261746f6d223a7b22746167223a2270616972227d2c22746167223a2266696e697465227d2c7b2261",
    "746f6d223a7b22746167223a22626974227d2c22746167223a2266696e697465227d2c7b2261746f6d223a7b22746167",
    "223a22626974227d2c22746167223a2266696e697465227d5d2c2273656c656374696f6e223a2270726f6a656374222c",
    "227374617469635f6261736573223a5b5d2c227374617469635f6e61747572616c73223a5b5d2c2273746f7261676522",
    "3a5b7b226261736973223a5b7b22746167223a2270616972227d2c7b22746167223a22626974227d2c7b22746167223a",
    "22626974227d5d2c2273746f72616765223a7b226669727374223a7b226964223a312c22746167223a22626974227d2c",
    "227365636f6e64223a7b226964223a302c22746167223a22626974227d2c22746167223a2270616972227d2c22746167",
    "223a226f7264696e617279227d5d2c2276657273696f6e223a327d2c227369746573223a5b5d2c22736f75726365223a",
    "7b2266756e6374696f6e223a226d61696e222c226d6f64756c65223a226d61696e222c227374617469635f6261736573",
    "223a5b5d2c227374617469635f6e61747572616c73223a5b5d2c227374617469635f6f7065726174696f6e73223a5b5d",
    "7d2c2276657273696f6e223a357d0a514456310505000000041f00000066696e6974652d736f757263652d716d617463",
    "682d636f6e746578742d76350509000000040c00000066696e6974652d67726170680300000000000000000005010000",
    "0005030000000406000000736f7572636504040000006d61696e042e01000023215b6e6f5f696d706c696369745f7072",
    "656c7564655d0a69736f6d6574727920666e207a65726f28292d3e513c4269743e7b626173697320756e697428282929",
    "206173205f207b307d7d0a6f62736572766520666e206d61696e28292d3e284269742c426974297b0a202020206c6574",
    "20713d636c65616e287a65726f28292c68297b7c646174612c736372617463687c28682864617461292c736372617463",
    "68297d3b0a202020206c65742028712c64293d646972747928712c682870686173655b312c315d2868287a65726f2829",
    "2929292c68297b7c646174612c736372617463687c28682864617461292c73637261746368297d3b0a202020206c6574",
    "20613d6d6561737572655f7a2871293b206c657420623d6d6561737572655f7a2864293b2028622c61290a7d0a050100",
    "00000507000000040700000070726f6772616d05000000000500000000050d000000050200000004090000007061636b",
    "2d756e69740300000000000000000505000000040a0000006c6966742d62617369730300000000000000000301000000",
    "000000000501000000030000000000000000050100000003000000000000000005070000000411000000636572746966",
    "6965642d636f6d7075746503010000000000000003020000000000000005010000000301000000000000000502000000",
    "030000000000000000030000000000000000050100000005030000000404000000737465700500000000050200000004",
    "08000000686164616d617264030000000000000000050100000005030000000404000000737465700500000000050200",
    "00000408000000686164616d617264030000000000000000050200000004090000007061636b2d756e69740303000000",
    "000000000505000000040a0000006c6966742d6261736973030300000000000000030400000000000000050100000003",
    "020000000000000005010000000300000000000000000504000000040400000067617465030000000000000000030400",
    "0000000000000305000000000000000504000000040d0000006170706c792d756e697461727903050000000000000003",
    "0600000000000000050100000005030000000404000000737465700500000000050400000004080000006d6f6e6f6d69",
    "616c05010000000300000000000000000502000000030000000000000000030100000000000000050200000003000000",
    "000000000003040000000000000005040000000404000000676174650300000000000000000306000000000000000307",
    "00000000000000050400000004040000006a6f696e030200000000000000030700000000000000030800000000000000",
    "0504000000040d0000006170706c792d756e697461727903080000000000000003090000000000000005010000000503",
    "000000040400000073746570050000000005020000000408000000686164616d61726403000000000000000005050000",
    "00040500000073706c6974030900000000000000030a00000000000000030b0000000000000003010000000000000005",
    "0300000004070000006d656173757265030a00000000000000030000000000000000050300000004070000006d656173",
    "757265030b00000000000000030100000000000000050000000005020000000301000000000000000300000000000000",
    "0003020000000000000005000000000507000000040700000070726f6772616d05000000000500000000050d00000005",
    "0200000004090000007061636b2d756e69740300000000000000000505000000040a0000006c6966742d626173697303",
    "000000000000000003010000000000000005010000000300000000000000000501000000030000000000000000050700",
    "000004110000006365727469666965642d636f6d70757465030100000000000000030200000000000000050100000003",
    "010000000000000005020000000300000000000000000300000000000000000501000000050300000004040000007374",
    "6570050000000005020000000408000000686164616d6172640300000000000000000501000000050300000004040000",
    "0073746570050000000005020000000408000000686164616d6172640300000000000000000502000000040900000070",
    "61636b2d756e69740303000000000000000505000000040a0000006c6966742d62617369730303000000000000000304",
    "000000000000000501000000030200000000000000050100000003000000000000000005040000000404000000676174",
    "650300000000000000000304000000000000000305000000000000000504000000040d0000006170706c792d756e6974",
    "617279030500000000000000030600000000000000050100000005030000000404000000737465700500000000050400",
    "000004080000006d6f6e6f6d69616c050100000003000000000000000005020000000300000000000000000301000000",
    "000000000502000000030000000000000000030400000000000000050400000004040000006761746503000000000000",
    "0000030600000000000000030700000000000000050400000004040000006a6f696e0302000000000000000307000000",
    "000000000308000000000000000504000000040d0000006170706c792d756e6974617279030800000000000000030900",
    "00000000000005010000000503000000040400000073746570050000000005020000000408000000686164616d617264",
    "0300000000000000000505000000040500000073706c6974030900000000000000030a00000000000000030b00000000",
    "000000030100000000000000050300000004070000006d656173757265030a0000000000000003000000000000000005",
    "0300000004070000006d656173757265030b000000000000000301000000000000000500000000050200000003010000",
    "000000000003000000000000000003020000000000000003020000000000000005000000000506000000040f00000073",
    "6f757263652d66756e6374696f6e04040000006d61696e04040000006d61696e05000000000500000000050000000005",
    "0c000000040e000000736f757263652d72756e74696d65040700000070726f6a65637404040000006d61696e04040000",
    "006d61696e05000000000500000000050000000005000000000501000000050000000005030000000502000000040600",
    "000066696e69746505010000000404000000706169720502000000040600000066696e69746505010000000403000000",
    "6269740502000000040600000066696e697465050100000004030000006269740501000000050300000004080000006f",
    "7264696e6172790503000000050100000004040000007061697205010000000403000000626974050100000004030000",
    "006269740503000000040400000070616972050200000004030000006269740301000000000000000502000000040300",
    "00006269740300000000000000000302000000000000000507000000040e000000736f757263652d636f6e7465787405",
    "090000000504000000040f000000736f757263652d696e74657276616c037a0000000000000003000000000000000003",
    "02000000000000000504000000040f000000736f757263652d696e74657276616c037400000000000000030200000000",
    "0000000301000000000000000504000000040f000000736f757263652d696e74657276616c03cb000000000000000303",
    "000000000000000302000000000000000504000000040f000000736f757263652d696e74657276616c03c90000000000",
    "00000305000000000000000301000000000000000504000000040f000000736f757263652d696e74657276616c03be00",
    "0000000000000306000000000000000301000000000000000504000000040f000000736f757263652d696e7465727661",
    "6c03bc000000000000000307000000000000000301000000000000000504000000040f000000736f757263652d696e74",
    "657276616c03b4000000000000000308000000000000000303000000000000000504000000040f000000736f75726365",
    "2d696e74657276616c030401000000000000030b000000000000000301000000000000000504000000040f000000736f",
    "757263652d696e74657276616c031801000000000000030c000000000000000301000000000000000500000000050200",
    "00000503000000040b000000736f757263652d63616c6c0504000000040f000000736f757263652d696e74657276616c",
    "037a000000000000000300000000000000000302000000000000000507000000040e000000736f757263652d636f6e74",
    "65787405020000000504000000040f000000736f757263652d696e74657276616c033900000000000000030000000000",
    "0000000301000000000000000504000000040f000000736f757263652d696e74657276616c0333000000000000000301",
    "00000000000000030100000000000000050000000005000000000500000000050000000005000000000503000000040b",
    "000000736f757263652d63616c6c0504000000040f000000736f757263652d696e74657276616c03cb00000000000000",
    "0303000000000000000302000000000000000507000000040e000000736f757263652d636f6e74657874050200000005",
    "04000000040f000000736f757263652d696e74657276616c033900000000000000030000000000000000030100000000",
    "0000000504000000040f000000736f757263652d696e74657276616c0333000000000000000301000000000000000301",
    "0000000000000005000000000500000000050000000005000000000500000000050000000005000000000500000000"])

private def emitted : String := "OPENQASM 3.0;\ninclude \"stdgates.inc\";\nqubit[3] q;\nbit[2] c;\nreset q;\nh q[0];\nx q[2];\nh q[0];\nc[0] = measure q[2];\nc[1] = measure q[0];\n"


private def encodeNaturals (values : List Nat) : ByteArray :=
  ⟨(values.flatMap fun value =>
    (List.range 4).map fun i => UInt8.ofNat (value / 256^i % 256)).toArray⟩

-- Keep the original artifact, request and literal typed fields. The new header
-- names the exact QLV1 artifact and request fields with independent digests.
-- The last field is the literal DAG for one program with no evidence entries.
private def fixturePacket : ByteArray :=
  let old := legacyFixturePacket
  let originalEnd := 28 + Packet.u32 old 12
  let oldTagEnd := originalEnd + 14 + Packet.u32 old (originalEnd + 10)
  let original := old.extract 28 originalEnd
  let graph := sourcePacket (String.join [
    "514456310508000000042b00000066696e6974652d736f757263652d716d617463682d636f6e746578742d76352d6576",
    "6964656e63652d7632044000000031393932386232656233623730663238313862343736656436636639366562316536",
    "363765346631623963383538313131343066303138323832633536613362044000000034666533326463336634363432",
    "313135616435303839643861613563646466303063336130373036316339363135396166376433313164636566623430",
    "313663"]) ++ old.extract oldTagEnd old.size ++
    sourcePacket "0503000000041800000061727469666163742d65766964656e63652d6461672d7631050100000005000000000500000000"
  "QLV3".toUTF8 ++ encodeNaturals [2026,1,original.size,graph.size,0,0] ++ original ++ graph

private def placementBytes (source target plan : ByteArray) : ByteArray :=
  "QTP1".toUTF8 ++ encodeNaturals [source.size,target.size,plan.size] ++ source ++ target ++ plan

private def placementPlan : ByteArray :=
  encodeNaturals [
    3, -- capacity
    0, -- routing edges
    1,1, -- reserved wire 1
    0, -- synthesis wires
    2, -- workspace intervals
    2,0,0,1,1, -- two original operations, one emitted gate, wire 1
    3,0,0,4,3,1,0,1,12, -- two originals, an optimized span, one gate, no scratch
    0 -- suffix
  ]

private def checkPacket (bytes : ByteArray) (work : Nat := exactWorkLimit) :
    Except Gate.Error (List (Nat × Nat) × List Nat) :=
  ((do
    let result ← PlacementPacket.check bytes
    return (result.placement.segments.map (fun segment => (segment.start,segment.length)),
      result.target.circuit.measurements) : Gate.CheckM _).run work).1

private def actualPacket := placementBytes fixturePacket emitted.toUTF8 placementPlan

#guard ((placement fixturePacket emitted plans).run exactWorkLimit).1.toOption == some ([(2,1),(8,3)],[2,0])
#guard ((placement fixturePacket emitted (plans.take 1)).run exactWorkLimit).1.toOption.isNone
#guard ((placement fixturePacket (emitted.replace "x q[2]" "y q[2]") plans).run exactWorkLimit).1.toOption.isNone
#guard match ((CheckedQmatchV5.run legacyFixturePacket).run exactWorkLimit).1 with
  | .error (.sourceEvidenceIdentity _) => true
  | _ => false

#guard (checkPacket actualPacket).toOption == some ([(2,1),(8,3)],[2,0])
#guard (checkPacket (actualPacket.push 0)).toOption.isNone
#guard (checkPacket (placementBytes fixturePacket emitted.toUTF8 (placementPlan.push 0))).toOption.isNone
#guard (checkPacket (placementBytes fixturePacket
  (emitted.replace "x q[2]" "y q[2]").toUTF8 placementPlan)).toOption.isNone
#guard (checkPacket (placementBytes fixturePacket
  (emitted.replace "x q[2]" "cx q[2]").toUTF8 placementPlan)).toOption.isNone
#guard (checkPacket (placementBytes (fixturePacket.set! 4 0) emitted.toUTF8 placementPlan)).toOption.isNone
#guard match checkPacket actualPacket 100000 with
  | .error (.native (.arithmetic (.workLimit _))) => true
  | _ => false

-- Use the same packet and dispatcher as the native resource report. Derive the
-- budget from the successful run so the boundary follows the cost model.
#guard
  let mode := Protocol.NativeContext.Mode.openQasmPlacement
  let check := Protocol.NativeContext.run mode Protocol.productVersion actualPacket
  let (result, remaining) := check.run mode.workLimit
  let consumed := mode.workLimit - remaining
  match result, (check.run consumed).1, (check.run (consumed - 1)).1 with
  | .ok _, .ok _, .error (.native (.arithmetic (.workLimit _))) =>
    ((CheckedQmatchV5.runWith .shared fixturePacket).run (consumed - 1)).1.isOk
  | _, _, _ => false

end QleisliKernel.Tests.WorkspaceTarget

namespace QleisliKernel.Tests.InlineBodyTransport
open Lean Finite

private def position (offset : Nat) : Json :=
  Json.mkObj [("offset",.num (JsonNumber.fromNat offset)),("start",.num 0),("count",.num 1)]

private def contextFields (positions sites : Array Json) : List (String × Json) :=
  [("positions",.arr positions),("sites",.arr sites),("calls",.arr #[]),("branches",.arr #[]),
    ("bodies",.arr #[]),("references",.arr #[])]

private def inlineSlot (offset index localOffset : Nat) : Json :=
  Json.mkObj [("position",position offset),("arm_index",.num (JsonNumber.fromNat index)),
    ("body",Json.mkObj (contextFields #[position localOffset] #[]))]

private def packet (slots : Option (Array Json)) (leading : List (String × Json) := []) : Json :=
  let interface := Json.mkObj [("inputs",.arr #[]),("outputs",.arr #[]),("public_effect",.str "unitary")]
  let evidence := Json.mkObj [("implementation",.num 1),("controlled",.num 2)]
  let site := Json.mkObj [("attached",interface),("required",interface),("position",position 20),
    ("arms",.arr #[evidence,evidence])]
  Json.mkObj (leading ++ contextFields #[position 20] #[site] ++
    slots.toList.map (fun entries => ("inline_bodies",.arr entries)))

private def recd (name : String) (values : List Protocol.ExecutionView.Value) : Protocol.ExecutionView.Value :=
  .array (.text name :: values)

private def expected : Protocol.ExecutionView.Value :=
  let interval := fun offset => recd "source-interval" [.natural offset,.natural 0,.natural 1]
  let arm := recd "qmatch-arm" [.natural 1,.natural 2]
  let intf := recd "carrier-interface" [.array [],.array [],.natural 0]
  let site := recd "qmatch-site" [intf,intf,interval 20,.array [arm,arm]]
  let slot := fun index offset => recd "source-inline-arm" [interval 20,.natural index,
    recd "source-context" [.array [interval offset],.array [],.array [],.array [],.array [],.array []]]
  recd "source-context" [.array [interval 20],.array [site],.array [],.array [],.array [],.array [],
    .array [slot 0 41,slot 1 63]]

private def read (slots : Array Json) := ((Protocol.QmatchV5.inspectContext (packet (some slots))).run 1000000).1

#guard match read #[inlineSlot 20 0 41,inlineSlot 20 1 63] with
  | .error _ => false
  | .ok recovered =>
    (recovered.inlineBodies.map fun (parent,index,body) => (parent.offset,index,body.positions.map (·.offset))) ==
      [(20,0,[41]),(20,1,[63])] &&
    match ((Protocol.ExecutionView.QmatchV5.context 129 recovered).run 1000000).1 with
    | .error _ => false
    | .ok view => (Protocol.ExecutionView.encode view).toOption.map (·.data) ==
        (Protocol.ExecutionView.encode expected).toOption.map (·.data)

#guard [#[],#[inlineSlot 20 1 63,inlineSlot 20 0 41],#[inlineSlot 20 0 41,inlineSlot 20 0 63],
    #[inlineSlot 20 2 41],#[inlineSlot 21 1 41]].all fun slots => (read slots).toOption.isNone

private def nativePreparation (slots : Option (Array Json)) : WorkM Protocol.QmatchV5.Request := do
  let runtime ← lift ((Protocol.FiniteCodec.parseWithDepth ("{\"format\":\"qleisli.runtime-root-request\",\"version\":2," ++
    "\"profile\":\"finite-runtime-root-v2\",\"selection\":\"internal\",\"module\":\"m\",\"declaration\":\"f\"," ++
    "\"static_bases\":[],\"static_naturals\":[],\"parameters\":[],\"input_storage\":[],\"input_rows\":[[]]," ++
    "\"result\":[{\"tag\":\"finite\",\"atom\":{\"tag\":\"unit\"}}]," ++
    "\"storage\":[{\"tag\":\"ordinary\",\"basis\":[{\"tag\":\"unit\"}],\"storage\":{\"tag\":\"unit\"}}]," ++
    "\"public_effect\":\"unitary\"}") 128).mapError fun _ => .invalid)
  let source := Json.mkObj [("module",.str "m"),("function",.str "f"),("static_bases",.arr #[]),
    ("static_naturals",.arr #[]),("static_operations",.arr #[])]
  Protocol.QmatchV5.decode (packet slots [("format",.str "qleisli.qmatch-request"),("version",.num 5),
    ("profile",.str Protocol.QmatchV5.profile),("source",source),("runtime",runtime)])

#guard ((nativePreparation none).run 1000000).1.isOk
#guard ((nativePreparation (some #[inlineSlot 20 1 63])).run 1000000).1.isOk

end QleisliKernel.Tests.InlineBodyTransport

namespace QleisliKernel.Tests.HierarchyControlLeafWork

open QleisliKernel.Hierarchical

private def one : Artifact.Side := ⟨#[⟨0,#[.bit],#[0]⟩],#[]⟩

private def program : ByteArray :=
  let identity := r#"
    {"format":"qleisli.finite-ir","version":1,"profile":"finite-v0","sources":[],"evidence":[],"root":0,
     "root_interface":{"input":{"tag":"bit"},"output":{"tag":"bit"}},"programs":[{
       "quantum_inputs":[{"token":0,"wires":[0],"shape":{"bits":1}}],"classical_inputs":[],
       "operations":[],"quantum_outputs":[0],"classical_outputs":[],"declared_effect":"unitary"}]}
  "#
  ByteArray.mk (Array.replicate (128 * 1024) 32) ++ identity.toUTF8

private def hierarchy (occurrences : Nat) : Artifact.Artifact :=
  ⟨#[⟨⟨one,one⟩,.unitary,.leaf program⟩,
    ⟨⟨one,one⟩,.unitary,.sequence (Array.replicate occurrences 0)⟩],#[],#[],#[],⟨1,0⟩⟩

private def control (occurrences : Nat) : Except QleisliKernel.Finite.Error Semantics.Exact.Matrix :=
  ((Protocol.HierarchicalFinite.checkControl (hierarchy occurrences) ⟨1,#[#[.bit]],#[true]⟩).run
    (2 * program.size)).1

#guard (hierarchy 128).definitions.all (NodeTyping.conditions (hierarchy 128))
#guard (control 1).isOk
#guard match control 128 with | .error (.arithmetic (.workLimit _)) => true | _ => false

end QleisliKernel.Tests.HierarchyControlLeafWork

namespace QleisliKernel.Tests.QirfGraphLimits

open QleisliKernel.Protocol

private def program (operation : String) : String :=
  r#"{"classical_inputs":[],"classical_outputs":[],"declared_effect":"unitary","operations":["# ++
  operation ++ r#"],"quantum_inputs":[{"token":0,"wires":[0],"shape":{"bits":1}}],"quantum_outputs":[1]}"#

private def call (evidence : Nat) : String :=
  program (r#"{"tag":"apply_unitary","input":0,"output":1,"steps":[{"controls":[],"action":"# ++
    r#"{"tag":"contract","indices":[0],"evidence":"# ++ toString evidence ++ r#","adjoint":false}}]}"#)

/-- Each row's literal specification is the same one-qubit T gate. The chain
exercises combined program/evidence depth without expanding the execution. -/
private def artifact (count : Nat) (cycle : Bool := false) (root : Nat := 0) : ByteArray :=
  let leaf := program r#"{"tag":"gate","gate":"t","input":0,"output":1}"#
  let programs := [call (count - 1),leaf] ++ (List.range (count - 1)).map call
  let entries := (List.range count).map fun index =>
    r#"{"tag":"circuit","signature":{"tag":"bit"},"implementation":"# ++
      toString (if cycle && index == 0 then 0 else index + 1) ++
      r#","specification":1,"identity":{"implementation":"layer-"# ++ toString index ++
      r#"","specification":"t-spec","sources":[]}}"#
  (r#"{"format":"qleisli.finite-ir","version":2,"profile":"finite-meaning-v1","sources":[],"root":"# ++
    toString root ++ r#","root_interface":{"input":{"tag":"bit"},"output":{"tag":"bit"}},"programs":["# ++
    ",".intercalate programs ++ r#"],"evidence":["# ++ ",".intercalate entries ++ "]}").toUTF8

private def inspect (body : ByteArray) (work : Nat := 20000000) : Except Finite.Error Bool :=
  let size := ByteArray.mk ((List.range 4).map fun shift => (body.size / 256^shift % 256).toUInt8).toArray
  ((Validity.check ("QLV1".toUTF8 ++ size ++ ByteArray.mk #[0,0,0,0] ++ body)).run work).1

#guard inspect (artifact 15) == .ok false
#guard inspect (artifact 16) == .error .limit
#guard inspect (artifact 17) == .error .limit
#guard inspect (artifact 4 true) == .error .invalid
#guard inspect (artifact 4) 1 matches .error (.arithmetic (.workLimit _))
#guard ((Qirf.readAll (artifact 17 false 1)).run 20000000).1 matches .error .limit

-- Two uses of a shared child must charge its expanded cost twice. Isolate
-- this limit from the combined graph depth and the per-decision work budget.
private def twice (cost : Nat) : Except Finite.Error Nat :=
  let step : Semantics.Finite.Step := ⟨[], .contract [0] 0 false⟩
  (([step, step].foldlM (Raw.Function.countStep [cost]) 0).run 100).1

#guard twice 500000 == .ok 1000000
#guard twice 500001 == .error .limit
#guard ((Raw.Function.countStep [500001] 500000 ⟨[], .contract [0] 0 false⟩).run 100).1 ==
    .error .limit

-- Same input at its exact native charge and one unit below, independent of
-- the separate closed-sampling budget. Neither test builds a quantum state.
private def fitsExactly (ops : List String) (outputs : String) : Bool :=
  let body := (r#"{"format":"qleisli.finite-ir","version":2,"profile":"finite-meaning-v1","sources":[],"root":0,"# ++
    r#""root_interface":null,"evidence":[],"programs":[{"quantum_inputs":[],"classical_inputs":[],"operations":["# ++
    ",".intercalate ops ++ "]," ++ outputs ++ "}]}").toUTF8
  let size := ByteArray.mk ((List.range 4).map fun shift => (body.size / 256^shift % 256).toUInt8).toArray
  let check := Validity.check ("QLV1".toUTF8 ++ size ++ ByteArray.mk #[0,0,0,0] ++ body)
  let (result, left) := check.run 20000000
  let used := 20000000 - left
  match result, check.run used, (check.run (used - 1)).1 with
  | .ok false, (.ok false, 0), .error (.arithmetic (.workLimit _)) => true
  | _, _, _ => false

private def allocate (n : Nat) : String :=
  r#"{"tag":"init0","output":"# ++ toString n ++ r#","wire":"# ++ toString n ++ "}"

#guard fitsExactly ((List.range 8).map allocate)
  r#""quantum_outputs":[0,1,2,3,4,5,6,7],"classical_outputs":[],"declared_effect":"iso""#

#guard
  let gates := (List.range 16).map fun n =>
    r#"{"tag":"gate","gate":"h","input":"# ++ toString n ++ r#","output":"# ++ toString (n+1) ++ "}"
  fitsExactly ([allocate 0] ++ gates ++ [r#"{"tag":"measure_z","input":16,"output":0}"#])
    r#""quantum_outputs":[],"classical_outputs":[0],"declared_effect":"observe""#

end QleisliKernel.Tests.QirfGraphLimits

namespace QleisliKernel.Tests.SourceJudgment
open QleisliKernel.Protocol.SourceJudgment QleisliKernel.SourceTypes
open Judgment SourceEffectClosure

/- The version-independent QLV3 caller packet came from the project CLI.
   Recreate the outer product field using the actual local version. -/
open Fixture
private def digit (b : UInt8) := if b ≤ 57 then b-48 else b-87
private def decodePacket (hex : String) : ByteArray :=
  let bytes := hex.toUTF8.data.filter (· != 10)
  ⟨(List.range (bytes.size/2)).toArray.map fun i => (16 : UInt8) * digit bytes[2*i]! + digit bytes[2*i+1]!⟩

private def packet := decodePacket hex

private def le (n : Nat) : ByteArray :=
  ByteArray.mk ((List.range 4).map fun shift => (n / 256^shift % 256).toUInt8).toArray

private def request (packet : ByteArray) (work : Nat := exactWorkLimit)
    (selector : String := "--qirf-native+R_infty") : ByteArray :=
  "QLR1".toUTF8 ++ le work ++ le Protocol.productVersion.utf8ByteSize ++ le selector.utf8ByteSize ++
    Protocol.productVersion.toUTF8 ++ selector.toUTF8 ++ packet

private def subject : Subject := ⟨profile,qrate,("main","main"),#[("leaf",leaf),("main",root)],request packet⟩

private def slice (source : String) (start stop : Nat) : List LocatedToken :=
  ((lexLocated source).toOption.getD []).filter fun t =>
    start ≤ t.span.startByte && t.span.endByte ≤ stop

private def turn : DefId := ("leaf","turn")
private def spare : DefId := ("leaf","spare")
private def forward : DefId := ("main","forward")
private def choose : DefId := ("main","choose")
private def entry : DefId := ("main","main")
private def bit : GenericValues.Value := [.owner [.fixed .bit]]
private def nested : GenericValues.Value :=
  [.owner [.fixed .pair, .fixed .bit, .fixed .pair, .fixed .bit, .fixed .bit]]
private def unary (header : List LocatedToken) (exported : Bool)
    (ty := bit) (deps : List DefId := []) : Signature :=
  ⟨header,exported,[],[],[ty],ty,some .unitary,.unitary,deps⟩
private def generic : Signature :=
  { unary (slice root 178 279) false with
    formals := [⟨"n",0,.natural⟩,⟨"U",1,.operation ["Bit"]⟩]
    premises := [(.applicable,"U")] }
private def actual (n : Int) (ordinal : Nat) (scope : List String) (provider : DefId) : Row :=
  .application entry choose (slice root 411 429) scope
    [(⟨"main","choose",0⟩,⟨n,[]⟩)] [(⟨"main","choose",ordinal⟩,provider)]

/-- Hand-listed original derivation. Only the literal token slices use the
lexer. The producer never runs the catalogue or the judgment enumerator. -/
private def positive : List Row := [
  .dependency ("main","turn") turn,
  .declaration turn (unary (slice leaf 85 149) true),
  .expression turn [] (some ⟨152,156⟩) (.call (slice leaf 152 153)),
  .expression turn [0] (some ⟨154,155⟩) (.move [.name "q"]),
  .declaration spare (unary (slice leaf 160 229) true nested),
  .expression spare [] (some ⟨232,233⟩) (.move [.name "d"]),
  .declaration forward (unary (slice root 125 164) false bit [turn]),
  .expression forward [] (some ⟨167,174⟩) (.call (slice root 167 171)),
  .expression forward [0] (some ⟨172,173⟩) (.move [.name "q"]),
  .application forward turn (slice root 167 171) ["q"] [] [],
  .declaration choose generic,
  .expression choose [] (some ⟨286,322⟩) .staticConditional,
  .expression choose [0] (some ⟨305,309⟩) (.call (slice root 305 306)),
  .expression choose [0,0] (some ⟨307,308⟩) (.move [.name "q"]),
  .expression choose [1] (some ⟨319,320⟩) (.move [.name "q"]),
  .declaration entry ⟨slice root 326 354,true,[],[],[],[.ordinary [.fixed .bit]],
    some .observe,.observe,[choose,forward]⟩,
  .expression entry [] (some ⟨361,453⟩) (.binding (slice root 365 366)),
  .expression entry [0] (some ⟨369,394⟩) .basis,
  .expression entry [0,0] (some ⟨375,383⟩) (.call (slice root 375 379)),
  .expression entry [0,0,0] (some ⟨380,382⟩) .group,
  .expression entry [0,1] (some ⟨391,392⟩) (.literal false),
  .expression entry [1] (some ⟨400,453⟩) (.binding (slice root 404 408)),
  .expression entry [1,0] (some ⟨411,432⟩) (.call (slice root 411 429)),
  .expression entry [1,0,0] (some ⟨430,431⟩) (.move [.name "q"]),
  .expression entry [1,1] (some ⟨438,453⟩) (.call (slice root 438 447)),
  .expression entry [1,1,0] (some ⟨448,452⟩) (.move [.name "next"]),
  .application entry forward (slice root 421 428) ["q"] [] [],
  actual 0 1 ["q"] forward,
  .applicable choose choose 178 (.formalAccess ⟨"main","choose",1⟩) (.formal ⟨"main","choose",1⟩),
  .applicable choose choose 305 .application (.formal ⟨"main","choose",1⟩),
  .applicable entry choose 178 (.formalAccess ⟨"main","choose",1⟩) (.provider "main" "forward" [] [] [] [])]

private def refusal (rows : List Row) (s : Subject := subject) (claimed : Subject := subject) :
    Option Protocol.SourceJudgment.Error :=
  match check s ⟨claimed,rows⟩ with
  | .ok _ => none
  | .error e => some e

#guard match check subject ⟨subject,positive⟩ with
  | .ok result => result.derivation.input.value.body.data == artifact.toUTF8.data
  | _ => false

-- Keep exactly the same source, request, graph and surviving judgments.
#guard refusal (positive.take 4 ++ positive.drop 6) == some (.judgment .missing)
#guard refusal (positive.eraseIdx 14) == some (.judgment .missing)
#guard refusal (positive.eraseIdx 29) == some (.judgment .missing)
#guard refusal positive.tail == some (.judgment .missing)
#guard refusal (positive ++ positive.take 1) == some (.judgment .invalid)
#guard refusal (positive.reverse) == some (.judgment .invalid)

-- Same physical width, different port tree. Forged syntax, visibility,
-- effect, static values, provider, ordinal and caller scope also fail.
#guard
  let reassociated : GenericValues.Value :=
    [.owner [.fixed .pair, .fixed .pair, .fixed .bit, .fixed .bit, .fixed .bit]]
  let bad := [(4,Row.declaration spare (unary (slice leaf 160 229) true reassociated)),
    (14,.expression choose [1] (some ⟨319,320⟩) (.literal false)),
    (0,.dependency ("main","turn") spare),
    (10,.declaration choose { generic with exported := true }),
    (10,.declaration choose { generic with inferred := .observe }),
    (10,.declaration choose { generic with premises := [] }),
    (27,actual 1 1 ["q"] forward), (27,actual 0 0 ["q"] forward),
    (27,actual 0 1 ["next"] forward), (27,actual 0 1 ["q"] turn)]
  bad.all fun (i,row) => refusal (positive.set i row) == some (.judgment .invalid)

#guard refusal positive {subject with sources := subject.sources.reverse} == some .identity
#guard refusal positive {subject with request := request (packet.push 0)} matches some (.native .packet)
#guard refusal positive subject {subject with sources := subject.sources.reverse} == some .identity
#guard refusal positive {subject with fragment := "unreviewed"} == some (.judgment .unsupported)
#guard refusal positive {subject with qrate := qrate.replace "2026" "2027"} == some (.judgment .unsupported)
#guard refusal positive {subject with request := request packet 0} matches some (.native (.native (.arithmetic (.workLimit _))))
#guard refusal positive {subject with request := request packet exactWorkLimit "--qirf-native+R_3"} ==
  some (.judgment .unsupported)

-- Feed altered original bytes directly to the independent source reader.
-- These refusals cannot be explained by stale artifact or view digests.
private def rejectsSource (mainText leafText : String) : Bool :=
  ((GenericCatalogue.read #[("leaf",leafText),("main",mainText)]).run exactWorkLimit).1 matches .error .request

#guard rejectsSource (root.replace "choose[0," "choose[2,") leaf
#guard rejectsSource (root.replace "else { q }" "else { next }") leaf
#guard rejectsSource root (leaf.replace "{ d }" "{ missing }")
#guard rejectsSource root (leaf.replace "pub unitary fn turn" "unitary fn turn")
#guard rejectsSource (root.replace "observe fn main" "unitary fn main") leaf

#print axioms Protocol.SourceJudgment.check_binding
#print axioms Protocol.SourceJudgment.Original.caller_binding
#print axioms Protocol.SourceJudgment.missing_rows

end QleisliKernel.Tests.SourceJudgment

namespace QleisliKernel.Tests.SourceJudgment.Lowering
open QleisliKernel.Protocol QleisliKernel.SourceTypes Protocol.StructuralLowering
open SourceEffectClosure Port

private def first : SourceJudgment.Subject :=
  ⟨SourceJudgment.profile,Fixture.Structural.manifest,("main","main"),#[("leaf",Fixture.Structural.file),("main",Fixture.Structural.entry)],request (decodePacket Fixture.Structural.caller)⟩
private def other : SourceJudgment.Subject :=
  {first with sources := #[("leaf",Fixture.Structural.file),("main",Fixture.Structural.branch)],request := request (decodePacket Fixture.Structural.other)}

private def mainFrame : Frame := {declaration := ("main","main")}
private def mainBlock : Block := {program := 0}
private def forwardId : DefId := ("main","forward")
private def chooseId : DefId := ("main","choose")
private def args (n : Nat) : Actuals := ⟨[("n",n)],[("U",forwardId)]⟩
private def atMain (n a b : Nat) (rest : List Nat := []) : Site :=
  ⟨mainFrame,List.replicate n 1 ++ [0] ++ rest,⟨a,b⟩⟩

/-- Hand-listed ordered paths, ports and intervals. Neither example obtains
structural evidence from the checker or from the QIRF decoder. -/
private def preparations : List Event := [
  ⟨atMain 0 419 427 [0],.primitive "unit",mainBlock,0,1,[],[quantum 0]⟩,
  ⟨atMain 0 413 438,.primitive "basis",mainBlock,1,2,[quantum 0],[quantum 1]⟩,
  ⟨atMain 1 458 466 [0],.primitive "unit",mainBlock,2,3,[],[quantum 2]⟩,
  ⟨atMain 1 452 477,.primitive "basis",mainBlock,3,4,[quantum 2],[quantum 3]⟩]

private def invocation (site : Site) (index op input output : Nat) : List Event :=
  let body : Frame := ⟨chooseId,some index,args 0,[]⟩
  let actual : Frame := {declaration := forwardId,caller := some (index+2)}
  let children : Nat → Nat → List Event := fun program caller =>
    let target : DefId := ("leaf","turn")
    let leafFrame : Frame := {declaration := target,caller := some caller}
    let block : Block := {program}
    [⟨⟨actual,[],⟨167,174⟩⟩,.invoke target {},block,0,1,[quantum 0],[quantum 1]⟩,
     ⟨⟨leafFrame,[],⟨152,156⟩⟩,.primitive "h",block,0,1,[quantum 0],[quantum 1]⟩]
  [⟨site,.invoke chooseId (args 0),mainBlock,op,op+1,[quantum input],[quantum output]⟩,
   ⟨⟨body,[],⟨286,322⟩⟩,.staticChoice true,mainBlock,op,op+1,[],[quantum output]⟩,
   ⟨⟨body,[0],⟨305,309⟩⟩,.provider "U" forwardId 0 1 2,mainBlock,op,op+1,[quantum input],[quantum output]⟩]
    ++ children 1 (index+3) ++ children 2 (index+5)

private def iteration (i : Nat) : Site :=
  {atMain 4 626 635 [1] with frame := {mainFrame with iterations := [i],actuals := {naturals := [("i",i)]}}}

private def armSite (index parent child a b : Nat) : Site :=
  {atMain index a b [child] with frame := {mainFrame with caller := some parent}}

private def trace : List Event :=
  let plain : Option DefId := some ("main","keep")
  preparations ++ invocation (atMain 2 495 516) 4 4 3 4 ++ invocation (atMain 3 533 558) 11 5 4 5 ++ [
    ⟨atMain 4 576 638,.fold 0 2,mainBlock,6,8,[quantum 5],[quantum 7]⟩,
    ⟨iteration 0,.primitive "h",mainBlock,6,7,[quantum 5],[quantum 6]⟩,
    ⟨iteration 1,.primitive "h",mainBlock,7,8,[quantum 6],[quantum 7]⟩,
    ⟨atMain 5 657 692,.coherent "qif",mainBlock,8,11,[quantum 1,quantum 7],[quantum 10,quantum 11]⟩,
    ⟨armSite 5 21 2 678 682,.arm false plain 0 0,mainBlock,9,9,[],[]⟩,
    ⟨armSite 5 21 3 689 690,.arm true none 0 1,mainBlock,9,9,[],[]⟩,
    ⟨atMain 6 711 745,.coherent "qmatch",mainBlock,11,14,[quantum 10,quantum 11],[quantum 14,quantum 15]⟩,
    ⟨armSite 6 24 2 731 732,.arm false none 0 1,mainBlock,12,12,[],[]⟩,
    ⟨armSite 6 24 3 739 743,.arm true plain 1 1,mainBlock,12,12,[],[]⟩,
    ⟨atMain 7 751 761,.primitive "discard",mainBlock,14,15,[quantum 14],[]⟩,
    ⟨⟨mainFrame,List.replicate 8 1,⟨767,779⟩⟩,.primitive "measure_z",mainBlock,15,16,[quantum 15],[classical 0]⟩]

private def branches : List Event :=
  let chooseFrame : Frame := ⟨chooseId,some 11,args 1,[]⟩
  let tailSite := fun (a b : Nat) (path : List Nat) =>
    (⟨mainFrame,List.replicate 6 1 ++ path,⟨a,b⟩⟩ : Site)
  preparations ++ invocation (atMain 2 491 512) 4 4 3 4 ++ [
    ⟨atMain 3 526 547,.invoke chooseId (args 1),mainBlock,5,5,[quantum 4],[quantum 4]⟩,
    ⟨⟨chooseFrame,[],⟨286,322⟩⟩,.staticChoice false,mainBlock,5,5,[],[quantum 4]⟩,
    ⟨atMain 4 561 620,.fold 0 0,mainBlock,5,5,[quantum 4],[quantum 4]⟩,
    ⟨atMain 5 640 644 [0],.primitive "h",mainBlock,5,6,[quantum 1],[quantum 5]⟩,
    ⟨atMain 5 646 650 [1],.primitive "h",mainBlock,6,7,[quantum 4],[quantum 6]⟩,
    ⟨atMain 6 660 672,.primitive "measure_z",mainBlock,7,8,[quantum 5],[classical 0]⟩,
    ⟨tailSite 657 714 [],.conditional,mainBlock,8,9,[classical 0],[classical 3]⟩,
    ⟨tailSite 675 687 [1],.primitive "measure_z",⟨0,[(8,true)]⟩,0,1,[quantum 6],[classical 1]⟩,
    ⟨tailSite 707 711 [2,0],.primitive "h",⟨0,[(8,false)]⟩,0,1,[quantum 6],[quantum 7]⟩,
    ⟨tailSite 697 712 [2],.primitive "measure_z",⟨0,[(8,false)]⟩,1,2,[quantum 7],[classical 2]⟩]

private def replay (s : SourceJudgment.Subject) (events : List Event)
    (artifact : String) (rows : Nat) : Bool :=
  match SourceJudgment.derive s with
  | .error _ => false
  | .ok d =>
    match check s ⟨profile,⟨s,d.rows⟩,events⟩ with
    | .error _ => false
    | .ok ok => d.rows.length == rows && ok.original.derivation.input.value.body.data == artifact.toUTF8.data

#guard replay first trace Fixture.Structural.original 62
#guard replay other branches Fixture.Structural.conditional 61

private def refuses (s : SourceJudgment.Subject) (proposed : List Event)
    (failure : StructuralLowering.Failure) (count : Nat) : Bool :=
  match SourceJudgment.derive s with
  | .error _ => false
  | .ok d =>
    match check s ⟨profile,⟨s,d.rows⟩,proposed⟩ with
    | .ok _ => false
    | .error r => r.reason == failure && r.matched == proposed.take count && r.matched.length == count

#guard refuses first (trace.eraseIdx 11) .missing 11
#guard refuses first (trace.take 11 ++ trace.drop 4) .invalid 11
#guard refuses first (trace.take 4 ++ trace.drop 11 ++ (trace.drop 4).take 7) .invalid 4
#guard refuses first (trace.take 18) .missing 18
#guard refuses first (trace ++ trace.take 1) .invalid 29
#guard refuses first (trace.modify 13 fun row => {row with kind := .provider "U" forwardId 0 2 1}) .invalid 13
#guard refuses first (trace.modify 15 fun row =>
  {row with site := {row.site with frame := {row.site.frame with caller := some 7}}}) .invalid 15
#guard refuses first (trace.modify 18 fun row => {row with kind := .fold 0 1}) .invalid 18
#guard refuses first (trace.modify 21 fun row => {row with inputs := row.inputs.reverse}) .invalid 21
#guard refuses first (trace.modify 22 fun row => {row with kind := .arm true none 0 1}) .invalid 22
#guard refuses first (trace.modify 25 fun row => {row with stop := 13}) .invalid 25
#guard refuses other (branches.modify 12 fun row => {row with kind := .staticChoice true}) .invalid 12
#guard refuses other (branches.modify 18 fun row => {row with block := ⟨0,[(8,false)]⟩}) .invalid 18

-- Replace every copy of the original text in the source table and
-- packet, preserving lengths, IR and all original caller aliases.
private def change (before after : String) : SourceJudgment.Subject :=
  let bytes := (decodePacket Fixture.Structural.caller).data
  let fromBytes := before.toUTF8.data
  let positions := (List.range bytes.size).filter fun i =>
    bytes.extract i (i+fromBytes.size) == fromBytes
  let changed := bytes.mapIdx fun i b =>
    match positions.find? (fun pos => pos ≤ i && i < pos + fromBytes.size) with
    | some pos => after.toUTF8.data[i-pos]?.getD b
    | none => b
  {first with sources := #[("leaf",Fixture.Structural.file),("main",Fixture.Structural.entry.replace before after)],request := request ⟨changed⟩}

-- Each existing native caller check and complete source judgment succeeds
-- first. A generic wrong-packet refusal cannot satisfy these regressions.
#guard refuses (change "0..2" "0..1") trace .invalid 0
#guard refuses (change "0 => keep, 1 => h" "0 => h, 1 => keep") trace .invalid 0
#guard refuses (change "let next = choose[0" "let next = choose[1") trace .invalid 0
#guard refuses {first with request := request (decodePacket Fixture.Structural.caller) 808167} trace .capacity 0

#guard match SourceJudgment.derive first with
  | .error _ => false
  | .ok d =>
    match check first ⟨profile,⟨other,d.rows⟩,trace⟩ with
    | .error r => r.reason == .source .identity && r.matched.isEmpty
    | .ok _ => false

#print axioms Protocol.StructuralLowering.refusal_links
#print axioms Protocol.StructuralLowering.check_binding
#print axioms Protocol.StructuralLowering.check_unique
#print axioms Protocol.StructuralLowering.agreed_prefix
end QleisliKernel.Tests.SourceJudgment.Lowering

namespace QleisliKernel.Tests.SourceJudgment.Usage
open QleisliKernel.Protocol QleisliKernel.SourceTypes Protocol.SourceUsage
open Fixture.Usage

private def operations : SourceJudgment.Subject :=
  ⟨SourceJudgment.profile,Fixture.Usage.manifest,("main","main"),
    #[("main",Fixture.Usage.entry)],request (decodePacket caller)⟩

private def nominal (file packet : String) : SourceJudgment.Subject :=
  ⟨SourceJudgment.typedProfile,affineManifest,("main","main"),#[("main",file)],
    request (decodePacket packet) exactWorkLimit "--ordinary-root-check+R_infty"⟩

private def scopes : SourceJudgment.Subject :=
  ⟨SourceJudgment.workspaceProfile,Fixture.Usage.manifest,("main","main"),#[("main",workspace)],
    request (decodePacket workspacePacket) exactWorkLimit "--qmatch-source-v5-check+R_infty"⟩

private def lowering (s : SourceJudgment.Subject) : Option StructuralLowering.Evidence := do
  let d ← (SourceJudgment.derive s).toOption
  let events ← (StructuralLowering.read d).toOption
  return ⟨StructuralLowering.profile,⟨s,d.rows⟩,events⟩

/- Independently assert the expected ownership, provider substitutions,
   effects, phase and workspace obligations below. For adverse comparisons,
   reuse all the other rows from the actual successful read. -/
private def sample (s : SourceJudgment.Subject) (expected : String)
    (inspect : SourceUsage.Evidence → Bool) : Bool := Id.run do
  let some lower := lowering s | return false
  let .ok d := SourceJudgment.derive s | return false
  if d.input.value.body.data != expected.toUTF8.data then return false
  let .ok trace := SourceUsage.read d lower.events | return false
  let claims : SourceUsage.Evidence := ⟨SourceUsage.profile,lower,trace.rows⟩
  let .ok _ := SourceUsage.check s claims | return false
  return inspect claims

private def refuses (e : SourceUsage.Evidence) (reason : SourceUsage.Failure) : Bool :=
  match SourceUsage.check e.lowering.original.subject e with
  | .error error => error == reason
  | .ok _ => false

private def instances (e : SourceUsage.Evidence) : List Instance := e.rows.filterMap fun
  | .occurrence step => some step
  | _ => none

private def usage (e : SourceUsage.Evidence) : List SourceOwners.Event := e.rows.filterMap fun
  | .usage action => some action
  | _ => none

private def demands (e : SourceUsage.Evidence) : List SourceProviders.Demand := e.rows.filterMap fun
  | .demand request => some request
  | _ => none

private def inspectOperations (e : SourceUsage.Evidence) : Bool := Id.run do
  let actual := instances e
  let bounds := e.rows.filterMap fun
    | .bound b => some (b.declaration.2,b.declared,b.principal)
    | _ => none
  if bounds != [("drop1",some .observe,.observe),("wider",some .observe,.unitary),
      ("turn",some .unitary,.unitary),("scalar",some .unitary,.unitary),
      ("guarded",some .unitary,.unitary),("apply",some .unitary,.unitary),
      ("main",some .observe,.observe)] then return false
  if actual.length != 28 || (usage e).length != 36 || (demands e).length != 10 then return false
  let some phase := actual[7]? | return false
  let some inverse := actual[10]? | return false
  let some drop := actual[25]? | return false
  let some wider := actual[4]? | return false
  let routes := actual.filterMap fun i => i.provider.map fun p =>
    (i.event,p.mode,p.demand,p.supplier,p.implementation.provider.2,p.programs,i.phaseEighths)
  if routes != [(7,.controlled,6,6,"scalar",some (0,1,2),some 1),
      (10,.adjoint,7,7,"scalar",none,some 7),(15,.forward,3,8,"turn",some (1,3,4),some 1),
      (18,.adjoint,5,8,"turn",some (1,3,4),some 7),(22,.controlled,1,9,"turn",some (1,3,4),some 1)]
    then return false
  let loans := (usage e).filterMap fun u => match u.action with
    | .suspend _ | .resume _ => some (u.cell.name,u.action)
    | _ => none
  return loans == [("c",.suspend true),("c",.resume true),("c",.suspend false),("c",.resume false)] &&
    phase.inputs == [⟨[0],[.fixed .bit],4⟩,⟨[1],[.fixed .unit],5⟩] &&
    phase.outputs == [⟨[0],[.fixed .bit],8⟩,⟨[1],[.fixed .unit],9⟩] &&
    inverse.inputs == [⟨[0],[.fixed .unit],9⟩] && inverse.outputs == [⟨[],[.fixed .unit],10⟩] &&
    wider.callee == some ⟨("main","wider"),some .observe,.unitary⟩ && wider.effect == .unitary &&
    drop.callee == some ⟨("main","drop1"),some .observe,.observe⟩ &&
    drop.effect == .observe && drop.inputs == [⟨[0],[.fixed .bit],18⟩] && drop.outputs.isEmpty

#guard sample operations Fixture.Usage.original inspectOperations

#guard sample scopes workspaceOriginal fun e =>
  let pending := e.rows.filterMap fun
    | .restoration premise => some premise
    | _ => none
  let withoutPremises := e.rows.filter fun row => !(row matches .restoration _)
  (instances e).length == 10 && (usage e).length == 18 &&
    pending == [.clean 4 1 4 2,.dirty 6 4 3 7 8] && refuses {e with rows := withoutPremises} .missing

#guard sample (nominal affine affinePacket) affineOriginal fun e =>
  let actions := (usage e).map fun u => (u.declaration.2,u.cell.name,u.fields,u.action)
  (instances e).length == 5 && actions == [
    ("keep","b",[],.introduce),("keep","b",[],.copy),
    ("source_helper","t",[],.introduce),("source_helper","u",[],.introduce),
    ("source_helper","t",[],.move),("source_helper","u",["valid"],.copy),
    ("main","b",[],.introduce),("main","b",[],.copy),("main","b",[],.copy)]

-- The same pre-fix compiler emitted both callers. Even the moved-from
-- case must still pass the original typed request and structural checks.
#guard Id.run do
  let s := nominal moved movedPacket
  let some lower := lowering s | return false
  let .ok _ := StructuralLowering.check s lower | return false
  return refuses ⟨SourceUsage.profile,lower,[]⟩ (.ownership .ownership)

#guard sample operations Fixture.Usage.original fun e =>
  let change := fun (rows : List Row) => ({e with rows} : SourceUsage.Evidence)
  let noLoan := e.rows.filter fun
    | .usage action => !(action.action matches .resume false)
    | _ => true
  let wrongPhase := e.rows.map fun
    | .occurrence i => Row.occurrence (if i.event == 7 then {i with phaseEighths := none} else i)
    | row => row
  let missingOwner := e.rows.map fun
    | .occurrence i => Row.occurrence (if i.event == 7 then {i with inputs := i.inputs.take 1} else i)
    | row => row
  let changedSupplier := e.rows.map fun
    | .occurrence i => Row.occurrence (if i.event == 18 then
        {i with provider := i.provider.map (fun p => {p with supplier := 9})} else i)
    | row => row
  refuses (change e.rows.tail) .missing &&
    refuses (change (e.rows.filter fun r => !(r matches .occurrence _))) .missing &&
    refuses (change (e.rows.filter fun r => !(r matches .demand _))) .missing &&
    refuses (change noLoan) .missing &&
    refuses (change (e.rows.set 0 (.bound ⟨("main","drop1"),none,.observe⟩))) .invalid &&
    refuses (change (e.rows ++ e.rows.take 1)) .invalid &&
    refuses (change wrongPhase) .invalid && refuses (change missingOwner) .invalid &&
    refuses (change changedSupplier) .invalid

-- Earlier caller profiles also use this checker. The two specializations
-- of the same provider must retain the actual supplier in each call.
#guard sample Lowering.first Fixture.Structural.original fun e =>
  let used := (instances e).filterMap fun i => i.provider.bind fun p =>
    if p.formal.isSome then some (p.supplier,p.implementation.chain) else none
  let chain := [("main","forward"),("leaf","turn")]
  used == [(2,chain),(3,chain)]

#guard sample Lowering.other Fixture.Structural.conditional fun e =>
  (instances e).length == 21 && (demands e).length == 4

private def replaceBytes (packet : ByteArray) (before after : String) : ByteArray := Id.run do
  let fromBytes := before.toUTF8.data
  let bytes := packet.data
  let positions := (List.range bytes.size).filter fun i =>
    bytes.extract i (i+fromBytes.size) == fromBytes
  return ⟨bytes.mapIdx fun i b =>
    match positions.find? (fun pos => pos ≤ i && i < pos + fromBytes.size) with
    | some pos => after.toUTF8.data[i-pos]?.getD b
    | none => b⟩

private def change (edits : List (String × String)) : SourceJudgment.Subject :=
  let text := edits.foldl (fun s (a,b) => s.replace a b) Fixture.Usage.entry
  let packet := edits.foldl (fun p (a,b) => replaceBytes p a b) (decodePacket caller)
  {operations with sources := #[("main",text)],request := request packet}

-- Keep every original byte copy consistent, including the caller's
-- aliases. The actual Observe artifact and all its effects stay unchanged.
#guard SourceJudgment.derive (change [("observe fn drop1","unitary fn drop1")]) matches
  .error (.source .request)
#guard SourceJudgment.derive (change [("observe fn wider","unitary fn wider")]) matches .ok _

#guard Id.run do
  let s := change [("fn turn","fn spin"),("[turn]","[spin]")]
  let .ok d := SourceJudgment.derive s | return false
  return StructuralLowering.read d matches .error .invalid

#guard Id.run do
  let s := change [("h(excl c)","h(ctrl c)")]
  let .ok d := SourceJudgment.derive s | return false
  return StructuralLowering.read d matches .error .invalid

#guard SourceUsage.outputs [.tuple 2,.owner [.fixed .bit],.owner [.fixed .bit]]
  [.quantum 3,.quantum 3] matches .error .shape

-- A one-bit selector does not determine the target basis. Empty identity
-- arms preserve a Q<Unit> target, even when it contributes no axes.
#guard Id.run do
  let site : StructuralLowering.Site := ⟨{declaration := ("main","main")},[],⟨1,20⟩⟩
  let event : StructuralLowering.Event :=
    ⟨site,.coherent "qif",⟨0,[]⟩,0,3,[.quantum 1,.quantum 2],[.quantum 5,.quantum 6]⟩
  let trace : SourceOwners.Trace :=
    ⟨[],[⟨("main","main"),[],[.tuple 2,.owner [.fixed .bit],.owner [.fixed .unit]]⟩]⟩
  let .ok (before,after) := SourceUsage.owners trace [event] event none | return false
  return before == [⟨[0],[.fixed .bit],1⟩,⟨[1],[.fixed .unit],2⟩] &&
    after == [⟨[0],[.fixed .bit],5⟩,⟨[1],[.fixed .unit],6⟩]

-- Two applications of the same operation may nest. The inner supplier
-- lies inside the outer span but cannot justify the outer specialization.
#guard
  let text := "apply[turn](apply[turn](q))"
  let outer : StructuralLowering.Site := ⟨{declaration := ("main","main")},[],⟨0,text.utf8ByteSize⟩⟩
  let inner := {outer with span := ⟨12,text.utf8ByteSize-1⟩}
  let occurrence : SourceProviders.Occurrence := ⟨("main","main"),slice text 12 23⟩
  beginsAt inner occurrence && !beginsAt outer occurrence

-- Preserve QIRF and caller lengths while replacing every original text
-- copy. QIRF escapes line breaks, the execution view contains them literally.
private def edit (changes : List (String × String)) (source : String) : String :=
  changes.foldl (fun text (a,b) =>
    text.replace a (b ++ String.ofList (List.replicate (a.utf8ByteSize - b.utf8ByteSize) ' '))) source

private def editedPacket (changes : List (String × String)) (hex : String) : ByteArray :=
  changes.foldl (fun packet (a,b) =>
    let padded := edit [(a,b)] a
    let changed := replaceBytes packet a padded
    if a.contains "\n" then
      replaceBytes changed (a.replace "\n" "\\u000a") (padded.replace "\n" "\\u000a")
    else changed) (decodePacket hex)

private def editedCaller (changes : List (String × String)) : SourceJudgment.Subject :=
  {Lowering.first with
    sources := #[("leaf",edit changes Fixture.Structural.file),("main",edit changes Fixture.Structural.entry)]
    request := request (editedPacket changes Fixture.Structural.caller)}

private def foldChanges : List (String × String) := [
  ("unitary fn choose[const n: Nat, const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires n <= 1, Applicable(U) {",
   "unitary fn choose[const n:Nat, const U:Op<Bit>](q:Q<Bit>) -> Q<Bit> requires n<=2,Applicable(U) { qfor"),
  ("    if static n == 0 { U(q) } else { q }",
   " static i in 0..n carry t=q{yield U(t);}"),
  ("choose[0, forward](q)",
   "choose[2, forward](q)")]

private def nominalChanges : List (String × String) := [
  ("struct Ticket { valid: Bit }\n\nclassical fn keep(_: Ticket, b: Bit) -> Bit { b }\n\nclassical fn source_helper(t: Ticket, u: Ticket) -> Bit {",
   "struct Ticket{valid:Bit}\nstruct S{valid:Bit,x:Bit}\nclassical fn f(t:Ticket)->Ticket{t}\n\nclassical fn x(t:Ticket,u:Ticket)->Bit{"),
  ("    keep(t, u.valid)",
   "    f(u).valid"),
  ("source_helper(Ticket",
   "x            (Ticket")]

private def leafChanges : List (String × String) := [
  ("unitary fn forward(q: Q<Bit>) -> Q<Bit> { turn(q) }",
   "unitary fn forward(q:Q<Bit>)->Q<Bit> { h(turn(q)) }"),
  ("pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { h(q) }",
   "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { q }")]

private def detachedChanges : List (String × String) := [
  ("unitary fn forward(q: Q<Bit>) -> Q<Bit> { turn(q) }",
   "unitary fn forward(q:Q<Bit>)->Q<Bit> { h(q) }")]

private def tupleChanges : List (String × String) := [
  ("    let after = qfor static i in 0..2 carry target = next { yield h(target); };",
   "    let (u,p)=((),(c,h(h(next)))); let (c,after)=p;")]

private def swapChanges : List (String × String) := [
  ("    let after = qfor static i in 0..2 carry target = next { yield h(target); };",
   "    let (u,p)=((),(c,h(h(next)))); let (after,c)=p;")]

private def carryChanges : List (String × String) := [
  ("    let after = qfor static i in 0..2 carry target = next { yield h(target); };",
   "let (_,after)=qfor static i in 0..2 carry (u,t)=((),next){yield (u,h(t));};")]

private def paramsChanges : List (String × String) := [
  ("unitary fn choose[const n: Nat, const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires n <= 1, Applicable(U) {",
   "unitary fn choose[const n:Nat,const U:Op<Bit>]((u,q):(Unit,Q<Bit>))->Q<Bit> requires Applicable(U){"),
  ("    let first = choose[0, forward](q);",
   "let first=choose[0,forward](((),q));"),
  ("    let next = choose[0, forward](first);",
   "let next=choose[0,forward](((),first));")]

private def projected : SourceJudgment.Subject :=
  let packet := editedPacket nominalChanges affinePacket
  let digest := fun (text : String) => RequestDigest.sha256 text.toUTF8
  let escaped := nominalChanges.map fun (a,b) => (a.replace "\n" "\\u000a",b.replace "\n" "\\u000a")
  let updated := replaceBytes packet (digest affineOriginal) (digest (edit escaped affineOriginal))
  ⟨SourceJudgment.typedProfile,affineManifest,("main","main"),#[("main",edit nominalChanges affine)],
    request updated exactWorkLimit "--ordinary-root-check+R_infty"⟩

private def acceptance (edits : List (String × String)) (inspect : SourceUsage.Evidence → Bool) :=
  sample (editedCaller edits) (edit edits Fixture.Structural.original) inspect

-- Both contract instructions now arise from the first caller. The second
-- call retains its real supplier but the original range has no iterations.
#guard acceptance foldChanges fun e =>
  let active := (instances e).filterMap fun step => step.provider.bind fun p =>
    if p.formal.isSome then some (step.event,p.supplier) else none
  let wrong := e.rows.map fun
    | .occurrence step => Row.occurrence (if step.event == 11 then
        {step with provider := step.provider.map (fun p => {p with supplier := 3})} else step)
    | row => row
  active == [(6,2),(11,2)] && refuses {e with rows := wrong} .invalid

-- Check Stage 5 independently of the preceding event comparison. Changing
-- either the loop coordinate or the enclosing Nat specialization is invalid.
#guard Id.run do
  let .ok d := SourceJudgment.derive (editedCaller foldChanges) | return false
  let .ok es := StructuralLowering.read d | return false
  let corrupt := fun (f : StructuralLowering.Frame → StructuralLowering.Frame) =>
    es.modify 6 fun event => {event with site := {event.site with frame := f event.site.frame}}
  let bad := fun events => SourceUsage.read d events matches .error (.occurrence 6 .provider)
  return bad (corrupt fun frame => {frame with iterations := [1]}) &&
    bad (corrupt fun frame => {frame with caller := some 16}) &&
    bad (corrupt fun frame => {frame with actuals := {frame.actuals with providers := [("U",("leaf","turn"))]}})

-- A temporary record returned by f is evaluated by value. Its single
-- Bit field is independent of the unrelated wider record S.valid.
#guard Id.run do
  let s := projected
  let some lower := lowering s | return false
  let .ok d := SourceJudgment.derive s | return false
  let .ok trace := SourceUsage.read d lower.events | return false
  let e : SourceUsage.Evidence := ⟨SourceUsage.profile,lower,trace.rows⟩
  let .ok _ := SourceUsage.check s e | return false
  return (instances e).any (fun i => i.callee.any (·.declaration == ("main","f"))) &&
    (usage e).any (fun u => u.declaration == ("main","x") && u.cell.name == "u" && u.action == .move)

-- Keep the same H gate, moving it outside the cross-module identity.
-- Removing that call entirely leaves a stale evidence source index.
#guard Id.run do
  let some facts := lowering (editedCaller leafChanges) | return false
  let empty := facts.events.filter (fun event => event.kind == .invoke ("leaf","turn") {})
  return empty.length == 4 && empty.all (fun event => event.start == event.stop)

private def structuralRefusal (edits : List (String × String)) : Bool := Id.run do
  let .ok d := SourceJudgment.derive (editedCaller edits) | return false
  return StructuralLowering.read d matches .error .invalid
#guard structuralRefusal detachedChanges

-- The consulted reexport module remains in the source table even though
-- it declares no executable body. The unrelated import stays out.
-- The local order is facade, leaf, main even if leaf appeared first.
private def reexport : Bool := Id.run do
  let preamble := "#![no_implicit_prelude]\n"
  let sources := #[
    ("spare",preamble ++ "pub unitary fn idle(q:Q<Bit>)->Q<Bit>{q}"),
    ("leaf",preamble ++ "pub unitary fn turn(q:Q<Bit>)->Q<Bit>{q}"),
    ("facade",preamble ++ "pub use leaf::turn;"),
    ("main",preamble ++ "use facade::turn; use spare::idle; unitary fn forward(q:Q<Bit>)->Q<Bit>{turn(q)}")]
  let .ok c := ((GenericCatalogue.read sources).run exactWorkLimit).1 | return false
  let st : StructuralLowering.State := {cursor := ⟨⟨0,[]⟩,0,[]⟩,remaining := 512}
  let .ok (rows,_) := (StructuralLowering.providerSources c ("main","forward")).run st | return false
  return rows == [2,1,3]
#guard reexport

-- The two-field outer tuple has widths zero and two. The active quantum
-- paths must remain in order through lets, parameters and carry patterns.
#guard acceptance tupleChanges (fun e => (instances e).length == 28)
#guard structuralRefusal swapChanges
#guard acceptance paramsChanges fun e =>
  (instances e)[4]?.any fun step => step.inputs == [⟨[0,1],[.fixed .bit],3⟩]
#guard acceptance carryChanges fun e =>
  (instances e)[18]?.any fun step =>
    step.inputs == [⟨[0,1],[.fixed .bit],5⟩] && step.outputs == [⟨[1],[.fixed .bit],7⟩]

-- Equal aggregate counts can conceal a shifted owner. Bind the original
-- shape twice with a repeated classical Bit and check every named slice.
#guard Id.run do
  let shape : GenericValues.Value := [.tuple 4,.ordinary [.fixed .unit],.owner [.fixed .bit],
    .owner [.fixed .bit],.tuple 2,.ordinary [.fixed .bit],.ordinary [.fixed .bit]]
  let ports : StructuralLowering.Ports := [.quantum 7,.quantum 8,.classical 0,.classical 0]
  let fields : QuantumMoves.Term := [.tuple 4,.name "u",.name "q",.name "r",.name "flags"]
  let .ok env := StructuralLowering.bindPattern [] fields ⟨shape,ports⟩ | return false
  let some u := env.lookup "u" | return false
  let some r := env.lookup "r" | return false
  let some flags := env.lookup "flags" | return false
  let second : StructuralLowering.Operand :=
    ⟨.tuple 4 :: SourceOwners.ordinaryUnit ++ r.value ++ u.value ++ flags.value,
     r.ports ++ u.ports ++ flags.ports⟩
  let next : QuantumMoves.Term := [.tuple 4,.name "skip",.name "s",.name "v",.name "more"]
  let .ok env := StructuralLowering.bindPattern env next second | return false
  let getPorts := fun name => (env.lookup name).map StructuralLowering.Operand.ports
  let bad : StructuralLowering.Ports := [.classical 0,.quantum 8,.quantum 7,.classical 0]
  return getPorts "u" == some [] && getPorts "q" == some [.quantum 7] &&
    getPorts "s" == some [.quantum 8] && getPorts "more" == some [.classical 0,.classical 0] &&
    (StructuralLowering.bindPattern [] fields ⟨shape,bad⟩ matches .error .invalid)

#print axioms Protocol.SourceUsage.check_binding
#print axioms Protocol.SourceUsage.check_effects
#print axioms Protocol.SourceUsage.check_unitary_sources
#print axioms Protocol.SourceUsage.check_unique
#print axioms Protocol.SourceUsage.zero_width_input
#print axioms Protocol.SourceUsage.missing_unit_owner
#print axioms SourceOwners.owner_not_copyable
#print axioms SourceOwners.record_not_copyable
#print axioms SourceOwners.enum_not_copyable
#print axioms SourceOwners.merge_left
#print axioms SourceProviders.covers_adjoint
#print axioms SourceProviders.covers_control

end QleisliKernel.Tests.SourceJudgment.Usage

namespace QleisliKernel.Tests.SourceJudgment.Contracts
open QleisliKernel.Protocol Protocol.SourceContracts QleisliKernel.Semantics.SourceMeaning

-- Check the source equations against literal row-major matrices without
-- obtaining any entries from a source classifier, emitted step or decoder.
#guard Id.run do
  let s : Semantics.Exact.Scalar := ⟨.integer 0,⟨1,1⟩,.integer 0,.integer 0⟩
  let neg : Semantics.Exact.Scalar := ⟨.integer 0,⟨-1,1⟩,.integer 0,.integer 0⟩
  let z : Semantics.Exact.Scalar := ⟨.integer 0,⟨1,1⟩,.integer 0,⟨1,1⟩⟩
  let inv : Semantics.Exact.Scalar := ⟨.integer 0,⟨1,1⟩,.integer 0,⟨-1,1⟩⟩
  let matrix := fun (op : Operation) => op.contract.logical
  return matrix (.unary .unit .phaseEighth true) == ⟨1,1,[inv]⟩ &&
    matrix (.controlled .unit .phaseEighth) == ⟨2,2,[.one,.zero,.zero,z]⟩ &&
    matrix (.select .bit .hadamard .identity) == ⟨4,4,[
      s,.zero,s,.zero, .zero,.one,.zero,.zero,
      s,.zero,neg,.zero, .zero,.zero,.zero,.one]⟩ &&
    matrix .cnot == ⟨4,4,[
      .one,.zero,.zero,.zero, .zero,.zero,.zero,.one,
      .zero,.zero,.one,.zero, .zero,.one,.zero,.zero]⟩

private def named (a b : String) : SourceJudgment.Subject :=
  let text := Fixture.Contracts.entry.replace a b
  let packet := Usage.replaceBytes (decodePacket Fixture.Contracts.caller) a b
  ⟨SourceJudgment.profile,Fixture.Contracts.manifest,("main","main"),
    #[("main",text)],request packet⟩

private def source := named "Turn" "Turn"

private def prepare (s : SourceJudgment.Subject) : Option SourceUsage.Evidence := do
  let lower ← Usage.lowering s
  let d ← (SourceJudgment.derive s).toOption
  let trace ← (SourceUsage.read d lower.events).toOption
  return ⟨SourceUsage.profile,lower,trace.rows⟩

private def evidence (s : SourceJudgment.Subject) : Option SourceContracts.Evidence := do
  let e ← prepare s
  let usage ← (SourceUsage.check s e).toOption
  let goal ← (plan usage).toOption
  let rows ← (goal.tasks.mapM claim).toOption
  return ⟨SourceContracts.profile,"R_infty",e,goal.premises,rows⟩

private def different := named
  "expected(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(q) }"
  "expected(q: Q<Bit>) -> Q<Bit> { h(q)                   }"

private def other := named "reference(expected)" "reference(actual  )"

private def rejects (s : SourceJudgment.Subject) (e : SourceContracts.Evidence)
    (reason : SourceContracts.Failure) (domain := CoefficientParadigm.Paradigm.rInfinity) : Bool :=
  match SourceContracts.check s domain e with
  | .error actual => actual == reason
  | .ok _ => false

private def shape (e : SourceContracts.Evidence) : Bool := Id.run do
  let [formal,supply] := e.premises | return false
  let some actual := supply.supplier | return false
  let [_,impl,spec,step,_,_,_] := e.rows | return false
  return formal.supplier.isNone && supply.name == ("main","Turn") &&
    formal.name == supply.name && formal.reference == supply.reference &&
    supply.reference.provider == ("main","expected") && actual.provider == ("main","actual") &&
    impl.subject.role == .implementation 1 && spec.subject.role == .specification 2 &&
    step.subject.role == .application && step.subject.premise == some supply &&
    step.subject.active.event == 6 && step.axes == [[0],[1]] &&
    step.subject.operation == .controlled .bit .phaseEighth &&
    step.coefficients.length == 16 && step.coefficients[0]? != step.coefficients[5]?

-- Independently select the narrower domain on the same original R_infty input.
#guard Id.run do
  let some e := evidence source | return false
  return shape e && (SourceContracts.check source .rInfinity e).isOk &&
    (SourceContracts.check source .r3 {e with domain := "R_3"}).isOk &&
    rejects source e .coefficient .r3

#guard Id.run do
  let some e := evidence source | return false
  let mutate := fun f => ({e with rows := e.rows.modify 3 f} : SourceContracts.Evidence)
  let invalid := fun f => rejects source (mutate f) .invalid
  let corrupt := fun (c : Claim) => {c with subject := {c.subject with premise := none}}
  let wrong := fun (c : Claim) =>
    {c with interface := (Operation.controlled .bit .identity).contract}
  return rejects source {e with premises := e.premises.drop 1} .missing &&
    rejects source {e with premises := e.premises.take 1} .missing &&
    rejects source {e with rows := e.rows.eraseIdx 2} .missing &&
    invalid corrupt && invalid wrong && invalid (fun c => {c with axes := [[1],[0]]}) &&
    invalid (fun c => {c with coefficients := c.coefficients.set 5 (c.coefficients[0]?.getD "")})

-- A sixteenth root is a valid canonical R_infty coefficient. It is out of
-- domain for R_3, and unequal to the demanded eighth root even in R_infty.
#guard Id.run do
  let some e := evidence source | return false
  let root := "rinfty-sparse-v1\n1\n1 4 1 0\n"
  let insert := fun wire => ({e with rows := e.rows.modify 3 fun c =>
    {c with coefficients := c.coefficients.set 5 wire}} : SourceContracts.Evidence)
  return admits .rInfinity root && !admits .r3 root &&
    rejects source (insert root) .invalid &&
    rejects source {insert root with domain := "R_3"} .coefficient .r3 &&
    rejects source (insert "0.7071067811865475") .coefficient &&
    rejects source (insert (root ++ "\n")) .coefficient

-- Change only the unused reference declaration, preserving every byte
-- offset. The original stage 5 check still succeeds.
#guard Id.run do
  let some e := evidence source | return false
  let some u := prepare different | return false
  let .ok _ := SourceUsage.check different u | return false
  return rejects different {e with usage := u} .equation

-- Even when both providers have equal matrices, their identities matter.
#guard Id.run do
  let some e := evidence source | return false
  let some next := evidence other | return false
  return (SourceContracts.check other .rInfinity next).isOk &&
    e.rows.map (·.interface) == next.rows.map (·.interface) &&
    rejects other {next with premises := e.premises} .invalid &&
    rejects other {next with rows := e.rows} .invalid

-- Perturb the actual accepted steps. Each altered program must still
-- reconstruct successfully, and must fail the exact source equation.
#guard Id.run do
  let some e := evidence source | return false
  let .ok c := SourceContracts.check source .rInfinity e | return false
  let deps := dependencies c.usage.lowering.original.derivation.input
  let some task := c.expected.tasks[3]? | return false
  let [join,.pure (.applyUnitary input output [⟨[⟨0,true⟩],.contract [1] index false⟩]),split] :=
    task.program.operations | return false
  let changed := fun (program : Semantics.Observation.Program) =>
    ((Raw.BranchFunction.reconstruct deps program).run taskBudget).1.isOk &&
      !agrees deps {task with program}
  let step := fun controls axes adjoint =>
    changed {task.program with operations := [join,
      .pure (.applyUnitary input output [⟨controls,.contract axes index adjoint⟩]),split]}
  return step [⟨0,false⟩] [1] false && step [] [1] false &&
    step [⟨0,true⟩] [1] true && step [⟨1,true⟩] [0] false &&
    changed {task.program with outputs := task.program.outputs.reverse}

#guard Id.run do
  let some e := evidence Usage.operations | return false
  return (SourceContracts.check Usage.operations .rInfinity e).isOk &&
    e.rows.length == 24 && e.rows.any (fun c => c.axes == [[0],[]] &&
      c.subject.operation == .controlled .unit .phaseEighth && c.coefficients.length == 4) &&
    e.rows.any (fun c => c.axes == [[]] && c.subject.operation == .unary .unit .phaseEighth true &&
      c.coefficients.length == 1)

#guard Id.run do
  let some e := evidence Lowering.first | return false
  return (SourceContracts.check Lowering.first .rInfinity e).isOk && e.rows.length == 14 &&
    e.rows.any (fun c => c.subject.operation == .select .bit .hadamard .identity)

#guard Id.run do
  let some u := prepare Usage.scopes | return false
  let .ok _ := SourceUsage.check Usage.scopes u | return false
  return rejects Usage.scopes ⟨SourceContracts.profile,"R_infty",u,[],[]⟩ .unsupported

-- With one logical Unit port, erasing a phase still produces a valid
-- one-by-one unitary. The full equation must distinguish it from identity.
#guard Id.run do
  let some e := evidence Usage.operations | return false
  let .ok c := SourceContracts.check Usage.operations .rInfinity e | return false
  let deps := dependencies c.usage.lowering.original.derivation.input
  let some task := c.expected.tasks.find? (fun t =>
    t.subject.operation == .unary .unit .phaseEighth false &&
    t.subject.role matches .implementation _) | return false
  let [port] := task.program.inputs | return false
  let erased := {task.program with operations := [],outputs := [port.token]}
  let (.ok m,_) := (Raw.BranchFunction.reconstruct deps erased).run taskBudget | return false
  return port.wires.isEmpty && m == (Operation.unary .unit .identity false).contract.logical &&
    !agrees deps {task with program := erased}

#print axioms check_binding
#print axioms check_row
#print axioms check_coefficients
#print axioms check_exact
#print axioms controlled_scalar
end QleisliKernel.Tests.SourceJudgment.Contracts

namespace QleisliKernel.Tests.SourceJudgment.Bodies
open QleisliKernel.Protocol.SourceJudgment QleisliKernel.SourceTypes

/- Check additional complete original catalogues directly. These are
   tests of the source subjudgments, without an execution claim. -/
private inductive Result where
  | accepted | source | unsupported | ownership | access | provider | other
  deriving BEq

private def audit (declarations : String) : Result := Id.run do
  let text := "#![no_implicit_prelude]\n" ++ declarations ++
    "\npub observe fn main() -> Bit { measure_z(basis unit(()) as _ { 0 }) }"
  match ((GenericCatalogue.read #[("main",text)]).run exactWorkLimit).1 with
  | .error .request => return .source
  | .error _ => return .other
  | .ok c =>
    let .ok rows := Judgment.rows c | return .unsupported
    match SourceOwners.read c rows 2048 with
    | .error .ownership => return .ownership
    | .error .access => return .access
    | .error _ => return .other
    | .ok _ =>
      let .ok _ := SourceProviders.read c rows | return .provider
      return .accepted

private def ticket (decl : String) := audit ("struct Ticket { valid: Bit } " ++ decl)
private def pack (decl : String) := ticket ("struct Pack { inner: Ticket } " ++ decl)
private def capture (endAt result : String) :=
  ticket ("fn capture(t:Ticket)->Ticket{let x = for static i in 0.." ++ endAt ++
    " carry f = Ticket{valid:0} {yield t;};" ++ result ++ "}")

#guard audit "classical fn repeat(b:Bit)->(Bit,Bit){(b,b)}" == .accepted
#guard audit "classical fn twice(t:(Unit,(Bit,Bits<0>)))->((Unit,(Bit,Bits<0>)),(Unit,(Bit,Bits<0>))){(t,t)}" == .accepted
#guard audit "classical fn twice(t:(Unit,(Bit,Bits<7>)))->((Unit,(Bit,Bits<7>)),(Unit,(Bit,Bits<7>))){(t,t)}" == .accepted
#guard ticket "classical fn inspect(t:Ticket)->(Bit,Bit,Ticket){(t.valid,t.valid,t)}" == .accepted
#guard ticket "classical fn forward(t: Ticket)->Ticket{t} classical fn get(t:Ticket)->Bit{forward(t).valid}" == .accepted
#guard ticket "classical fn forward(t: Ticket)->Ticket{t} classical fn get(t:Ticket)->(Bit,Bit){(forward(t).valid,t.valid)}" == .ownership
#guard ticket "classical fn fresh(b:Bit)->Bit{Ticket {valid:b}.valid}" == .accepted
#guard ticket "classical fn inspect(t:Ticket)->(Ticket,Bit){(t,t.valid)}" == .ownership
#guard ticket "classical fn inspect(t:Ticket)->(Ticket,Ticket){(t,t)}" == .ownership
#guard ticket "classical fn twice(t:(Unit,(Bit,Ticket)))->((Unit,(Bit,Ticket)),(Unit,(Bit,Ticket))){(t,t)}" == .ownership
#guard ticket "fn pair(t:Ticket,u:Ticket)->Bit{0} fn call(t:Ticket)->Bit{pair(t,t)}" == .ownership
#guard ticket "fn hold(t:Ticket)->Ticket{let x = t; let y = x; y}" == .accepted
#guard pack "fn take(p:Pack)->(Bit,Pack){(p.inner.valid,p)}" == .accepted
#guard pack "fn take(p:Pack)->(Ticket,Pack){(p.inner,p)}" == .ownership
#guard audit "struct Empty {} classical fn twice(e:Empty)->(Empty,Empty){(e,e)}" == .ownership
#guard audit "struct Empty {} classical fn ignore(e:Empty)->Bit{0}" == .accepted
#guard audit "enum Flag { Ready } classical fn twice(e:Flag)->(Flag,Flag){(e,e)}" == .ownership
#guard audit "enum Flag { Ready } classical fn ignore(e:Flag)->Bit{0}" == .accepted
#guard audit "enum Flag { Ready, Used } classical fn twice(e:Flag)->(Flag,Flag){(e,e)}" == .ownership
#guard audit "enum Flag { Ready } fn inspect(e:Flag)->Flag{let p=match e { Flag::Ready => 0 };e}" == .ownership

-- Join by original binding identity. A move on one branch prevents use
-- after the join. A local shadow in that branch has a different identity.
#guard ticket "fn hold(t:Ticket,b:Bit)->Ticket{if b { t } else { t }}" == .accepted
#guard ticket "fn choose(t:Ticket,b:Bit)->Ticket{let p = if b { t } else { Ticket{valid:0} };p}" == .accepted
#guard ticket "fn choose(t:Ticket,b:Bit)->Bit{let p = if b { t } else { Ticket{valid:0} };t.valid}" == .ownership
#guard ticket "fn choose(t:Ticket,b:Bit)->Bit{let p = if b { let t = Ticket{valid:0}; t } else { Ticket{valid:0} };t.valid}" == .accepted
#guard ticket "fn bad[const n:Nat](t:Ticket)->(Ticket,Ticket){if static n == 0 { (t,Ticket{valid:0}) } else { (t,t) }}" == .ownership
#guard ticket "fn carry(t:Ticket)->Ticket{let x = for static i in 0..2 carry f = t {yield f;};x}" == .accepted
#guard capture "0" "t" == .accepted
#guard capture "1" "x" == .accepted
#guard capture "1" "t" == .ownership
#guard capture "2" "x" == .ownership
#guard ticket "fn hold(t:(Ticket,Q<Unit>))->Unit{let (_,q) = t; finish(q)}" == .accepted
#guard ticket "fn hold(t:(Ticket,Q<Unit>))->Unit{let (ticket,q) = t; ()}" == .source
#guard audit "unitary fn hold(q:Q<Unit>)->(Q<Unit>,Q<Unit>){(q,q)}" == .source
#guard audit "unitary fn hold(q:Q<Unit>)->Unit{()}" == .source

-- Effect ceiling, access lifetime and independent executable permissions.
#guard audit "observe fn hidden(q:Q<Bit>)->Unit{discard(q);()}" == .accepted
#guard audit "unitary fn hidden(q:Q<Bit>)->Unit{discard(q);()}" == .source
#guard audit "isometry fn alloc()->Q<Bit>{basis unit(()) as _ {0}}" == .accepted
#guard audit "unitary fn alloc()->Q<Bit>{basis unit(()) as _ {0}}" == .source
#guard audit "unitary fn grow(q:Q<Bit>)->Q<(Bit,Bit)>{basis q as b {(b,b)}}" == .source
#guard audit "unitary fn flip(q:excl Q<Bit>)->Unit{h(excl q);()}" == .accepted
#guard audit "unitary fn unreturned(q:excl Q<Bit>)->Q<Bit>{q}" == .source
#guard audit "unitary fn flip(q:ctrl Q<Bit>)->Unit{h(excl q);()}" == .access
#guard audit "unitary fn flip(q:Q<Bit>)->Q<Bit>{h(ctrl q);q}" == .access
#guard audit "unitary fn flip(q:Q<Bit>)->Q<Bit>{global_phase_eighth(ctrl q);q}" == .accepted
#guard audit "unitary fn bad[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>{U(q)}" == .source
#guard audit "unitary fn bad[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){adjoint(U)(q)}" == .source
#guard audit "unitary fn bad[const U:Op<Bit>](c:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>) requires Applicable(U){controlled(U)(c,q)}" == .source

private def meaning (decl : String) :=
  audit ("unitary fn keep(q:Q<Bit>)->Q<Bit>{q} meaning Identity:Bit=reference(keep); " ++ decl)
-- A direct reference now reaches the pending stage 6 obligation.
#guard meaning "unitary fn ok[const U:Op<Bit,Identity>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)}" == .accepted
#guard meaning "meaning Twice:Bit=compose(Identity,Identity);" == .unsupported
#guard meaning "unitary fn bad[const U:Op<Bit,Identity>](q:Q<Bit>)->Q<Bit>{U(q)}" == .source
#guard meaning "unitary fn bad[const U:Op<Bit,Identity>](q:Q<Bit>)->Q<Bit>{adjoint(U)(q)}" == .source
#guard meaning "unitary fn bad[const U:Op<Bit,Identity>](c:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){controlled(U)(c,q)}" == .source

private def dormant (decl : String) :=
  audit (decl ++ " unitary fn apply[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)} " ++
    "unitary fn caller(q:Q<Bit>)->Q<Bit>{apply[over](q)}")
#guard dormant "observe fn over(q:Q<Bit>)->Q<Bit>{h(q)}" == .accepted
#guard dormant "unitary fn over(q:Q<Bit>)->Q<Bit>{let q=h(q);h(q)}" == .provider

end QleisliKernel.Tests.SourceJudgment.Bodies
