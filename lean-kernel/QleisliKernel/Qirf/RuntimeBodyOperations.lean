import QleisliKernel.Qirf.RuntimeArmDutyCoverage
import QleisliKernel.Qirf.RuntimeSelectionSteps

/-! Reconcile the complete original Meaning queue after the native body
traversal. Keep the initial assessments and each unresolved original position.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.RuntimeBodyOperations
open QleisliKernel Finite SourceTypes

structure Checked {artifact owner name arguments request}
    (prepared : Prepared artifact owner name arguments request) (order : Array Nat) (runtime : RuntimeFamily.Request)
    extends Traversed prepared order runtime where
  beforeTraversal : SourceBudget
  traversed : RuntimeInterval.Computed (traverse prepared order runtime beforeTraversal) toTraversed
  selections : RuntimeSelectionSteps.Checked toTraversed.checked.result
  selectionsRead : RuntimeInterval.Computed (RuntimeSelectionSteps.readResult toTraversed.checked.result) selections
  coverage : RuntimeArmDutyCoverage.Report toTraversed (List.finRange prepared.source.pending.entries.length)
  reconciled : RuntimeInterval.Computed (RuntimeArmDutyCoverage.read toTraversed) coverage
  afterCoverage : SourceBudget

def read {artifact owner name arguments request}
    (prepared : Prepared artifact owner name arguments request) (order : Array Nat) (runtime : RuntimeFamily.Request)
    (sourceBudget : SourceBudget := .shared) :
    WorkM (Checked prepared order runtime) := do
  let body ← NaturalAffine.witness (traverse prepared order runtime sourceBudget)
  let selections ← NaturalAffine.witness (RuntimeSelectionSteps.readResult body.val.checked.result)
  let (coverage,afterCoverage) ← body.val.afterLinks.run <| NaturalAffine.witness (RuntimeArmDutyCoverage.read body.val)
  return ⟨body.val,sourceBudget,by with_reducible exact body.property,selections.val,by with_reducible exact selections.property,
    coverage.val,by with_reducible exact coverage.property,afterCoverage⟩

end QleisliKernel.Qirf.RuntimeBodyOperations
