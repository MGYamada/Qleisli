import QleisliKernel.Hierarchical.FourierWord

/-! Small closed word checks for exact phases and Hadamard ordering.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Tests.FourierWord
open Hierarchical.FourierWord

private def textbook : Array Event :=
  #[.hadamard 2,.controlledPhase 0 2 1 3,.controlledPhase 1 2 1 2,
    .hadamard 1,.controlledPhase 0 1 1 2,.hadamard 0]

-- The 0/2 phase crosses H on 1. The other changes preserve the exact turn.
private def commuting : Array Event :=
  #[.hadamard 2,.controlledPhase 2 1 2 3,.hadamard 1,
    .controlledPhase 0 2 2 4,.controlledPhase 1 0 1 2,.hadamard 0]

#guard (check 3 textbook (work 6)).toOption == some (work 6)
#guard (check 3 commuting (work 6)).toOption == some (work 6)
#guard check 3 commuting (work 6 - 1) matches .error .limit

-- Crossing H on either involved axis changes the action.
#guard check 3 (commuting.setIfInBounds 3 (.hadamard 0)
  |>.setIfInBounds 5 (.controlledPhase 0 2 2 4)) (work 6) matches .error .contract
#guard check 3 (textbook.setIfInBounds 1 (.controlledPhase 0 2 3 4))
  (work 6) matches .error .contract
#guard check 3 (textbook.setIfInBounds 1 (.controlledPhase 1 2 1 2))
  (work 6) matches .error .contract

-- Exercise the complete maximum word count without building a dense matrix.
#guard (check 8 (staircase 8).toArray (work 36)).toOption == some (work 36)
#guard check 9 #[] (work 36) matches .error .limit

end QleisliKernel.Tests.FourierWord
