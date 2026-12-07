import Shor.Discrete
import Shor.FactorizationTests
import Shor.Peak15

namespace Shor.Tests
open Gates

-- Order 1 and the y=0 policy. The two decoders intentionally differ here.
example : postprocess 15 1 256 0 = 1 := by decide
example : measuredCandidates 0 256 14 = [] := by decide
example : (0,1) ∈ cfPairs 257 0 256 0 1 1 0 := by decide
example : (1,6) ∈ cfPairs 513 85 512 0 1 1 0 := by decide
example : (5,6) ∈ cfPairs 513 427 512 0 1 1 0 := by decide
example : goodBins 512 6 = [85,427] := by decide
example : goodBins 256 4 = [64,192] := by decide
set_option maxRecDepth 4096 in
example : postprocess 21 2 512 85 = 6 := by decide
set_option maxRecDepth 4096 in
example : postprocess 21 2 512 427 = 6 := by decide
example : factorFromMeasurement 21 2 (yNear 512 6 1) 512 20 = some (7,3) :=
  factorFromMeasurement_near (r:=6) (d:=1) (by decide) ((checkOrder_iff 21 2 6).mp (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : (modAdd 3 5 4 true).run (cell 3 4 false) = cell 3 3 false := by decide
example : (modAdd 3 5 4 false).run (cell 3 3 false) = cell 3 3 false := by decide
example : ((modAdd 3 5 4 false).run (cell 3 5 false)).2 = true := by decide
example : (modExpG 4 15 2 8 3 2).run (state 4 1 0 false) = state 4 8 0 false := by
  exact modExpG_apply (by decide) (by decide) (by decide) (by decide)
example : (centerSum2 5,centerSum2 6) = (12,18) := by decide
end Shor.Tests
