import Shor.Factorization

namespace Shor.Tests

def once (a y Q bound : Nat) : Trace := .split a y Q bound .leaf .leaf

example : run 0 .leaf = none := by decide
example : run 1 .leaf = some [] := by decide
example : run 7 .leaf = some [7] := by decide
example : run 15 .leaf = none := by decide
example : run 15 (once 2 64 256 14) = some [3,5] := by decide
example : run 15 (once 2 128 256 14) = none := by decide
example : run 21 (once 2 85 512 20) = some [7,3] := by decide
example : run 21 (once 8 2 4 20) = some [7,3] := by decide
example : run 21 (once 8 1 4 20) = none := by decide
example : run 35 (once 6 2 4 34) = some [5,7] := by decide

-- 29² = 1 (mod 105). A valid first split still has a composite child.
example : factorFromMeasurement 105 29 2 4 104 = some (7,15) := by decide
example : run 105 (once 29 2 4 104) = none := by decide
def t105 : Trace := .split 29 2 4 104 .leaf (once 2 64 256 14)
example : run 105 t105 = some [7,3,5] := by decide
example : (certified 105 t105).map Subtype.val = some [7,3,5] := by decide
def factors105 : Factorization 105 := ⟨[7,3,5], run_sound (t := t105) (by decide)⟩
-- Preserve multiplicity. The left child 6 splits into 2 and 3.
def t12 : Trace := .split 7 2 4 11 (once 5 2 4 5) .leaf
example : run 12 t12 = some [2,3,2] := by decide
example : (checkedSplit 105 29 2 4 104).map Subtype.val = some (7,15) := by decide
example : (certified 15 (once 2 128 256 14)).isSome = false := by decide

#print axioms factors105
end Shor.Tests
