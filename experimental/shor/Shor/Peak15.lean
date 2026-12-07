import Shor.Factorization

namespace Shor.Peak15

/-- The support for a=2, Q=256 in the separate exact distribution check.
This module proves the decoder table, not the probability law. -/
def peaks : List Nat := [0,64,128,192]

def decode (y : Nat) : Option (List Nat) :=
  (certified 15 (.split 2 y 256 14 .leaf .leaf)).map Subtype.val

theorem table : peaks.map decode = [none, some [3,5], none, some [3,5]] := by decide

theorem successful_peaks : peaks.filter (fun y => (decode y).isSome) = [64,192] := by
  decide

#print axioms table
#print axioms successful_peaks
end Shor.Peak15
