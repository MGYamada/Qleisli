import Shor.OrderTests
open Shor.Cyclo Shor.Cyclo.Tests

-- Extra executable regression. No compiled result is used as a proof.
def main : IO Unit := do
  let p := probabilityWord 3 3 2 2
  unless RealWord.lessEq p half && RealWord.lessEq half p && checkBound 3 3 2 2 do
    throw (IO.userError "N=3, Q=16 failed")
  IO.println "N=3, a=2, r=2, Q=16: P=1/2 and 16*r*P >= phi(r)"
