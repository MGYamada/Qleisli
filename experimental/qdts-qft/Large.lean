/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Fourier

open QDTS.Fourier QDTS.Triangular

/-- Build the full gate list and check counts, maximum exponent and routing in the VM.
The theorem itself never calls this benchmark. -/
def main : IO Unit := do
  let n := 2048
  let start ← IO.monoMsNow
  let a := project n (qft n)
  let (hs, cs, depth) := a.gates.foldl (fun (h,c,d) g => match g with
    | .h _ => (h+1,c,d)
    | .cp _ _ _ e => (h,c+1,max d e)) (0,0,0)
  unless hs == n && cs == n*(n-1)/2 && depth == n &&
      a.outputs == (List.range n).reverse do throw (IO.userError "bad structural counts")
  IO.println s!"n={n} H={hs} CP={cs} maxExponent={depth} outputs={a.outputs.length} elapsedMs={(← IO.monoMsNow) - start}"
