#!/usr/bin/env python3
"""Replay the direct artifact walk with the verified Fourier word comparison."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import replay

original_lean_cases = replay.lean_cases


def lean_cases(cases, traversal):
    if traversal != "direct":
        raise ValueError("the verified comparison replay uses the direct walk")
    source = original_lean_cases(cases, traversal)
    prefix, rest = source.split("private def checkWord", maxsplit=1)
    _, suffix = rest.split("private def inspect", maxsplit=1)
    checker = """private def wordEvent : PhaseEvent → FourierWord.Event
  | .h _ axis => .hadamard axis
  | .phase a b j k => .controlledPhase a b j k

private def checkWord (width : Nat) (gates : Array PhaseEvent) : Except Error (List Nat) := do
  let _ ← FourierWord.check width (gates.map wordEvent) (FourierWord.work gates.size)
  return gates.foldl (fun leaves gate => match gate with
    | .h leaf _ => leaf :: leaves
    | .phase .. => leaves) []

"""
    source = prefix + checker + "private def inspect" + suffix
    charge = "8 * (1+state.gates.size)^2"
    assert source.count(charge) == 1
    source = source.replace(charge, "FourierWord.work state.gates.size")
    return "import QleisliKernel.Hierarchical.FourierWord\n" + source


if __name__ == "__main__":
    replay.lean_cases = lean_cases
    replay.main()
