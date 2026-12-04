#!/usr/bin/env python3
"""Replay the Lean kernel's original-body Fourier walk on ordinary artifacts."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import replay

original_lean_cases = replay.lean_cases


def lean_cases(cases, traversal):
    if traversal != "direct":
        raise ValueError("the checked route replay uses the direct walk")
    source = original_lean_cases(cases, traversal)
    prefix, rest = source.split("structure WalkState where", maxsplit=1)
    _, suffix = rest.split("def reportFast", maxsplit=1)
    checker = """private def fast (artifact : Artifact) (root width available : Nat) :
    Except Error (Nat × List Nat) := do
  let checked ← FourierRoute.inspect artifact root width available
  return (checked.visits,checked.gates.toList.filterMap FourierRoute.Gate.leaf)

"""
    return "import QleisliKernel.Hierarchical.FourierRoute\n" + prefix + checker + "def reportFast" + suffix


if __name__ == "__main__":
    replay.lean_cases = lean_cases
    replay.main()
