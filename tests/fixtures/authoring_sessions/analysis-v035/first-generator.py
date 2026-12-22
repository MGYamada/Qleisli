"""Reproducible inputs for the finite QDB experiments, in matrix product order."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
from itertools import product
from pathlib import Path
from random import Random


def layers(case):
    if case == "four":
        return ["HZ", "XZ", "ZZ", "HZ"]
    pairs = ["".join(p) for p in product("HXZ", repeat=2)]
    rng = Random(457)
    result = [rng.choice(pairs) for _ in range(768)]
    assert result[384] == "XH"
    if case == "negative":
        result[384] = "IH"
    return result


def source(rows):
    # Each pair is a tensor in low, high order. Qleisli runs right to left
    # through a matrix product. Both copies of a mutated layer must change.
    seq = list(reversed(rows + ["XX", "ZZ"] + rows[::-1] + ["XX", "ZZ"]))
    out = ["use std::gate::{x, z, id};"]
    signature = "(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {"
    def gate(g, arg):
        return "id[Bit](" + arg + ")" if g == "I" else g.lower() + "(" + arg + ")"
    for pair in sorted(set(seq)):
        out.extend(["unitary fn layer_" + pair.lower() + signature,
                    f"    ({gate(pair[0], 'a')}, {gate(pair[1], 'b')})", "}"])
    def compose(name, calls):
        out.append(name + signature)
        out.extend(f"    let (a, b) = {call}(a, b);" for call in calls[:-1])
        out.extend(["    " + calls[-1] + "(a, b)", "}"])
    chunks = []
    for i in range(0, len(seq), 32):
        name = f"chunk_{i}"
        compose("unitary fn " + name, ["layer_" + p.lower() for p in seq[i:i+32]])
        chunks.append(name)
    compose("pub unitary fn circuit", chunks)
    return "\n".join(out) + "\n"


def generate(where):
    for case in ["four", "positive", "negative"]:
        root = where / case
        root.mkdir(parents=True, exist_ok=True)
        rows = layers(case)
        (root / "main.qli").write_text(source(rows))
        (root / "Qlirgo.toml").write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
        (where / f"{case}.layers").write_text(" ".join(rows) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("where", type=Path)
    generate(parser.parse_args().where)
