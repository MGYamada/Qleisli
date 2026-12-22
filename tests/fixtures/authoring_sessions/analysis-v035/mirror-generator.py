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


def modules(rows):
    # Each pair is a tensor in low, high order. Qleisli runs right to left
    # through a matrix product. Both copies of a mutated layer must change.
    seq = list(reversed(rows + ["XX", "ZZ"] + rows[::-1] + ["XX", "ZZ"]))
    out = ["use std::gate::{x, z, id};"]
    signature = "(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {"
    def gate(g, arg):
        return "id[type(Bit)](" + arg + ")" if g == "I" else g.lower() + "(" + arg + ")"
    for pair in sorted(set(seq)):
        out.extend(["pub unitary fn layer_" + pair.lower() + signature,
                    f"    ({gate(pair[0], 'a')}, {gate(pair[1], 'b')})", "}"])
    def compose(name, calls):
        out.append(name + signature)
        out.extend(f"    let (a, b) = {call}(a, b);" for call in calls[:-1])
        out.extend(["    " + calls[-1] + "(a, b)", "}"])
    yield "gates", out
    chunks, imports = [], ["use gates::layer_xx;", "use gates::layer_zz;"]
    for i in range(0, len(rows), 128):
        calls = ["layer_" + p.lower() for p in rows[i:i+128]]
        out = [f"use gates::{call};" for call in sorted(set(calls))]
        names = []
        for j in range(0, len(calls), 16):
            name = f"chunk_{i+j}"
            compose("pub unitary fn " + name, calls[j:j+16])
            imports.append(f"use part_{i}::{name};")
            names.append(name)
        yield f"part_{i}", out
        chunks.extend(names)
    out = imports
    compose("unitary fn half", chunks)
    out.extend(["unitary fn packed(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {",
                "    let (a, b) = split(q);",
                "    let (a, b) = half(a, b);",
                "    join(a, b)", "}",
                "unitary fn mirror" + signature,
                "    split(adjoint(packed)(join(a, b)))", "}"])
    compose("pub unitary fn circuit", ["layer_zz","layer_xx","half","layer_zz","layer_xx","mirror"])
    yield "main", out


def generate(where):
    for case in ["four", "positive", "negative"]:
        root = where / case
        root.mkdir(parents=True, exist_ok=True)
        rows = layers(case)
        for name, lines in modules(rows):
            (root / f"{name}.qli").write_text("\n".join(lines) + "\n")
        (root / "Qlirgo.toml").write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
        (where / f"{case}.layers").write_text(" ".join(rows) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("where", type=Path)
    generate(parser.parse_args().where)
