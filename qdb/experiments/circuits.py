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


def alphabet(rows):
    """Give each gate pair exactly one call in a small ordinary source."""
    sig = "(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) {"
    gates = {"I": "id[type(Bit)]", "X": "x", "Z": "z", "H": "h"}
    pairs = sorted(set(rows + ["XX", "ZZ"]))
    lines = ["use std::gate::{x, z, id};"]
    for a, b in pairs:
        lines.extend([f"unitary fn g{a}{b}" + sig,
                      f"    ({gates[a]}(a), {gates[b]}(b))", "}"])
    lines.append("pub unitary fn alphabet" + sig)
    lines.extend(f"    let (a, b) = g{p}(a, b);" for p in pairs[:-1])
    lines.extend([f"    g{pairs[-1]}(a, b)", "}"])
    return pairs, "\n".join(lines) + "\n"


def assemble(graph, pairs, rows):
    """Build an untrusted experiment IR, not a source-preservation claim.

    Give calls a common two-port frame. Each adapter renames owners only.
    Both the complete new graph and the composition request go through the
    native kernel. The independent QDB goal is the identity in this basis.
    """
    defs, meanings, proofs = (graph[k] for k in ("definitions", "meanings", "proofs"))
    root = defs.pop()
    meanings.pop()
    base = proofs.pop()
    calls = root["body"]["children"]
    side = root["interface"]["inputs"]
    encoding = base["input_encoding"]

    def node(inp, out, ie, oe, body, children):
        i = len(defs)
        record = dict(interface=dict(inputs=inp, outputs=out), body=body)
        defs.append(dict(record, effect="unitary"))
        meanings.append(record)
        proofs.append(dict(base, rule=dict(tag=body["tag"]), premises=children,
                           implementation=i, meaning=i, input_encoding=ie, output_encoding=oe))
        return i

    def compose(indices):
        return node(side, side, encoding, encoding,
                    dict(tag="sequence", children=indices), indices)

    perm = dict(tag="rewire", permutation=dict(axes=[0, 1], owners=[0, 1], classical=[]))
    table = {}
    for pair, call in zip(pairs, calls, strict=True):
        port = defs[call]["interface"]
        pf = proofs[call]
        pre = node(side, port["inputs"], encoding, pf["input_encoding"], perm, [])
        post = node(port["outputs"], side, pf["output_encoding"], encoding, perm, [])
        table[pair] = compose([pre, call, post])
    # QPTL denotes seq(first, second) by second * first.
    word = rows + ["XX", "ZZ"] + rows[::-1] + ["XX", "ZZ"]
    order = [table[p] for p in reversed(word)]
    entry = compose(order)
    graph["entry"] = dict(implementation=entry, proof=entry)
    return dict(format="qleisli.hierarchy-request", version=1, profile=graph["profile"],
                kind="equation", effect="unitary", interface=defs[entry]["interface"],
                meanings=meanings, entry=entry)


def generate(where, binary):
    import json
    import subprocess
    import tempfile
    where.mkdir(parents=True, exist_ok=True)
    (where/"Qlirgo.toml").write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
    for case in ["four", "positive", "negative"]:
        rows = layers(case)
        pairs, text = alphabet(rows)
        source = where/f"{case}.qli"
        source.write_text(text)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"alphabet.json"
            subprocess.run([binary, "emit-proposal", "--module=main=" + str(source),
                            "--entry=main::alphabet", "--ir-profile=hierarchy",
                            "--output=" + str(path)], check=True)
            template = path.read_bytes()
        (where/f"{case}.layers").write_text(" ".join(rows) + "\n")
        graph = json.loads(template)
        request = assemble(graph, pairs, rows)
        for name, obj in [("ir", graph), ("request", request)]:
            (where/f"{case}.{name}").write_text(json.dumps(obj, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("where", type=Path)
    parser.add_argument("--binary", type=Path, default=Path("target/debug/qleisli"))
    args = parser.parse_args()
    generate(args.where, args.binary)
