"""Untrusted projection of a freshly native-checked hierarchical graph.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import sys
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("unsupported graph or inconsistent wire layout")


def project(graph, n):
    nodes = graph["definitions"]
    gates = []

    def ports(i, side):
        interface = nodes[i]["interface"][side]
        require(not interface["classical"])
        return interface["quantum"]

    def axes(i, side):
        return [k for port in ports(i, side) for k in port["axes"]]

    def visit(i, wires, control=None):
        # Physical labels may be local to a definition. Carry the caller's
        # wires through actual take/put, permutations and tensor partitions.
        require(nodes[i]["effect"] == "unitary")
        require(len(wires) == len(axes(i, "inputs")))
        b = nodes[i]["body"]
        match b["tag"]:
            case "sequence":
                for child in b["children"]:
                    wires = visit(child, wires, control)
            case "tensor":
                k = len(axes(b["left"], "inputs"))
                wires = visit(b["left"], wires[:k], control) + visit(b["right"], wires[k:], control)
            case "control":
                require(control is None and b["polarity"] is True)
                wires = wires[:1] + visit(b["definition"], wires[1:], wires[0])
            case "rewire":
                perm = b["permutation"]["axes"]
                require(sorted(perm) == list(range(len(wires))))
                wires = [wires[j] for j in perm]
            case "structural":
                op = b["operation"]
                j = op["position"]
                require(len(wires) == op["width"] and 0 <= j < len(wires))
                if op["tag"] == "take_bit":
                    wires = [wires[j]] + wires[:j] + wires[j+1:]
                else:
                    require(op["tag"] == "put_bit")
                    wires = wires[1:j+1] + wires[:1] + wires[j+1:]
            case "leaf":
                leaf = json.loads(b["program"])
                require(control is None and len(wires) == 1 and leaf["root"] == 0)
                program, = leaf["programs"]
                op, = program["operations"]
                require(op["tag"] == "gate" and op["gate"] == "h")
                gates.append(f".h {wires[0]}")
            case "dyadic_phase":
                require(control is not None and len(wires) == 1)
                m, d = b["j"], b["k"]
                require(all(type(v) is int and v >= 0 for v in (m, d)))
                gates.append(f".cp {control} {wires[0]} {m} {d}")
            case _:
                raise ValueError(b["tag"])
        require(len(wires) == len(axes(i, "outputs")))
        return wires

    entry = graph["entry"]["implementation"]
    for side in ("inputs", "outputs"):
        port, = ports(entry, side)
        require(port["basis"] == [{"tag": "bits", "width": n}])
    require(axes(entry, "inputs") == list(range(n)))
    outputs = visit(entry, list(range(n)))
    require(outputs == axes(entry, "outputs"))
    return f"⟨{n}, [{', '.join(gates)}], {outputs}⟩"


def main(directory):
    print("import Tests\nopen QDTS.Fourier QDTS.Triangular")
    for n in range(1, 6):
        artifact = project(json.loads((directory / f"{n}.json").read_bytes()), n)
        print(f"def actual{n} : Artifact := {artifact}")
        print(f"theorem graph{n} : actual{n} = project {n} (qft {n}) ∧ Verify {n} (qft {n}) :=")
        print(f"  bound_meaning {n} actual{n} (by decide)")
        print(f"example : bounded actual{n} = true := by cbv")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
