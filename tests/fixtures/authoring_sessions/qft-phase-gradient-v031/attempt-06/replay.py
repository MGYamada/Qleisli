#!/usr/bin/env python3
"""Measure two diagnostic QFT traversals over actual ordinary hierarchy proposals."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT / "scripts"))
import probe_hierarchical_qft_cost as render
from current_source_fixtures import current_source_file
from test_hierarchical_artifact import build_and_run

MODULES = {
    "measurement": "corpus/sized/measured_qpe/measurement.qli",
    "initialization": "corpus/sized/measured_qpe/initialization.qli",
    "readout": "corpus/sized/measured_qpe/readout.qli",
    "estimation": "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qpe/estimation.qli",
    "preparation": "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qpe/preparation.qli",
    "evolution": "corpus/sized/qualtran_qpe/evolution.qli",
}
QPE_WIDTHS = [(1, 4), (2, 4), (4, 4), (5, 3), (8, 2), (1, 6), (1, 8)]


def write_modules(directory):
    for name, path in MODULES.items():
        source = current_source_file((ROOT / path).resolve()).read_text()
        if name == "estimation":
            assert source.count("use fourier::fourier;") == source.count("fourier[m]") == 1
            source = source.replace("use fourier::fourier;", "use std::transform::qft;")
            source = source.replace("fourier[m]", "qft[m]")
        (directory / f"{name}.qli").write_text(source)


def proposal(cli, directory, entry, modules, arguments):
    output = directory / "proposal.json"
    output.unlink(missing_ok=True)
    command = [str(cli), "--format=json", "emit-proposal", f"--entry={entry}",
               "--ir-profile=hierarchy", f"--output={output}", *arguments]
    command += [f"--module={name}={path}" for name, path in modules.items()]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=60)
    assert result.returncode == 0, (command, result.stdout, result.stderr)
    return json.loads(output.read_bytes())


def output_index(graph):
    return graph["entry"]["implementation"]


def qft_cases(cli, directory, source):
    path = directory / source
    copy2(HERE / source, path)
    widths = range(1, 9) if source == "forward.qli" else [4]
    for n in widths:
        graph = proposal(cli, directory, "main::forward", {"main": path}, [f"--nat=n={n}"])
        name = f"std-{n}" if source == "forward.qli" else "wrong-route"
        yield name, graph, output_index(graph), n


def qpe_cases(cli, directory):
    write_modules(directory)
    modules = {name: directory / f"{name}.qli" for name in MODULES}
    for n, m in QPE_WIDTHS:
        instrument = proposal(cli, directory, "measurement::qpe", modules,
                              [f"--nat=n={n}", f"--nat=m={m}", "--operation=U=evolution::evolve",
                               f"--operation-nat=U.n={n}", "--operation-nat=U.j=1",
                               "--operation-nat=U.d=3"])
        graph = instrument["circuit"]
        [forward] = [row["body"]["definition"] for row in graph["definitions"]
                     if row["body"]["tag"] == "inverse"]
        yield f"qpe-{n}-{m}", graph, forward, m


def definition_index(graph, tag):
    return next(i for i, row in enumerate(graph["definitions"]) if row["body"]["tag"] == tag)


def bodies(graph, index):
    proof = next(row for row in graph["proofs"] if row["implementation"] == index)
    return [graph["definitions"][index]["body"], graph["meanings"][proof["meaning"]]["body"]]


def phase_cases(original):
    index = definition_index(original, "dyadic_phase")
    changed = deepcopy(original)
    for body in bodies(changed, index):
        body["j"] = 0
    yield "wrong-phase", changed, output_index(changed), 4
    alias = deepcopy(original)
    for body in bodies(alias, index):
        body["j"] *= 2
        body["k"] += 1
    yield "equivalent-phase", alias, output_index(alias), 4


def serialized(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def negative_hadamard(original):
    graph = deepcopy(original)
    leaf, meaning = bodies(graph, definition_index(graph, "leaf"))
    packet = json.loads(leaf["program"])
    [gate] = packet["programs"][0]["operations"]
    packet["programs"][0]["operations"] = [{
        "tag": "apply_unitary", "input": gate["input"], "output": gate["output"],
        "steps": [
            {"controls": [], "action": {"tag": "hadamard", "target": 0}},
            {"controls": [], "action": {"tag": "monomial", "indices": [0],
                                        "permutation": [0, 1], "phases": [4, 4]}},
        ],
    }]
    leaf["program"] = serialized(packet)
    matrix = json.loads(meaning["description"])
    for cell in matrix["entries"]:
        cell[1]["numerator"] = str(-int(cell[1]["numerator"]))
    meaning["description"] = serialized(matrix)
    return "wrong-h-global-phase", graph, output_index(graph), 4


def configure_renderer():
    original_body = render.body
    structural = {
        "pack_unit": "packUnit",
        "unpack_unit": "unpackUnit",
        "pack_empty_bits": "packEmptyBits",
        "unpack_empty_bits": "unpackEmptyBits",
    }

    def body(value):
        if value["tag"] == "inverse":
            return f'.inverse {value.get("definition", value.get("child"))}'
        if value["tag"] == "structural" and value["operation"]["tag"] in structural:
            return f'.structural .{structural[value["operation"]["tag"]]}'
        return original_body(value)

    def side(value):
        assert not value["classical"]
        def atom(data):
            return {"unit": ".unit", "bit": ".bit"}.get(data["tag"]) or f'.bits {data["width"]}'
        def port(data):
            basis = render.array(atom(item) for item in data["basis"])
            return f'⟨{data["owner"]},{basis},{render.array(data["axes"])}⟩'
        return f'⟨{render.array(port(item) for item in value["quantum"])},#[]⟩'

    render.body = body
    render.side = side


def cached_plan(graph, index, terminals):
    definitions = graph["definitions"]
    seen, order, atoms = set(), [], []
    def visit(i):
        if i in seen:
            return
        seen.add(i)
        body = definitions[i]["body"]
        tag = body["tag"]
        if tag in terminals:
            atoms.append(i)
        elif tag == "sequence":
            for child in body["children"]:
                visit(child)
        elif tag == "tensor":
            visit(body["left"])
            visit(body["right"])
        else:
            assert tag in {"rewire", "structural"}, tag
        order.append(i)
    visit(index)
    selectors = [f'⟨{i},{render.interface(definitions[i]["interface"])}⟩' for i in atoms]
    return f'⟨{index},{render.array(selectors)},{render.array(order)}⟩', atoms


def lean_cases(cases, traversal):
    definitions = []
    for i, (name, graph, index, width) in enumerate(cases):
        rendered = render.artifact(graph)
        if traversal == "direct":
            call = f'reportFast "{name}" ({rendered}) {index} {width}'
        else:
            outer, atoms = cached_plan(graph, index, {"leaf", "control"})
            controls = [graph["definitions"][i]["body"] for i in atoms
                        if graph["definitions"][i]["body"]["tag"] == "control"]
            plans = [cached_plan(graph, body["definition"], {"dyadic_phase"})[0]
                     for body in controls]
            call = f'report "{name}" ({rendered}) ({outer}) ({render.array(plans)}.toList)'
        definitions.append(f"def case{i} : IO Unit := {call}\n")
    calls = "".join(f"  case{i}\n" for i in range(len(cases)))
    return (HERE / "Trace.lean").read_text() + "\n" + "".join(definitions) + "\ndef main : IO Unit := do\n" + calls


def verify_rows(output, traversal):
    rows = dict(line.split("|", 1) for line in output.splitlines() if "|" in line)
    widths = {f"std-{n}": n for n in range(1, 9)}
    if traversal == "cached":
        assert rows.pop("std-8").endswith(".limit")
        del widths["std-8"]
    else:
        for name, result in [
            ("wrong-phase", ".contract"),
            ("wrong-route", ".contract"),
            ("wrong-h-global-phase", "phase-fixed-h|QleisliKernel.Finite.Error.equation"),
            ("qpe-1-6", "Error.limit,"),
            ("qpe-1-8", "Error.limit,"),
        ]:
            assert rows.pop(name).endswith(result), name
        widths.update({f"qpe-{n}-{m}": m for n, m in QPE_WIDTHS if m <= 4})
        widths["equivalent-phase"] = 4
    assert rows.keys() == widths.keys()
    for name, width in widths.items():
        typing, traversal_work, total, exact_work, hadamards = map(int, rows[name].split("|"))
        assert total == typing + traversal_work and traversal_work > 0
        assert exact_work > 0 and hadamards == width
        if traversal == "cached" and width == 7:
            assert total > 2_000_000
        else:
            assert total <= 2_000_000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--traversal", choices=["direct", "cached"], default="direct")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    cli = args.cli.resolve()
    configure_renderer()
    with TemporaryDirectory(prefix="qleisli-qft-word-") as temporary:
        directory = Path(temporary)
        (directory / "Qlirgo.toml").write_text('schema-version = 2\n[qrate]\nedition = "2026"\n')
        cases = list(qft_cases(cli, directory, "forward.qli"))
        if args.traversal == "direct":
            original = cases[3][1]
            cases.extend(phase_cases(original))
            cases.extend(qft_cases(cli, directory, "wrong_route.qli"))
            cases.append(negative_hadamard(original))
            cases.extend(qpe_cases(cli, directory))
        source = lean_cases(cases, args.traversal)
    commands, binary_sha256 = build_and_run(source)
    output = commands[-1]["stdout"]
    verify_rows(output, args.traversal)
    if args.record:
        record = {
            "traversal": args.traversal,
            "driver_sha256": sha256(source.encode()).hexdigest(),
            "binary_sha256": binary_sha256,
            "transcript": output,
        }
        args.record.write_text(json.dumps(record, indent=2) + "\n")
    print(output, end="")


if __name__ == "__main__":
    main()
