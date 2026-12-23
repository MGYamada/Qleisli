"""Reconstruct a trace from the same fixed sources as the embedded QDB worker."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import json
from pathlib import Path
import tomllib
import types

import circuits
import survey

ROOT = Path(__file__).resolve().parents[2]
RELEASE = tomllib.loads((ROOT/"Cargo.toml").read_text())["package"]["version"]
PIN = json.loads((ROOT/"qdb/macos-arm64.json").read_bytes())
PARTS = ("environment", "search", "proof", "provider", "worker")
SOURCE = "\n".join((ROOT/f"qdb/{name}.py").read_text() for name in PARTS)
# Only the five repository sources are executable. Never execute an archive,
# a supplied Lean term, or any text from a proposal or a previous receipt.
worker = types.ModuleType("embedded_qdb")
exec(compile(SOURCE, "embedded_qdb", "exec"), worker.__dict__)
WORKER_SHA = worker.digest(SOURCE)
BINDING = ("obligation", "obligation_sha256", "environment", "worker_sha256")
OUTCOME = ("evidence", "status", "reason", "witness", "axioms")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"duplicate field in {path.name}")
        return obj

    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def report(path, mode):
    data = read(path)
    require(type(data) is dict and data.keys() == {"draft_version", "tool", "outcome", "result"}
            and data["tool"] == "qdb" and type(data["draft_version"]) is int
            and data["draft_version"] == 1, f"invalid envelope in {path.name}")
    result = data["result"]
    require(type(result) is dict and result.get("mode") == mode, f"expected {mode} in {path.name}")
    require(result["status"] in ("proved", "counterexample", "inconclusive")
            and data["outcome"] == ("failed" if result["status"] == "inconclusive" else "ok"),
            f"invalid outcome in {path.name}")
    return result


def same(first, second, fields):
    for key in fields:
        require((key in first) == (key in second)
                and worker.canonical(first.get(key)) == worker.canonical(second.get(key)),
                f"report differs on {key}")


def subject(case, result, inputs):
    goal = result["obligation"]
    identity = goal["subject"]
    require(goal["binding"] == "qdb.hierarchy.v1" and goal["phase"] == "exact"
            and goal["axis_order"] == "low_first" and goal["assumptions"] == []
            and identity["edition"] == "2026" and identity["coefficient_paradigm"] == "R_3"
            and identity["compiler_release"] == RELEASE, f"{case}: wrong subject or release")
    require(result["obligation_sha256"] == worker.digest(worker.canonical(goal))
            and result["worker_sha256"] == WORKER_SHA
            and result["environment"] == PIN, f"{case}: stale obligation, environment or worker")
    rows = goal["matrix_product"]
    require(type(goal["width"]) is int and type(goal["nodes"]) is int and
            goal["nodes"] == 2*goal["width"]*len(rows) <= 8192, f"{case}: invalid node count")
    if case in survey.WIRES:
        survey.check(case, result)
        return
    if case == "hh":
        require(identity["entry"] == "main::hh" and rows == ["H", "H"]
                and goal["width"] == 1, "different H² control")
    elif case in ("flip-2", "flip-4"):
        require(identity["entry"] == "main::flip" and rows == ["X"]*int(case[-1])
                and goal["width"] == 1, "different static instance")
    else:
        require(case in ("four", "positive", "negative"), "unrecognized case")
        layers = circuits.layers(case)
        require((inputs/f"{case}.layers").read_text().split() == layers
                and rows == layers + ["XX", "ZZ"] + layers[::-1] + ["XX", "ZZ"]
                and goal["width"] == 2 and identity["source_map"] is None,
                f"{case}: different expanded product")
        for extension, name in (("ir", "artifact_sha256"), ("request", "native_request_sha256")):
            require(identity[name] == worker.checksum(inputs/f"{case}.{extension}"),
                    f"{case}: different {name}")
    require(goal["claim"] == "I", f"{case}: different claim")
    # Independently propagate all ordered basis columns. A failed search is
    # never sufficient evidence of the phase error.
    wires = tuple("".join(wire) for wire in zip(*rows, strict=True))
    values, exponent = survey.reference(wires)
    size = 1 << len(wires)
    sign = -1 if case == "negative" else 1
    require(exponent == 0 and values == tuple(sign*int(i == j) for i in range(size) for j in range(size)),
            f"{case}: unexpected independent matrix")
    if case == "negative":
        require(result["status"] == "counterexample"
                and result.get("witness") == dict(row=0, column=0, actual="-1", expected="1"),
                "missing exact phase witness")
    else:
        require("witness" not in result and result["status"] != "counterexample", "spurious witness")


def cost(api):
    keys = ("input_tokens", "cached_input_tokens", "output_tokens")
    require(all(type(api.get(k)) is int and 0 <= api[k] < 10**9 for k in keys),
            "No confirmed usage. Stopped.")
    inp, cached, out = (api[k] for k in keys)
    amount = api.get("estimated_nanousd")
    require(inp > 0 and cached <= inp and type(amount) is int
            and amount == 100*(inp-cached)+10*cached+500*out, "No confirmed usage. Stopped.")
    return amount


def provider(api, goal, stats):
    expected = dict(model=worker.MODEL, effort=worker.EFFORT, timeout_seconds=worker.PROVIDER_TIMEOUT,
                    cli_sha256=worker.CODEX_SHA, request_count=None, launches=1,
                    prompt_sha256=worker.digest(worker.prompt(goal, stats)),
                    schema_sha256=worker.digest(worker.canonical(worker.schema(goal["width"]))))
    same(expected, api, expected)
    require(api.keys() == expected.keys() | {"input_tokens", "cached_input_tokens", "output_tokens",
                                             "estimated_nanousd", "elapsed_ms"}
            and type(api["elapsed_ms"]) is int and api["elapsed_ms"] >= 0, "unexpected provider fields")
    cost(api)


def reconstruct(case, result, inputs):
    """Check the original obligation, proposal, charge and outcome, then return proof input."""
    subject(case, result, inputs)
    goal, mode = result["obligation"], result["mode"]
    rows = goal["matrix_product"]
    stats = dict(work=0, work_limit=worker.MAX_WORK, candidates=1, applications=0, reuse=0,
                 lemmas=0, replay_nodes=goal["nodes"], replay_limit=8192, simplifier_limit=4096)
    if mode == "live":
        provider(result["api"], goal, stats)
    else:
        require("api" not in result, "offline trace contains provider usage")
    evidence = result["evidence"]
    if mode == "direct":
        plan = worker.simple("unitary_equiv")
    elif mode == "enumerate":
        stats["candidates"] = 0
        plan = worker.enumerate_plans(rows, stats)
    else:
        require(mode in ("live", "replay"), "unexpected comparison mode")
        plan = worker.expand_selection(len(rows), evidence["selection"])
    if plan == worker.simple("abstain"):
        worker.decode(rows, plan, stats)
        source = None
    else:
        source = worker.render(goal, plan, stats)
    expected = dict(proposal=plan, proposition_sha256=result["obligation_sha256"],
                    lean_sha256=worker.digest(source) if source else None)
    if mode in ("live", "replay"):
        expected["selection"] = evidence["selection"]
    require(worker.canonical(evidence) == worker.canonical(expected), "changed proof or proposal")
    same(stats, result["stats"], (*stats, "tactic_calls_reserved"))
    proved = result["status"] == "proved"
    require(proved == (result["reason"] == "kernel_checked") == ("axioms" in result)
            and (source is None) == (result["reason"] == "abstained"), "inconsistent proof outcome")
    if proved:
        require(source and set(result["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                "unexpected proof assumptions")
        return source
    require(result["reason"] in ("proof_failed", "tactic_limit", "abstained"),
            "unavailable or interrupted proof")
    return None
