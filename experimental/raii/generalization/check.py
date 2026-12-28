"""Replay the CLI, the three isolated producer comparisons and their controls offline."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

from circuits import CASES, control, fits, probe_goal, shortest

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parents[2] / "tests/fixtures/authoring_sessions/qraii-generalization/attempt-03"
PROBES = {"phase_first", "reverse", "masked"}
SUPPORTED = {"bell", "two_bells"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def invoke(program, root, *args, refusal=None):
    proc = subprocess.run([program, *args], cwd=root, text=True, capture_output=True, timeout=90)
    if refusal is None:
        require(proc.returncode == 0, f"{args}: {proc.stderr}")
        return proc.stdout
    require(proc.returncode == 1 and not proc.stdout and refusal in proc.stderr,
            f"expected {refusal} for {args}, got {proc}")
    return proc.stderr.strip()


def check_zero(text, width):
    rows = [line.split(": ") for line in text.splitlines()]
    probabilities = {label: float(p) for label, p in rows}
    require(len(probabilities) == len(rows) and all(
        len(label) == width and set(label) <= {"0", "1"} and 0 <= p <= 1 + 1e-12
        for label, p in probabilities.items()), text)
    require(math.isclose(probabilities["0"*width], 1, abs_tol=1e-12, rel_tol=0)
            and sum(p for key, p in probabilities.items() if "1" in key) < 1e-12, text)


def check_cli(cli, root, name, case, record):
    invoke(cli, root, "check", ".", refusal="ownership: local quantum ownership")
    args = ("think", "uncompute", ".", "--method=baseline", "--out=plan.json")
    plan = root / "plan.json"
    if name not in SUPPORTED:
        message = invoke(cli, root, *args, refusal="qRAII unresolved:")
        require(message == record["refusal"] and not plan.exists(), message)
        return
    report = json.loads(invoke(cli, root, *args))
    digest = hashlib.sha256(plan.read_bytes()).hexdigest()
    require(report["api"]["launches"] == 0 and report["plan_sha256"] == digest, name)
    for method in ("baseline", "codex"):
        saved = record[method]
        require(saved["method"] == method and saved["status"] == "verified"
                and saved["attempts"] == 1 and saved["api"]["launches"] == int(method == "codex")
                and saved["plan_sha256"] == digest, f"{name}: changed {method} plan")
    require(json.loads(plan.read_bytes())["problem"]["goal"] == probe_goal(case), name)
    check_zero(invoke(cli, root, "run", ".", "--qraii=plan.json"), 2*case.width)
    check_zero(record["replay"], 2*case.width)


def check_control(cli, root, case, source, indices, counterexample=None):
    require(fits(case, indices) == (counterexample is None), f"{indices}: wrong expected outcome")
    (root / "main.qli").write_text(control(case, source, indices))
    refusal = None
    if counterexample is not None:
        require(counterexample.startswith("exact equation"), "expected an exact counterexample")
        refusal = "function semantic contract: " + counterexample
    invoke(cli, root, "check", ".", refusal=refusal)


def check_probe(probe, name, record, cli, root, case, source):
    goal = probe_goal(case)
    require(goal == json.loads((HERE / f"{name}.json").read_text()), "changed goal")
    producers = record["probe"]
    baseline = json.loads(invoke(probe, root, "--method=baseline", name))
    require(baseline == producers["baseline"], "changed Baseline proposal")
    require(producers["codex"]["api"]["launches"] == 1, "missing Codex observation")
    for method in ("baseline", "codex"):
        candidate = producers[method]["candidate"]
        index = candidate["occurrence"]
        require(type(index) is int and 0 <= index < len(goal["word"])
                and (method != "codex" or index <= 1)
                and candidate == dict(action="inverse", occurrence=index, operation=goal["word"][index]),
                f"{name}: incorrect occurrence or wiring")
        error = record["counterexample"] if method == "baseline" and name == "masked" else None
        check_control(cli, root, case, source, [index], error)


def replay(cli, probe, root, name, case, record):
    root.mkdir()
    (root / "Qlirgo.toml").write_bytes((HERE.parent / "phase/Qlirgo.toml").read_bytes())
    source = (INPUTS / f"{name}.qli").read_text()
    (root / "main.qli").write_text(source)
    check_cli(cli, root, name, case, record)
    require((root / "main.qli").read_text() == source, "input changed during CLI replay")

    solutions = shortest(case)
    require(solutions == record["shortest"] and bool(solutions) == (name != "negated"),
            "shortest inverse sequences differ")
    if solutions:
        chosen = solutions[-1]
        check_control(cli, root, case, source, chosen)
        (root / "main.qli").write_text(control(case, source, chosen, simulate=True))
        check_zero(invoke(cli, root, "run", "."), 2*case.width + case.scratch)
        if len(chosen) > 1:
            check_control(cli, root, case, source, chosen[:1], record["counterexample"])
    else:
        # XZX differs from Z by a global minus sign that readout cannot detect.
        check_control(cli, root, case, source, [0], record["counterexample"])
    if name in PROBES:
        check_probe(probe, name, record, cli, root, case, source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    cli = parser.parse_args().cli.resolve(strict=True)
    records = json.loads((HERE / "observations.json").read_text())
    require(records.keys() == CASES.keys(), "case inventory changed")
    with tempfile.TemporaryDirectory(prefix="qraii-study-") as directory:
        work = Path(directory)
        probe = work / "probe"
        subprocess.run(["rustc", "--edition=2024", HERE / "probe.rs", "-o", probe], check=True)
        for name, case in CASES.items():
            try:
                replay(cli, probe, work / name, name, case, records[name])
            except ValueError as error:
                raise ValueError(f"{name}: {error}") from error
            status = "replayed" if name in SUPPORTED else "refused"
            print(f"{name}: CLI {status}, controls checked")


if __name__ == "__main__":
    main()
