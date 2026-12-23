#!/usr/bin/env python3
"""Replay the three-qubit Book project and its axis-order control with a bound pair.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import cmath
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import subprocess
import tempfile

from check_ratification_packet import ROOT, json_object
from check_release_ready import require
from check_v032_wide_package import executable_hashes
from stage_qlirgo_support import rehearsal_version

VERSION = rehearsal_version()
SWAP = "transpose_axes[3, 0, 2](qft_stages[3](q))"
# A plain check covers every concrete root of the project. Execution selects
# main::main and its dependencies, like check --entry-only.
STEPS = {"check": ("check", (), "project"), "entry-check": ("check", ("--entry-only",), "main::main"),
         "run": ("run", (), None)}


def listings(chapter, lang="qli"):
    text = (ROOT / "docs/src/learn" / (chapter + ".md")).read_text(encoding="utf-8")
    return re.findall(r"^```" + lang + r"\n(.*?)^```$", text, re.M | re.S)


def lesson(reversal):
    [manifest] = listings("first-qubit", "toml")
    _, turns, _, _ = listings("phase")
    require("pub unitary fn cphase[" in turns, "expected the phase lesson's turns.qli module")
    _, _, fourier, main = listings("qft")
    require(fourier.count(SWAP) == 1, "expected the lesson's final axis reversal")
    if not reversal:
        fourier = fourier.replace(SWAP, "qft_stages[3](q)")
    return {"Qlirgo.toml": manifest, "turns.qli": turns, "fourier.qli": fourier, "main.qli": main}


def distribution(rows, reversal):
    """Compare all eight outcomes with F* P F |1>, in low-axis-first order."""
    require(type(rows) is list, "missing simulator distribution")
    observed = {}
    for row in rows:
        bits, p = row["bits"], row["probability"]
        require(type(bits) is list and len(bits) == 3 and all(type(b) is bool for b in bits),
                "expected three measured bits")
        word = "".join("1" if b else "0" for b in bits)
        require(word not in observed and type(p) in (float, int) and 0 <= p <= 1, "invalid outcome")
        observed[word] = p
    require(abs(math.fsum(observed.values()) - 1) < 1e-12, "distribution is not normalized")
    for y in range(8):
        def phase(k):
            index = k if reversal else int(f"{k:03b}"[::-1], 2)
            return cmath.exp(1j * math.tau * (index - k * y) / 8)
        expected = abs(sum(phase(k) for k in range(8)) / 8) ** 2
        word = f"{y:03b}"[::-1]
        require(abs(observed.get(word, 0) - expected) < 1e-12, f"unexpected probability for {word}")
    return observed


def accepted(trace, command):
    requests = trace["requests"]
    require(trace["format"] == "qleisli.verification-trace" and type(trace["version"]) is int
            and trace["version"] == 1 and trace["diagnostic"] is None
            and trace["route"] == command and trace["product"] == VERSION and trace["success"] is True
            and type(trace["omitted"]) is int and trace["omitted"] == 0 and type(requests) is list and requests,
            f"{command} needs a complete trace from the selected product")
    require(all(row["decision"] == "accepted" and row["diagnostic"] is None and row["edition"] == 2026
                and re.fullmatch("[0-9a-f]{64}", row["request_sha256"]) for row in requests)
            and {row["scope"] for row in requests} == {"caller", "execution"},
            "incomplete native evidence for the lesson")
    return sorted(row["request_sha256"] for row in requests)


def same_requests(verified):
    """Execution verifies the entry's exact requests, all of them covered by the project check."""
    require(verified["entry-check"] == verified["run"], "the entry check and run verified different native requests")
    require(Counter(verified["run"]) <= Counter(verified["check"]), "run verified requests outside the project check")


def replay(payload, evidence, reversal):
    cli, kernel = (payload / "bin" / name for name in ("qleisli", "qleisli-kernel"))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        project = work / "qft-lab"
        project.mkdir()
        paths = {}
        for name, text in lesson(reversal).items():
            data = text.encode()
            (project / name).write_bytes(data)
            paths[name] = sha256(data).hexdigest()
        env = dict(HOME=str(work), TMPDIR=str(work), PATH=str(cli.parent), LC_ALL="C",
                   QLEISLI_VERIFICATION_TRACE="1")
        case = "reversal" if reversal else "no-reversal"
        record = dict(files=paths, outputs={})
        verified = {}
        for step, (command, options, scope) in STEPS.items():
            proc = subprocess.run([cli, command, project.name, *options, "--format=json"], cwd=work, env=env,
                                  timeout=180, capture_output=True)
            for kind, data in (("result", proc.stdout), ("trace", proc.stderr)):
                filename = f"{case}-{step}-{kind}.json"
                (evidence / filename).write_bytes(data)
                record["outputs"][filename] = sha256(data).hexdigest()
            require(proc.returncode == 0, f"{case} {step} failed")
            response = json_object(proc.stdout, "CLI response")
            require(response["format"] == "qleisli.result" and type(response["version"]) is int
                    and response["version"] == 1
                    and response["command"] == command and response["outcome"] == "ok"
                    and response["diagnostics"] == [], "unexpected CLI result")
            result = response["result"]
            require(result["coefficient_paradigm"] == "R_infty", "unexpected coefficient paradigm")
            requests = verified[step] = accepted(json_object(proc.stderr, "native trace"), command)
            if command == "check":
                native = result["native_decisions"]
                require(result["concrete_scope"] == scope, f"{step} covered a different scope")
                require(result["checker_paths"] == [str(kernel)]
                        and result["checker_identity"] == "package-bound-sha256-v1"
                        and native["complete"] is True and type(native["count"]) is int
                        and native["count"] == len(requests) and type(native["requests_checked"]) is int
                        and 0 < native["requests_checked"] <= len(requests), "unbound or incomplete native check")
                if step == "check":
                    record["native_decisions"] = native
                    record["source_preservation_verified"] = result["source_preservation_verified"]
            else:
                same_requests(verified)
                record["distribution"] = distribution(result["distribution"], reversal)
        require({p.name: sha256(p.read_bytes()).hexdigest() for p in project.iterdir()} == paths,
                "lesson project changed during execution")
        return record


def check(payload, expected, evidence):
    require(executable_hashes(payload) == expected, "wrong QFT executable pair")
    evidence.mkdir()
    result = dict(format="qleisli.packaged-book-qft", version=1, product_version=VERSION,
                  executables=expected, reversal=replay(payload, evidence, True),
                  no_reversal=replay(payload, evidence, False))
    require(executable_hashes(payload) == expected, "QFT executable pair changed")
    (evidence / "report.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payload", required=True, type=Path)
    parser.add_argument("--cli-sha256", required=True)
    parser.add_argument("--kernel-sha256", required=True)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    try:
        report = check(args.payload.resolve(), {"qleisli": args.cli_sha256, "qleisli-kernel": args.kernel_sha256},
                       args.evidence.resolve())
    except (OSError, KeyError, TypeError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"Packaged QFT replay failed: {error}\n")
    print(f"Verified the Book QFT and axis-order control in {args.evidence}")
