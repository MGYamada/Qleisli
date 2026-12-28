"""Compare the two saved searches and run their candidates offline."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / "records"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check(cli, name, outcome, rows, directory):
    project = ROOT / name
    stored = RECORDS / f"{name}.qraii.json"
    contents = stored.read_bytes()
    digest = hashlib.sha256(contents).hexdigest()
    reports = [r for r in rows if r["plan_sha256"] == digest]
    require(sorted(r["method"] for r in reports) == ["baseline", "codex"], "missing search")
    for report in reports:
        live = report["method"] == "codex"
        require(report["status"] == "verified" and report["attempts"] == 1
                and report["api"]["launches"] == int(live), "unexpected search status")
    baseline = directory / stored.name
    # Neither invocation can start a model. The historical launch report
    # describes a previous experiment and has no role in replay.
    subprocess.run([cli, "think", "uncompute", project, "--method=baseline",
                    f"--out={baseline}"], check=True, stdout=subprocess.DEVNULL)
    require(contents == baseline.read_bytes(), "baseline differs from recorded candidate")
    for proposal in (stored, baseline):
        output = subprocess.check_output([cli, "run", project, f"--qraii={proposal}"], text=True)
        probabilities = dict(line.split(": ") for line in output.splitlines())
        require(math.isclose(float(probabilities[outcome]), 1, rel_tol=0, abs_tol=1e-12),
                "unexpected measurement distribution")
    print(f"{name}  {outcome}  {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    args = parser.parse_args()
    rows = [json.loads(line) for line in (RECORDS / "comparison.jsonl").read_text().splitlines()]
    require(len(rows) == 4, "expected four search observations")
    with tempfile.TemporaryDirectory() as directory:
        for name, outcome in [("phase", "1"), ("grover", "11")]:
            check(args.cli.resolve(strict=True), name, outcome, rows, Path(directory))


if __name__ == "__main__":
    main()
