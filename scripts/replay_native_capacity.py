#!/usr/bin/env python3
"""Replay bounded v0.3.1 native capacity observations with a matched CLI/checker.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TRAJECTORIES = ROOT / "tests/fixtures/verification_v031/native-capacity-trajectories.json"
RECEIPTS = ROOT / "tests/fixtures/verification_v031/native-capacity-shared-receipts.json"


def run(binary, kernel, action, subject, *options):
    result = subprocess.run(
        [binary, action, subject, f"--lean-kernel={kernel}", "--format=json", *options],
        capture_output=True, text=True, timeout=25,
    )
    if result.returncode:
        raise ValueError(result.stdout or result.stderr)
    reply = json.loads(result.stdout)
    if reply["outcome"] != "ok" or reply["diagnostics"]:
        raise ValueError(reply)
    return reply["result"]


def replay(binary, kernel, project, manifest, source, row, expected):
    data = source.encode()
    if hashlib.sha256(data).hexdigest() != row["source_sha256"]:
        raise ValueError(f"source identity differs for {project.name}")
    project.mkdir()
    (project / "Qlirgo.toml").write_text(manifest, encoding="utf-8")
    (project / "main.qli").write_bytes(data)
    artifact = project / "program.qirf"
    run(binary, kernel, "emit-ir", project, f"--output={artifact}")
    payload = artifact.read_bytes()
    if hashlib.sha256(payload).hexdigest() != expected["artifact_sha256"]:
        raise ValueError(f"QIRF identity differs for {project.name}")
    run(binary, kernel, "verify-ir", artifact, "--edition=2026")
    return run(binary, kernel, "run", project)["distribution"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("kernel", type=Path)
    args = parser.parse_args()
    binary, kernel = args.binary.resolve(strict=True), args.kernel.resolve(strict=True)
    trajectories = json.loads(TRAJECTORIES.read_bytes())
    receipts = json.loads(RECEIPTS.read_bytes())
    sources = {row["distinct_contract_pairs"]: row["source"]
               for row in receipts["rows"] if row["padding_bytes"] == 0}
    with tempfile.TemporaryDirectory(prefix="qleisli-bounded-capacity-") as temporary:
        root = Path(temporary)
        for row in trajectories["rows"]:
            project = root / f"th-{row['pairs']}"
            expected = row["candidate"]
            distribution = replay(binary, kernel, project, trajectories["manifest"],
                                  row["source"], row, expected)
            actual = {int(entry["bits"][0]): entry["probability"] for entry in distribution}
            if set(actual) != {0, 1} or any(not math.isclose(actual[i], probability, abs_tol=1e-11)
                                             for i, probability in enumerate(row["probabilities"])):
                raise ValueError(f"independent probabilities differ for {project.name}")
            samples = run(binary, kernel, "sample", project, "--seed=0", "--shots=3")
            if samples["shots"] != expected["samples"]:
                raise ValueError(f"seeded samples differ for {project.name}")
        for row in receipts["rows"]:
            count, padding = row["distinct_contract_pairs"], row["padding_bytes"]
            project = root / f"receipts-{count}-{padding}"
            marker = receipts["padding"]["after"]
            source = sources[count].replace(marker, marker + receipts["padding"]["byte"] * padding)
            distribution = replay(binary, kernel, project, receipts["manifest"],
                                  source, row, row["candidate"])
            if distribution != [{"bits": [False], "probability": 1}]:
                raise ValueError(f"identity-contract outcome differs for {project.name}")
    print(f"Replayed {len(trajectories['rows'])} bounded trajectories and {len(receipts['rows'])} shared-receipt cases.")


if __name__ == "__main__":
    main()
