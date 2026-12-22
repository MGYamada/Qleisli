"""Run one #457 experiment set against the same freshly bound CLI inputs."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
import json
from pathlib import Path
import subprocess
import time

CASES = ("hh", "four", "positive", "negative")
SOURCE = Path("tests/fixtures/authoring_sessions/analysis-v035/first-source")


def trial(binary, inputs, case, dest, *options):
    subject = ([str(SOURCE), "--entry=main::hh"] if case == "hh" else
               [f"--artifact={inputs}/{case}.ir", f"--request={inputs}/{case}.request",
                "--edition=2026"])
    command = [binary, "debug", *subject, "--claim=I", f"--qptl={Path('qptl').resolve()}",
               "--format=json", *options]
    start = time.monotonic()
    # Never repeat a possibly billed, interrupted invocation on restart.
    with dest.open("xb") as output:
        subprocess.run(command, stdin=subprocess.DEVNULL, stdout=output, check=False)
    report = json.loads(dest.read_bytes())["result"]
    elapsed = int((time.monotonic()-start)*1000)
    print(dest.name, report.get("status"), report.get("reason"), elapsed, "ms",
          report.get("api", {}), flush=True)
    return report


def live(binary, inputs, reports):
    total, retries = 0, 2
    for case in CASES:
        control = json.loads((reports/f"{case}-direct.json").read_bytes())["result"]
        if "environment" not in control:
            raise SystemExit("Missing offline control")
        for i in range(1, 4):
            output = reports/f"{case}-live-{i}.json"
            result = trial(binary, inputs, case, output, "--thinking",
                           "--codex=/opt/homebrew/bin/codex")
            if control["obligation_sha256"] != result.get("obligation_sha256"):
                raise SystemExit("Different subject")
            cost = result.get("api", {}).get("estimated_nanousd")
            if cost is None:
                raise SystemExit("No confirmed usage. Stopped.")
            total += cost
            if total >= 50_000_000:
                raise SystemExit("Estimate reached USD 0.05. Stopped.")
            if result["reason"] in ("authentication", "quota", "model_unavailable", "provider_failed"):
                raise SystemExit("Provider unavailable. Stopped.")
            if result["reason"] != "transport" or not retries or i == 3:
                break
            retries -= 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--binary", default="target/debug/qleisli")
    parser.add_argument("--thinking", action="store_true",
                        help="opt in to up to six paid gpt-6-luna launches")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    args.reports.mkdir(exist_ok=True, parents=True)
    if args.thinking and args.replay:
        parser.error("choose live or offline replay")
    if args.thinking:
        live(args.binary, args.inputs, args.reports)
    elif args.replay:
        for path in sorted(args.reports.glob("*-live-*.json")):
            if "evidence" in json.loads(path.read_bytes())["result"]:
                trial(args.binary, args.inputs, path.name.split("-")[0],
                      path.with_name(path.name.replace("-live-", "-replay-")), f"--replay={path}")
    else:
        for case in CASES:
            for method in ["direct", "enumerate"]:
                trial(args.binary, args.inputs, case, args.reports/f"{case}-{method}.json",
                      f"--method={method}")


if __name__ == "__main__":
    main()
