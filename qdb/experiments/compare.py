"""Run one #457 experiment set against the same freshly bound CLI inputs."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
import json
from pathlib import Path
import subprocess
import time

import survey

CASES = ("hh", "four", "positive", "negative")
SOURCE = Path("tests/fixtures/authoring_sessions/analysis-v035/first-source")
SAMPLE_BUDGET_NANOUSD = 50_000_000


def trial(binary, inputs, case, dest, *options):
    claim = "I"
    if case in survey.WIRES:
        subject = [str(survey.SOURCE), "--entry=main::"+case]
        claim = survey.claim(case)
    elif case == "hh":
        subject = [str(SOURCE), "--entry=main::hh"]
    else:
        subject = [f"--artifact={inputs}/{case}.ir", f"--request={inputs}/{case}.request",
                   "--edition=2026"]
    command = [binary, "debug", *subject, "--claim="+claim, f"--qptl={Path('qptl').resolve()}",
               "--format=json", *options]
    start = time.monotonic()
    # Never repeat a possibly billed, interrupted invocation on restart.
    with dest.open("xb") as output:
        subprocess.run(command, stdin=subprocess.DEVNULL, stdout=output, check=False)
    report = json.loads(dest.read_bytes())["result"]
    elapsed = int((time.monotonic()-start)*1000)
    print(dest.name, report.get("status"), report.get("reason"), elapsed, "ms",
          report.get("api", {}), flush=True)
    if case in survey.WIRES:
        survey.check(case, report)
    return report


def live(binary, inputs, reports, cases=CASES, samples=1):
    # Repeated measurements use exactly one launch per sample. Keep the
    # original single-run transport policy separate from independent trials.
    total, retries = 0, 2 if samples == 1 else 0
    controls = {}
    for case in cases:
        control = json.loads((reports/f"{case}-direct.json").read_bytes())["result"]
        if control.get("mode") != "direct" or not all(
                control.get(k) for k in ("environment", "obligation_sha256", "worker_sha256")):
            raise SystemExit("Missing offline control")
        if any(reports.glob(f"{case}-live-*.json")):
            raise SystemExit(f"Live output already exists for {case}. Use a fresh directory.")
        controls[case] = control
    for case, control in controls.items():
        for i in range(1, samples+retries+1):
            output = reports/f"{case}-live-{i}.json"
            result = trial(binary, inputs, case, output, "--thinking",
                           "--codex=/opt/homebrew/bin/codex")
            for field in ("obligation_sha256", "environment", "worker_sha256"):
                if control[field] != result.get(field):
                    raise SystemExit(f"Different {field}")
            cost = result.get("api", {}).get("estimated_nanousd")
            if type(cost) is not int or cost < 0:
                raise SystemExit("No confirmed usage. Stopped.")
            total += cost
            if total >= SAMPLE_BUDGET_NANOUSD * samples:
                raise SystemExit("Estimated spending threshold reached. Stopped.")
            if result["reason"] in ("authentication", "quota", "model_unavailable", "provider_failed"):
                raise SystemExit("Provider unavailable. Stopped.")
            if samples == 1:
                if result["reason"] != "transport" or not retries:
                    break
                retries -= 1
    print(f"Total estimated USD {total / 1_000_000_000:.7f}", flush=True)


def replay(binary, inputs, reports, cases):
    for path in sorted(reports.glob("*-live-*.json")):
        case = path.name.split("-")[0]
        if case not in cases:
            continue
        live_result = json.loads(path.read_bytes())["result"]
        if "evidence" not in live_result:
            print(path.name, "no validated proposal to replay", flush=True)
            continue
        result = trial(binary, inputs, case, path.with_name(path.name.replace("-live-", "-replay-")),
                       f"--replay={path}")
        if result.get("mode") != "replay" or "api" in result:
            raise SystemExit(f"Expected offline replay for {path.name}")
        for key in ("obligation_sha256", "environment", "worker_sha256", "evidence",
                    "status", "reason", "witness", "axioms"):
            if result.get(key) != live_result.get(key):
                raise SystemExit(f"Replay differs on {key} for {path.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--binary", default="target/debug/qleisli")
    selected = parser.add_mutually_exclusive_group()
    selected.add_argument("--case", action="append", choices=(*CASES, *survey.WIRES),
                          help="select an input, repeat for more (default: four invariant cases)")
    selected.add_argument("--survey", action="store_true",
                          help="run the source circuit survey instead of the invariant cases")
    parser.add_argument("--thinking", action="store_true",
                        help="opt in to paid gpt-6-luna launches")
    parser.add_argument("--samples", type=int, choices=range(1, 11), default=1,
                        help="independent paid runs per input, USD 0.05 estimated threshold per round")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if args.thinking and args.replay:
        parser.error("choose live or offline replay")
    if args.samples != 1 and not args.thinking:
        parser.error("multiple samples require --thinking")
    cases = tuple(survey.WIRES) if args.survey else args.case or CASES
    if len(set(cases)) != len(cases):
        parser.error("use --samples to repeat a case")
    args.reports.mkdir(exist_ok=True, parents=True)
    if args.thinking:
        live(args.binary, args.inputs, args.reports, cases, args.samples)
    elif args.replay:
        replay(args.binary, args.inputs, args.reports, cases)
    else:
        for case in cases:
            for method in ["direct", "enumerate"]:
                trial(args.binary, args.inputs, case, args.reports/f"{case}-{method}.json",
                      f"--method={method}")


if __name__ == "__main__":
    main()
