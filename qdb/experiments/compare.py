"""Run #457 controls, opt-in live searches or offline replays on the same inputs."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
from pathlib import Path
import subprocess
import time

import records
from records import require, worker
import survey

CASES = ("hh", "four", "positive", "negative")
SOURCE = Path("tests/fixtures/authoring_sessions/analysis-v035/first-source")
SAMPLE_BUDGET_NANOUSD = 50_000_000
MAX_LAUNCHES = 30
# A single fixed candidate suite. The groups preserve the thresholds of
# the original single-sample, three-sample and survey comparisons.
SUITE = ((CASES[:2], 1), (CASES[2:], 3), (tuple(survey.WIRES), 1))
ALL_CASES = (*CASES, *survey.WIRES)


def schedule(groups):
    plan = [(case, i) for cases, samples in groups for case in cases for i in range(1, samples+1)]
    require(0 < len(plan) <= MAX_LAUNCHES and len(plan) == len(set(plan)),
            "select distinct trials within the 30-launch limit")
    return plan


def subject(inputs, case):
    if case in survey.WIRES:
        return [str(survey.SOURCE), "--entry=main::"+case, "--claim="+survey.claim(case)]
    if case == "hh":
        return [str(SOURCE), "--entry=main::hh", "--claim=I"]
    require(case in CASES, "unknown case")
    return [f"--artifact={inputs}/{case}.ir", f"--request={inputs}/{case}.request",
            "--edition=2026", "--claim=I"]


def trial(binary, inputs, case, dest, *options, timings=None):
    command = [binary, "debug", *subject(inputs, case), f"--qptl={Path('qptl').resolve()}",
               "--format=json", *options]
    start = time.monotonic()
    # Reserve the filename before entering the CLI. An interrupted, possibly
    # billed invocation cannot be repeated by restarting with this directory.
    with dest.open("xb") as output:
        code = None
        try:
            code = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=output, check=False).returncode
        finally:
            elapsed = int((time.monotonic()-start)*1000)
            if timings is not None:
                timings[dest.name] = dict(elapsed_ms=elapsed, exit_code=code, sha256=worker.checksum(dest))
    if "--thinking" in options:
        mode = "live"
    elif options[0].startswith("--replay="):
        mode = "replay"
    else:
        mode = options[0].removeprefix("--method=")
    result = records.report(dest, mode)
    require(code == int(result["status"] == "inconclusive"), "inconsistent CLI exit status")
    print(dest.name, result["status"], result["reason"], elapsed, "ms", flush=True)
    return result


def controls(binary, inputs, reports, cases, *, timings=None):
    for case in cases:
        for method in ("direct", "enumerate"):
            result = trial(binary, inputs, case, reports/f"{case}-{method}.json",
                           f"--method={method}", timings=timings)
            records.reconstruct(case, result, inputs)


def load_controls(inputs, reports, cases):
    controls = {}
    for case in cases:
        for method in ("direct", "enumerate"):
            result = records.report(reports/f"{case}-{method}.json", method)
            records.reconstruct(case, result, inputs)
            if method == "direct":
                controls[case] = result
            else:
                records.same(controls[case], result, records.BINDING)
    return controls


def live(binary, inputs, reports, cases=CASES, samples=1, *, suite=False, timings=None, before=None):
    groups = SUITE if suite else ((cases, samples),)
    plan = schedule(groups)
    require(not any(reports.glob("*-live-*.json")), "live output already exists")
    controls = load_controls(inputs, reports, [case for group, _ in groups for case in group])
    total = 0
    ceiling = SAMPLE_BUDGET_NANOUSD * max(n for _, n in groups)
    # A shared reservation also prevents a second harness from running a
    # different subset concurrently in this directory. Never retry a launch.
    with (reports/"launch-plan.json").open("x") as file:
        file.write(worker.canonical(dict(trials=plan, threshold_nanousd=ceiling, retries=0)))
    for group, count in groups:
        subtotal = 0
        for case in group:
            control = controls[case]
            for i in range(1, count+1):
                if before:
                    before()
                dest = reports/f"{case}-live-{i}.json"
                result = trial(binary, inputs, case, dest, "--thinking", "--codex="+worker.CODEX,
                               "--expect-obligation="+control["obligation_sha256"], timings=timings)
                records.same(control, result, records.BINDING)
                amount = records.cost(result.get("api", {}))
                total += amount
                subtotal += amount
                print(f"Total estimated USD {total / 1_000_000_000:.9f}", flush=True)
                require(total < ceiling and subtotal < SAMPLE_BUDGET_NANOUSD*count,
                        "Estimated spending threshold reached. Stopped.")
                require(result["mode"] == "live" and "evidence" in result,
                        "No validated provider proposal. Stopped.")
                records.reconstruct(case, result, inputs)


def replay_trial(binary, inputs, path, *, timings=None, output=None):
    case = path.name.split("-live-")[0]
    original = records.report(path, "live")
    require("evidence" in original, f"no validated proposal to replay in {path.name}")
    records.reconstruct(case, original, inputs)
    result = trial(binary, inputs, case, (output or path.parent)/path.name.replace("-live-", "-replay-"),
                   f"--replay={path}", timings=timings)
    require(result["mode"] == "replay" and "api" not in result, f"expected offline replay of {path.name}")
    records.same(original, result, (*records.BINDING, *records.OUTCOME))
    records.reconstruct(case, result, inputs)
    return result


def replay(binary, inputs, reports, cases, *, timings=None):
    paths = [p for p in sorted(reports.glob("*-live-*.json")) if p.name.split("-live-")[0] in cases]
    require(paths, "no matching live captures")
    for path in paths:
        replay_trial(binary, inputs, path, timings=timings)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--binary", default="target/debug/qleisli")
    selected = parser.add_mutually_exclusive_group()
    selected.add_argument("--case", action="append", choices=ALL_CASES,
                          help="select an input, repeat for more (default: four invariant cases)")
    selected.add_argument("--survey", action="store_true",
                          help="run the source circuit survey instead of the invariant cases")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--thinking", action="store_true", help="opt in to paid gpt-6-luna launches")
    mode.add_argument("--replay", action="store_true")
    parser.add_argument("--samples", type=int, choices=range(1, 11), default=1,
                        help="independent paid runs per input, USD 0.05 estimated threshold per round")
    args = parser.parse_args()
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
        controls(args.binary, args.inputs, args.reports, cases)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, worker.Refusal) as error:
        raise SystemExit(str(error)) from None
