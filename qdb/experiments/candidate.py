"""Audit offline QDB controls or run the version-bound #457 comparison."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess

import compare
import controls
import fresh
import records
from records import PIN, RELEASE, ROOT, require, worker
from snapshot import checkout

PLAN = compare.schedule(compare.SUITE)


def write(path, data):
    with path.open("x") as file:
        file.write(worker.canonical(data))


def check_study(args, *, paid_or_replay=True):
    require(RELEASE in ("0.3.5", "0.3.6"), "unsupported study release")
    pin = getattr(args, "reviewed_controls_sha256", None)
    if RELEASE != "0.3.6" or not paid_or_replay:
        require(pin is None, "a reviewed controls pin applies only to 0.3.6 live or replay")
        return
    # Capture the exact baseline selected by the operator. The checksum binds
    # the measurements, not spending authority. Only --thinking opts in.
    require(isinstance(pin, str) and len(pin) == 64 and all(c in "0123456789abcdef" for c in pin),
            "0.3.6 requires --reviewed-controls-sha256 from the reviewed offline audit")
    require(worker.checksum(args.reports/"controls.json") == pin, "different reviewed controls")


def identity(args):
    check_study(args, paid_or_replay=args.thinking or args.replay)
    checkout(args.commit)
    version = subprocess.run([args.binary, "debug", "--version"], stdin=subprocess.DEVNULL,
                             capture_output=True, check=True, timeout=30).stdout.strip()
    require(version == f"qdb {RELEASE}".encode(), "wrong CLI version")
    native = Path(os.environ["QLEISLI_KERNEL"])
    require(native.is_absolute(), "use an absolute QLEISLI_KERNEL")
    require(worker.checksum(native) == PIN["native"], "wrong native build")
    if args.thinking:
        require(worker.checksum(Path(worker.CODEX)) == worker.CODEX_SHA, "wrong provider executable")
    inputs = {f"{case}.{ext}": worker.checksum(args.inputs/f"{case}.{ext}")
              for case in compare.CASES[1:] for ext in ("ir", "request", "layers")}
    return dict(release=RELEASE, commit=args.commit, tree=worker.git(ROOT, "rev-parse", "HEAD^{tree}").decode(),
                cli_sha256=worker.checksum(args.binary), worker_sha256=records.WORKER_SHA,
                environment=PIN, inputs=inputs)


def environment():
    pin, lean, path = worker.inventory(ROOT/"qptl", Path(os.environ["QLEISLI_KERNEL"]), RELEASE)
    require(pin == PIN, "changed proof environment")
    return lean, path


def check_files(reports, timings):
    for name, meta in timings.items():
        require(Path(name).name == name and worker.checksum(reports/name) == meta["sha256"],
                f"changed capture {name}")
        require(type(meta["elapsed_ms"]) is int and meta["elapsed_ms"] >= 0,
                f"invalid timing for {name}")


def prepare(args, build):
    reports, timings = args.reports, {}
    reports.mkdir(parents=True)  # An incomplete control run cannot authorize live sessions.
    lean, path = environment()
    controls.ordinary(args.binary, args.inputs, reports, timings)
    compare.controls(args.binary, args.inputs, reports, compare.ALL_CASES, timings=timings)
    controls.baselines(args.inputs, reports)
    controls.reject_substitutions(args.binary, args.inputs, reports, timings)
    mutations = controls.mutation_checks(reports, lean, path)
    controls.check_challenges(args.inputs, reports, mutations)
    check_files(reports, timings)
    require(identity(args) == build, "candidate changed during controls")
    write(reports/"controls.json", dict(build=build, timings=timings, mutations=mutations))
    print("Validated ordinary observations, both offline baselines and negative controls.")


def load_preparation(args, build):
    prepared = records.read(args.reports/"controls.json")
    require(prepared["build"] == build, "different candidate, inputs, worker or executable")
    required = {f"{c}-{m}.json" for c in compare.ALL_CASES for m in ("bound", "direct", "enumerate")}
    required.update(f"{c}-bound.json" for c in controls.UNSUPPORTED)
    required.update(("mismatch.json", "flip-2.json", "flip-4.json"))
    required.update(f"reject-{label}.json" for label in controls.SUBSTITUTIONS)
    require(set(prepared["timings"]) == required, "missing or unexpected control")
    check_files(args.reports, prepared["timings"])
    baselines = controls.baselines(args.inputs, args.reports)
    controls.check_challenges(args.inputs, args.reports, prepared["mutations"])
    return baselines


def usage(reports):
    launches = amount = 0
    missing, unknown, not_launched = [], [], []
    tokens = Counter()
    for case, index in PLAN:
        name = f"{case}-live-{index}.json"
        if not (reports/name).exists():
            missing.append(name)
            continue
        try:
            api = records.report(reports/name, "live")["api"]
            require(type(api["launches"]) is int and api["launches"] in (0, 1), "invalid launch count")
            if not api["launches"]:
                not_launched.append(name)
                continue
            launches += api["launches"]
            amount += records.cost(api)
            tokens.update({k: api[k] for k in ("input_tokens", "cached_input_tokens", "output_tokens")})
        except (OSError, KeyError, ValueError, TypeError, AttributeError):
            unknown.append(name)
    return dict(confirmed_launches=launches, request_count=None, unattempted=missing,
                not_launched=not_launched, unknown_usage=unknown, confirmed_tokens=dict(tokens),
                confirmed_estimate_nanousd=amount)


def live(args, build):
    check_study(args)
    load_preparation(args, build)
    reports, timings = args.reports, {}
    require(not (reports/"live.json").exists() and not (reports/"launch-plan.json").exists()
            and not any(reports.glob("*-live-*.json")), "this candidate suite already started")
    control_digest = worker.checksum(reports/"controls.json")

    def before():
        require(identity(args) == build and worker.checksum(reports/"controls.json") == control_digest,
                "changed candidate or controls")

    # Only the process holding this reservation can write the run receipt.
    with (reports/"live.json").open("x") as file:
        finished = False
        try:
            compare.live(args.binary, args.inputs, reports, suite=True, timings=timings, before=before)
            finished = True
        finally:
            # Retain empty, interrupted files too. Never resume a possibly billed session.
            summary = usage(reports)
            file.write(worker.canonical(dict(build=build, controls_sha256=control_digest,
                                             finished=finished, timings=timings, usage=summary)))
            print(worker.canonical(summary), flush=True)


def control_trials(reports):
    trials = [(case, f"{case}-{mode}.json", records.report(reports/f"{case}-{mode}.json", mode))
              for case in compare.ALL_CASES for mode in ("direct", "enumerate")]
    trials.extend((case, f"{case}.json", records.report(reports/f"{case}.json", "direct"))
                  for case in ("flip-2", "flip-4"))
    return trials


def audit_controls(args, build):
    """Check the two deterministic methods without opening a live or replay capture."""
    target = args.audit_controls
    require(not target.exists(), "use a new offline audit file")
    manifest = args.reports/"controls.json"
    digest = worker.checksum(manifest)
    load_preparation(args, build)
    trials = control_trials(args.reports)
    lean, path = environment()
    checked = fresh.audit(fresh.collect(trials, args.inputs), lean, path)
    require(identity(args) == build, "candidate changed during offline audit")
    load_preparation(args, build)
    require(worker.checksum(manifest) == digest, "control manifest changed during offline audit")
    outcomes = {mode: dict(Counter(r["status"] for case, _, r in trials
                                   if r["mode"] == mode and case in compare.ALL_CASES))
                for mode in ("direct", "enumerate")}
    write(target, dict(format="qdb.offline-controls", version=1, build=build, controls_sha256=digest,
                       outcomes=outcomes, fresh=checked))
    print(worker.canonical(dict(offline=True, outcomes=outcomes, scripts=len(checked["scripts"]))))


def replay(args, build):
    check_study(args)
    reports, timings = args.reports, {}
    baselines = load_preparation(args, build)
    live_run = records.read(reports/"live.json")
    require(type(live_run["finished"]) is bool and live_run["build"] == build
            and live_run["controls_sha256"] == worker.checksum(reports/"controls.json"),
            "changed live binding")
    expected = [f"{case}-live-{i}.json" for case, i in PLAN]
    plan = dict(trials=PLAN, retries=0, threshold_nanousd=3*compare.SAMPLE_BUDGET_NANOUSD)
    require((reports/"launch-plan.json").read_text() == worker.canonical(plan),
            "changed launch plan")
    names = set(live_run["timings"])
    require(names == set(expected[:len(names)]) == {p.name for p in reports.glob("*-live-*.json")},
            "missing or unexpected live capture")
    check_files(reports, live_run["timings"])
    summary = usage(reports)
    require(live_run["usage"] == summary, "changed usage summary")
    output = args.replay_output or reports
    if args.replay_output:
        output.mkdir(parents=True)
    require(not (output/"summary.json").exists() and not any(output.glob("*-replay-*.json")),
            "use a new --replay-output directory for another offline check")
    trials = control_trials(reports)
    skipped = []
    for (case, _), name in zip(PLAN, expected, strict=True):
        if name not in names or name in summary["unknown_usage"] or name in summary["not_launched"]:
            skipped.append(name)
            continue
        original = records.report(reports/name, "live")
        records.same(baselines[case], original, records.BINDING)
        if "evidence" not in original:
            skipped.append(name)
            continue
        result = compare.replay_trial(args.binary, args.inputs, reports/name, timings=timings, output=output)
        trials.extend([(case, name, original), (case, name.replace("-live-", "-replay-"), result)])
    lean, path = environment()
    checked = fresh.audit(fresh.collect(trials, args.inputs), lean, path)
    require(identity(args) == build, "candidate changed during replay")
    check_files(output, timings)
    complete = live_run["finished"] and not skipped and summary["confirmed_launches"] == compare.MAX_LAUNCHES
    outcomes = {mode: dict(Counter(r["status"] for case, _, r in trials
                                  if r["mode"] == mode and case in compare.ALL_CASES))
                for mode in ("direct", "enumerate", "live", "replay")}
    write(output/"summary.json", dict(build=build, live_sha256=worker.checksum(reports/"live.json"),
                                      complete=complete, usage=summary, unreplayed=skipped, outcomes=outcomes,
                                      timings=timings, fresh=checked))
    print(worker.canonical(dict(complete=complete, outcomes=outcomes, usage=summary)))
    require(complete, "incomplete comparison, see summary.json for unreplayed cases")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--commit", required=True, help="full reviewed candidate commit")
    parser.add_argument("--binary", type=Path, required=True, help="candidate qleisli CLI")
    parser.add_argument("--reviewed-controls-sha256", metavar="DIGEST",
                        help="0.3.6 live and replay only, independently selected controls.json SHA-256")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--thinking", action="store_true",
                        help="opt in to the fixed 30-launch high-effort gpt-6-luna study")
    action.add_argument("--replay", action="store_true", help="repeat checked proposals offline")
    action.add_argument("--audit-controls", type=Path, metavar="FILE",
                        help="freshly replay deterministic controls only, writing a new external file")
    parser.add_argument("--replay-output", type=Path, help="new output directory for offline replay")
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    require(Path.cwd().resolve() == ROOT, "run from the repository root")
    require(not args.reports.resolve().is_relative_to(ROOT), "use an external report directory")
    if args.audit_controls:
        require(not args.audit_controls.resolve().is_relative_to(ROOT)
                and not args.audit_controls.resolve().is_relative_to(args.reports.resolve()),
                "write the offline audit outside both checkout and captures")
    if args.replay_output:
        require(args.replay and not args.replay_output.resolve().is_relative_to(ROOT),
                "--replay-output needs --replay and a new external directory")
    build = identity(args)
    if args.thinking:
        live(args, build)
    elif args.replay:
        replay(args, build)
    elif args.audit_controls:
        audit_controls(args, build)
    else:
        prepare(args, build)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, worker.Refusal) as error:
        raise SystemExit(str(error)) from None
