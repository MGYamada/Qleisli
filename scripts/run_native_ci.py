#!/usr/bin/env python3
"""Run every retained native comparison on one freshly audited CI checkout.

This schedules checks, not evidence reuse: no cached project outputs or reports
can authorize a task skip. Each task keeps its own log and record directory.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import native_harness
import native_driver_bundle
from ci_runtime import (LEAN_TOOLCHAIN, RUST_TOOLCHAIN, execution_environment,
                        is_cargo_test, launch_command, record_command, run_task as run_ci_task)

run_task = partial(run_ci_task, require_rust_tests=True)

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / ".github/ci/native-comparisons.json"
TASK_ENVIRONMENT = {"QLEISLI_HIERARCHY_KERNEL", "QLEISLI_KERNEL"}
# Independent generated Cargo clients have distinct package and binary names.
# Only these commands may share a *fresh* dependency target in the opt-in arm.
RUST_CLIENTS = {
    'lean-exact': 'exact-test', 'lean-finite': 'finite-test', 'lean-raw': 'raw-test',
    'lean-observation': 'observation-test', 'lean-raw-completion': 'raw-completion',
    'lean-branch-function': 'branch-functions',
}


def load_tasks(path: Path) -> list[dict]:
    manifest = json.loads(path.read_text())
    if set(manifest) != {"format", "tasks"} or manifest["format"] != 1:
        raise ValueError("unknown comparison manifest format")
    tasks = manifest["tasks"]
    if not isinstance(tasks, list) or not tasks:
        raise ValueError("empty comparison coverage")
    ids = set()
    for task in tasks:
        if not isinstance(task, dict) or not {"id", "name", "commands"} <= task.keys() or task.keys() - {"id", "name", "commands", "env"}:
            raise ValueError("invalid comparison task")
        identifier = task["id"]
        if not isinstance(identifier, str) or not re.fullmatch(r"[a-z0-9-]+", identifier) or identifier in ids:
            raise ValueError("invalid or duplicate comparison id")
        ids.add(identifier)
        if not isinstance(task["name"], str) or not task["name"] or not isinstance(task["commands"], list) or not task["commands"]:
            raise ValueError("missing comparison commands")
        for command in task["commands"]:
            if not isinstance(command, list) or not command or any(not isinstance(arg, str) or not arg or "\x00" in arg for arg in command):
                raise ValueError("invalid comparison command")
            if Path(command[0]).name in {"cargo", "rustc", "rustdoc"} and any(
                    arg.startswith("+") and arg != "+" + RUST_TOOLCHAIN for arg in command[1:]):
                raise ValueError("comparison command overrides the pinned Rust toolchain")
        env = task.get("env", {})
        if not isinstance(env, dict) or any(not isinstance(key, str) or not re.fullmatch(r"[A-Z_][A-Z_0-9]*", key) or not isinstance(value, str) or "\x00" in value for key, value in env.items()):
            raise ValueError("invalid comparison environment")
        if env.keys() - TASK_ENVIRONMENT:
            raise ValueError("comparison environment is not in the reviewed allowlist")
    return tasks


def select_tasks(tasks: list[dict], requested: list[str], hosted: bool = False) -> list[dict]:
    """Named local reproduction never changes the hosted coverage requirement."""
    if not requested:
        return tasks
    if hosted:
        raise ValueError("hosted native comparisons require every group")
    known = {task["id"] for task in tasks}
    if len(set(requested)) != len(requested) or not set(requested) <= known:
        raise ValueError("unknown or duplicate comparison selection")
    return [task for task in tasks if task["id"] in requested]


def source_binding(root: Path, expected_head: str | None, environment: dict | None = None) -> dict:
    environment = execution_environment() if environment is None else environment
    def output(command, directory=root):
        return subprocess.check_output(command, cwd=directory, env=environment, text=True).strip()

    head = output(["git", "rev-parse", "HEAD"])
    if expected_head and head != expected_head:
        raise ValueError("comparison checkout differs from GITHUB_SHA")
    changed = output(["git", "status", "--porcelain=v1", "--untracked-files=all"])
    if changed:
        raise ValueError("comparison checkout has tracked or untracked changes:\n" + changed)
    pin = (root / "lean-kernel/lean-toolchain").read_text().strip()
    if pin != LEAN_TOOLCHAIN:
        raise ValueError("unexpected Lean toolchain pin")
    lean = output(["lake", "env", "lean", "--version"], root / "lean-kernel")
    rust = output(["rustc", "--version"])
    cargo = output(["cargo", "--version"])
    lean_release = LEAN_TOOLCHAIN.rsplit(":v", 1)[1]
    if (not lean.startswith(f"Lean (version {lean_release},")
            or not rust.startswith(f"rustc {RUST_TOOLCHAIN} ")
            or not cargo.startswith(f"cargo {RUST_TOOLCHAIN} ")):
        raise ValueError("native comparison toolchain mismatch")
    return dict(head=head, lean_pin=pin, lean_version=lean, rust_version=rust,
                cargo_version=cargo, environment=environment)


def verify_coverage(report: dict, tasks: list[dict], binding: dict, manifest_hash: str) -> None:
    if report.get("binding") != binding or report.get("manifest_sha256") != manifest_hash:
        raise ValueError("comparison report source/toolchain/manifest mismatch")
    results = report.get("tasks", [])
    expected = {task["id"] for task in tasks}
    if not isinstance(results, list) or len(results) != len(expected) or {row["id"] for row in results} != expected:
        raise ValueError("missing, extra or duplicate comparison results")
    by_id = {row["id"]: row for row in results}
    for task in tasks:
        result = by_id[task["id"]]
        if result.get("status") != "passed" or len(result.get("commands", [])) != len(task["commands"]):
            raise ValueError(f"failed or incomplete comparison: {task['id']}")
        for observed, template in zip(result["commands"], task["commands"]):
            command = record_command(template, Path(result["log"]).parent)
            if (observed.get("command") != command or observed.get("executed_command") != launch_command(command)
                    or observed.get("status") != "passed" or type(observed.get("exit_code")) is not int
                    or observed["exit_code"] != 0):
                raise ValueError(f"wrong or failed comparison command: {task['id']}")
            if is_cargo_test(launch_command(command)):
                count = observed.get("tests_passed")
                if type(count) is not int or count <= 0:
                    raise ValueError(f"missing positive test count: {task['id']}")


def canonical_task_environment(task: dict, root: Path) -> dict:
    """Keep explicit checker selections, with one spelling per selected path.

    Cargo tracks the raw QLEISLI_KERNEL value in build.rs. Relative and absolute
    spellings of the same checker must not invalidate its shared target between
    workers. Do not mutate the source manifest or replace a different selection.
    """
    if not task.get("env"):
        return task
    return task | {"env": {key: str((root / value).resolve()) if value else value
                           for key, value in task["env"].items()}}


def execute(tasks: list[dict], root: Path, directory: Path, workers: int, timeout: float,
            environment: dict | None = None, drivers=None, *, trace_drivers=False,
            prepare_shared=None) -> list[dict]:
    if workers not in (1, 2, 4):
        raise ValueError("workers must be 1, 2 or 4")
    if prepare_shared is not None and (not trace_drivers or workers == 1 or drivers is not None
            or len(tasks) != len(native_driver_bundle.MODULES)
            or {task["id"] for task in tasks} != set(native_driver_bundle.MODULES)
            or any(task.get("env") for task in tasks)):
        raise ValueError("parallel preparation requires the entire traced shadow selection")
    results = []
    environment = execution_environment() if environment is None else environment
    if any(task.get("env", {}).keys() - TASK_ENVIRONMENT for task in tasks):
        raise ValueError("comparison environment is not in the reviewed allowlist")
    if (native_driver_bundle.ENVIRONMENT | {native_harness.TRACE_ENV, 'CARGO_TARGET_DIR'}) & environment.keys():
        raise ValueError("the native runner owns the driver target and selection")

    def task_environment(task):
        if task['id'] not in native_driver_bundle.MODULES:
            return environment
        selected = environment.copy()
        if trace_drivers:
            selected[native_harness.TRACE_ENV] = str(directory / task['id'] / 'trace')
        if drivers is not None:
            path, checksum = drivers
            selected.update({native_driver_bundle.BUNDLE_ENV: str(path),
                             native_driver_bundle.DIGEST_ENV: checksum,
                             native_driver_bundle.SELECTOR_ENV: task['id']})
            if task['id'] in RUST_CLIENTS:
                selected['CARGO_TARGET_DIR'] = target
        return selected

    def record(result):
        results.append(result)
        print(f"{result['status']}: {result['id']} ({result['seconds']:.1f}s)", flush=True)
        if result["status"] != "passed":
            print(Path(result["log"]).read_text(), flush=True)

    # Keep this group alone, including its shared-file prefix and bounded corpus
    # pairs, before the pooled groups. Retain every command's existing timeout.
    # A recorded failure still leaves all other selected groups to execute.
    for task in tasks:
        if task["id"] == "native-paths":
            record(run_task(canonical_task_environment(task, root), root,
                            directory / task["id"], timeout, task_environment(task)))
    # A new target per execution keeps Cargo's dependency lock local to the
    # six clients. Never share the host tool's target or retain client binaries.
    with (tempfile.TemporaryDirectory(dir=directory, prefix=".oracle-") as target,
          ThreadPoolExecutor(max_workers=workers) as pool):
        if prepare_shared is not None:
            drivers = prepare_shared(Path(target))
            if not drivers:
                raise ValueError("missing shadow drivers after parallel preparation")
        futures = {pool.submit(run_task, canonical_task_environment(task, root), root,
                               directory / task["id"], timeout, task_environment(task)): task
                   for task in tasks if task["id"] != "native-paths"}
        for future in as_completed(futures):
            record(future.result())
    return sorted(results, key=lambda row: row["id"])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=(1, 2, 4), default=4)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--plan", action="store_true", help="print exact commands without building or running them")
    parser.add_argument("--task", action="append", default=[], help="local reproduction of a named manifest group")
    parser.add_argument("--shared-drivers", action="store_true",
                        help="opt into a fresh regression-driver bundle; shadow validation is still required")
    args = parser.parse_args()
    if not args.plan and args.output is None:
        parser.error("--output is required when executing comparisons")
    report = dict(format=1, status="failed", workers=args.workers,
                  run_id=os.environ.get("GITHUB_RUN_ID"), attempt=os.environ.get("GITHUB_RUN_ATTEMPT"))
    started = time.monotonic()
    created_output = False
    try:
        if not args.plan:
            args.output = args.output.resolve()
            args.output.mkdir(parents=True, exist_ok=False)
            created_output = True
        all_tasks = load_tasks(MANIFEST)
        tasks = select_tasks(all_tasks, args.task, os.environ.get("GITHUB_ACTIONS") == "true")
        if (native_driver_bundle.ENVIRONMENT | {native_harness.BUILD_ENV, native_harness.TRACE_ENV}) & os.environ.keys():
            raise ValueError('the native runner owns its fresh driver selection')
        selected_drivers = native_driver_bundle.task_ids(tasks) if args.shared_drivers else []
        if args.shared_drivers and not args.task and set(selected_drivers) != set(native_driver_bundle.MODULES):
            raise ValueError('incomplete shared native driver inventory')
        report.update(coverage="selected-local-groups" if args.task else "complete-native-manifest",
                      driver_harness='shared-opt-in' if args.shared_drivers else 'fresh-standalone',
                      selected_drivers=selected_drivers,
                      expected_ids=[task["id"] for task in tasks],
                      omitted_ids=[task["id"] for task in all_tasks if task not in tasks])
        if args.plan:
            print(json.dumps(dict(report, status="not-run", tasks=tasks,
                                  prerequisites=["clean source and pinned tools", "native library", "Rust all-target build"]), indent=2))
            return 0
        # Refuse stale output directories; every invocation must actually execute.
        report["tasks"] = [dict(id=task["id"], status="not-run", reason="preparation did not complete",
                                commands=task["commands"]) for task in tasks]
        manifest_hash = hashlib.sha256(MANIFEST.read_bytes()).hexdigest()
        # Build and execute under the same native-test cfg. Selecting the
        # checker only after host-build invalidates every just-built test.
        environment = execution_environment() | {
            "QLEISLI_KERNEL": str((ROOT / "lean-kernel/.lake/build/bin/qleisli-kernel").resolve())}
        binding = source_binding(ROOT, os.environ.get("GITHUB_SHA"), environment)
        report.update(binding=binding, manifest_sha256=manifest_hash, expected_ids=[task["id"] for task in tasks])
        build_path = args.output / "native-build.json"
        report["native_build_commands"] = []
        native_harness.prepare(build_path, report["native_build_commands"])
        drivers = None
        if args.shared_drivers:
            report['driver_build_commands'] = []
            preparation = time.monotonic()
            drivers = native_driver_bundle.prepare(args.output / 'drivers', selected_drivers,
                                                  report['driver_build_commands'], build_path)
            report['driver_preparation'] = dict(status='prepared-not-executed',
                                              seconds=time.monotonic() - preparation,
                                              rust_clients=sorted(set(selected_drivers) & RUST_CLIENTS.keys()),
                                              record=str(drivers[0]), sha256=drivers[1])
        # Every source driver sees the same compiler before workers start. This
        # removes an implicit dependency on whichever comparison first happens
        # to run `cargo build`, while retaining fresh decisions in every test.
        host_build = dict(id="host-build", commands=[["cargo", "build", "--locked", "--all-targets"]])
        report["host_build"] = run_task(host_build, ROOT, args.output / "host-build", 900, environment)
        if report["host_build"]["status"] != "passed":
            raise ValueError("native comparison host build failed: " + report["host_build"]["log"])
        report["tasks"] = execute(tasks, ROOT, args.output, args.workers, 900,
                                  environment | {native_harness.BUILD_ENV: str(build_path)}, drivers)
        native_harness.validate(build_path)
        if source_binding(ROOT, os.environ.get("GITHUB_SHA"), environment) != binding or hashlib.sha256(MANIFEST.read_bytes()).hexdigest() != manifest_hash:
            raise ValueError("source or toolchain changed during comparisons")
        verify_coverage(report, tasks, binding, manifest_hash)
        report["status"] = "passed"
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as failure:
        report["error"] = str(failure)
        print(f"Native CI: {failure}", file=sys.stderr)
    report["elapsed_seconds"] = time.monotonic() - started
    # Never overwrite a prior run when the fresh-directory check failed.
    if created_output:
        (args.output / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
