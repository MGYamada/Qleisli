#!/usr/bin/env python3
"""Run the pinned Lake build with pre-elaboration checks in a cold CI job.

No build product, pointer or pass bit is consumed from another job.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_lean_kernel import (Auditor, CHECKER_FIXTURES, LEAN_REVISION, ROOT, WORKERS,
                               audit, digest, lean_panicked, policy_snapshot, require, snapshot, verify_inputs)

BOOTSTRAP = ("QleisliKernel.Interference", "Protocol.Qirf")
LIBRARY = ("QleisliKernel", "+Main")
BUILDER = Path(__file__).with_name("SourceBuild.lean").resolve()


def closure(graph, roots):
    found = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in found and name in graph:
            todo.extend(graph[name])
            found.add(name)
    require(set(roots) <= found, "missing required root")
    return found


def artifacts(package, name):
    relative = name.replace(".", "/")
    build = package / ".lake/build"
    return {ext: build / parent / f"{relative}.{ext}" for ext, parent in
            [("olean", "lib/lean"), ("ilean", "lib/lean"), ("c", "ir"), ("setup.json", "ir")]}


def module_result(package, name, receipt):
    outputs = artifacts(package, name)
    args = json.loads((receipt / "args").read_bytes())
    source = package / (name.replace(".", "/") + ".lean")
    require(args == list(map(str, [source, "-o", outputs["olean"], "-i", outputs["ilean"],
                                  "-c", outputs["c"], "--setup", outputs["setup.json"], "--json"])),
            f"unexpected Lake command for {name}")
    count, fixtures = json.loads((receipt / "ok").read_bytes())
    require(type(count) is int and count >= 0 and type(fixtures) is list and
            all(path in CHECKER_FIXTURES for path in fixtures), f"invalid audit result for {name}")
    return dict(argv=args, count=count, fixtures=fixtures,
                outputs={kind: digest(path) for kind, path in outputs.items()})


def verify_phase(package, receipts, expected, report):
    """An old Lake trace alone cannot satisfy the fresh frontend requirement."""
    seen = {p.name for p in receipts.iterdir()}
    require(seen == expected, f"missing or unexpected audited modules: {sorted(seen ^ expected)}")
    lib = package / ".lake/build/lib/lean"
    require({p.relative_to(lib).as_posix() for p in lib.rglob("*.olean")} ==
            {n.replace(".", "/") + ".olean" for n in expected}, "unexpected library outputs")
    for name in sorted(expected):
        entry = module_result(package, name, receipts / name)
        require(report["modules"].setdefault(name, entry) == entry,
                f"bootstrap result changed for {name}")


def native_inputs(package, graph):
    build = package / ".lake/build"
    exe = build / "bin/qleisli-kernel"
    response = [json.loads(arg) for arg in exe.with_suffix(".rsp").read_text().splitlines()]
    # Keep every actual linker argument and compiler command in the same job.
    # Require precisely Main's runtime closure, excluding tests and audit tools.
    objects = [str(p) for p in (build / "ir").rglob("*.c.o.export")]
    runtime = closure(graph, ["Main"])
    expected = {str(artifacts(package, n)["c"]) + ".o.export" for n in runtime}
    require(set(objects) == expected and len(objects) == len(expected) and
            sorted(arg for arg in response if arg.endswith(".c.o.export")) == sorted(objects),
            "native object graph differs from Main")

    def trace(path):
        return json.loads(Path(str(path) + ".trace").read_bytes())["log"][0]["message"]

    return dict(link=trace(exe), response=response, executable=digest(exe),
                objects={path: dict(command=trace(path), sha256=digest(Path(path))) for path in objects})


def run_family(package, folder, env):
    library = folder / "bootstrap"
    shutil.copytree(package / ".lake/build/lib/lean", library)
    return subprocess.Popen(["bash", "../experimental/family-induction/run.sh",
                             "--proofs", library], cwd=package, env={**env, "LEAN_NUM_THREADS": "1"})


def checked_build(command, package, env):
    result = subprocess.run(command, cwd=package, env=env, capture_output=True, text=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    result.check_returncode()
    require(not lean_panicked(result), f"Lean PANIC during {command[0]}")


def proof_build(package, folder, env, bootstrap, library, report):
    """Publish the read-only proof snapshot after the early audit completes."""
    bootstrap()
    family = run_family(package, folder, env)
    try:
        library()
        checked_build(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], package, env)
    finally:
        report["family_status"] = family.wait()
    require(report["family_status"] == 0, "family proof replay failed")


def build(root, native, report, jobs=WORKERS):
    package = root / "lean-kernel"
    cache = package / ".lake"
    require(not cache.is_symlink() and not (cache / "build").is_symlink() and
            not (cache / "build").exists(), "cold audited Lake job requires an empty build directory")
    report.update(revision=LEAN_REVISION, inputs=snapshot(root), policy=policy_snapshot(),
                  phases=[], modules={})
    with tempfile.TemporaryDirectory(prefix="qleisli-ci-audit-") as private:
        folder = Path(private).resolve()
        tool = Auditor(root, folder / "tool")
        env = {**tool.env, "LEAN_NUM_THREADS": str(jobs)}
        graph = report["imports"] = tool.plan(root)
        planned = graph.keys() - {"Tests", "Audit"}
        plans, results = tool.directory / "plans", tool.directory / "results"
        plans.mkdir()
        results.mkdir()
        for name in planned:
            request = dict(name=name, imports=graph[name], fixtures=CHECKER_FIXTURES,
                           dependencies=sorted(closure(graph, [name]) - {name}),
                           output=str(artifacts(package, name)["olean"]))
            (plans / name).write_text(json.dumps(request))
        tools = [Path(__file__).resolve(), BUILDER, tool.binary,
                 *(tool.toolchain / "bin" / x for x in ("lean", "leanc", "lake", "clang"))]
        report["tools"] = {str(p): digest(p.resolve(strict=True)) for p in tools}

        def phase(targets, expected):
            frontend = [tool.toolchain / "bin/lean", "-DwarningAsError=true", "--run",
                        BUILDER, tool.binary, *targets]
            stock = [tool.toolchain / "bin/lake", "--no-build", "build", *targets]
            step = dict(role="native" if native else "library" if previous else "bootstrap",
                        command=list(map(str, frontend)), stock=list(map(str, stock)),
                        expected=sorted(expected - previous), status="failed")
            report["phases"].append(step)
            verify_inputs(root, report)
            try:
                checked_build(frontend, package, env)
                verify_phase(package, results, expected, report)
                checked_build(stock, package, env)
                verify_inputs(root, report)
                step["status"] = "passed"
            finally:
                attempts = {p.name for p in results.iterdir()}
                step["calls"] = {n: ("not-run" if n not in attempts else
                                     "passed" if (results / n / "ok").is_file() else "failed")
                                 for n in (attempts | expected) - previous}
                previous.update(step["calls"])

        previous = set()

        def complete():
            phase([] if native else LIBRARY, planned)
            report["commands"] = {n: entry["count"] for n, entry in report["modules"].items()}
            paths = set()
            if native:
                # Tests.lean needs every other module and runs alone. Check it
                # once per commit here, not again in the shorter library job.
                lib = package / ".lake/build/lib/lean"
                count, included = tool.check(root, lib, "Tests", graph["Tests"])
                report["commands"]["Tests"] = count
                paths.update(included)
            for entry in report["modules"].values():
                paths.update(entry["fixtures"])
            require(paths == set(CHECKER_FIXTURES), "fixture coverage differs")
            require(report["commands"].keys() == planned | ({"Tests"} if native else set()),
                    "incomplete command review")

        if native:
            complete()
            report["native"] = native_inputs(package, graph)
        else:
            proof_build(package, folder, env,
                        lambda: phase(["+" + n for n in BOOTSTRAP], closure(graph, BOOTSTRAP)),
                        complete, report)
        verify_inputs(root, report)
        require(report["tools"] == {str(p): digest(p.resolve(strict=True)) for p in tools},
                "auditor or compiler changed during the checked build")
        report["status"] = "passed"
        print(f'Lean reviewed {sum(report["commands"].values())} commands '
              f'in {len(report["commands"])} modules.')


def main():
    report = {"status": "failed"}
    path = None
    try:
        if sys.argv[1:] == ["native"]:
            # Only the fresh, isolated hosted smoke job supplies this path.
            # Every other source-check consumer performs an independent source
            # audit before its ordinary Lake build, including local and release.
            if "QLEISLI_CI_AUDIT_REPORT" not in os.environ:
                standalone = audit(ROOT)
                print(f'Lean reviewed {len(standalone["commands"])} modules before the stock build.')
                return 0
            candidate = Path(os.environ["QLEISLI_CI_AUDIT_REPORT"])
            native = True
        elif len(sys.argv) == 3 and sys.argv[1] == "library":
            candidate = Path(sys.argv[2])
            native = False
        else:
            raise ValueError("expected native or library REPORT")
        require(not candidate.resolve().is_relative_to(ROOT) and not candidate.exists() and
                not candidate.is_symlink(), "expected fresh external report")
        path = candidate.resolve()
        build(ROOT, native, report)
    except (IndexError, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        print(f"Audited Lake build: {error}", file=sys.stderr)
    if path is not None:
        with path.open("x", encoding="utf-8") as stream:
            json.dump(report, stream, indent=2, sort_keys=True)
            stream.write("\n")
    return int(report["status"] != "passed")


if __name__ == "__main__":
    sys.exit(main())
