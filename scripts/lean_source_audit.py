#!/usr/bin/env python3
"""Run the standalone Lean source audit in a private, dependency-ordered build.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_lean_kernel import ROOT, TOOLCHAIN, lake_config_errors
from package_lean_kernel import CHECKER_FIXTURES

LEAN_REVISION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
POLICY = ("scripts/SourceAudit.lean", "scripts/lean-syntax.txt", "scripts/lean_source_audit.py")


def require(value, reason):
    if not value:
        raise ValueError(reason)


def source_paths(root):
    """Only map canonical module names to files. Lean owns the entire import policy."""
    package = root / "lean-kernel"
    errors = lake_config_errors(package)
    require(not errors, "\n".join(errors))
    require((package / "lean-toolchain").read_text().strip() == TOOLCHAIN, "wrong Lean toolchain")
    require(json.loads((package / "lake-manifest.json").read_text()).get("packages") == [],
            "the executable kernel must have no external Lake dependencies")
    paths = {}

    def fail(error):
        raise error

    for base in (package, root / "lean/Qleisli/Semantics"):
        if base != package and not base.exists():
            continue
        for directory, children, files in os.walk(base, onerror=fail):
            folder = Path(directory)
            if folder == package and ".lake" in children:
                children.remove(".lake")
            for child in children:
                require(not (folder / child).is_symlink(), f"linked source directory: {folder / child}")
            for file in files:
                if not file.endswith(".lean"):
                    continue
                path = folder / file
                relative = path.relative_to(package if base == package else root / "lean")
                parts = relative.with_suffix("").parts
                require(all(p.isascii() and p.replace("_", "x").isalnum() for p in parts),
                        f"noncanonical module path: {path}")
                require(base != package or parts[0] != "Qleisli", f"unowned kernel module: {path}")
                name = ".".join(parts)
                require(name not in paths, f"ambiguous module name: {name}")
                paths[name] = path
    return dict(sorted(paths.items()))


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"missing or linked source: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot(root):
    paths = source_paths(root)
    files = list(paths.values()) + [root / "lean-kernel" / name for name in
                                    ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
    files += [root / name for name in CHECKER_FIXTURES]
    return {p.relative_to(root).as_posix(): digest(p) for p in files}


def invoke(command, root, env, data=None):
    result = subprocess.run(command, cwd=root, env=env, input=None if data is None else json.dumps(data),
                            text=True, capture_output=True, timeout=600)
    require(result.returncode == 0, (result.stdout + result.stderr).strip() or
            f"{command[0]} failed with exit {result.returncode}")
    return result.stdout.strip()


class Auditor:
    """Build once per check. No candidate module or Lake plugins are on the tool path."""

    def __init__(self, root, directory, environment=None):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=False)
        env = dict(os.environ if environment is None else environment)
        for key in list(env):
            if key.startswith(("LEAN_", "DYLD_", "LD_")):
                del env[key]
        prefix = Path(invoke(["lean", "--print-prefix"], root / "lean-kernel", env)).resolve(strict=True)
        lean = prefix / "bin/lean"
        require(invoke([lean, "--githash"], directory, env) == LEAN_REVISION and
                invoke([lean, "--short-version"], directory, env) == "4.35.0",
                "source audit requires the reviewed Lean 4.35.0 revision")
        env.update(LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="2")
        self.toolchain = prefix
        self.binary = directory / "source-audit"
        generated = directory / "SourceAudit.c"
        source = Path(__file__).with_name("SourceAudit.lean").resolve(strict=True)
        invoke([lean, "-DwarningAsError=true", "--root=" + str(source.parent),
                "-c", generated, source], directory, env)
        # -leanshared selects leanc's shared mode. Name Lean's libraries
        # explicitly after the object, in Lake's leanSharedDynlibs order.
        # The frontend needs their initializers when elaborating tactics.
        invoke([prefix / "bin/leanc", "-O1", "-o", self.binary, generated,
                "-leanshared", "-Wl,-rpath," + str(prefix / "lib/lean"),
                "-lleanshared", "-lleanshared_2", "-lleanshared_1", "-lInit_shared"],
               directory, env)
        self.env = env

    def plan(self, root):
        paths = source_paths(root)
        modules = json.loads(invoke([self.binary, "plan"], root, self.env, list(paths)))
        graph = {row["name"]: row["imports"] for row in modules}
        require(len(graph) == len(modules) and
                graph.keys() == {n for n, p in paths.items() if p.is_relative_to(root / "lean-kernel")},
                "source audit returned an incomplete import graph")
        return graph

    def check(self, root, output, name, imports):
        target = output / (name.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        request = dict(name=name, imports=imports, fixtures=CHECKER_FIXTURES, output=str(target))
        result = invoke([self.binary, "check"], root, {**self.env, "LEAN_PATH": str(output)}, request)
        require(result.isdecimal() and (name == "Tests" or target.is_file()),
                f"missing or malformed source audit result for {name}")
        return int(result)

    def audit(self, root, jobs):
        graph = self.plan(root)
        # Audit.lean is a separately reviewed metaprogram. Its header was
        # checked against both roots and the test closure in plan().
        order = TopologicalSorter({n: graph.keys() & set(deps) for n, deps in graph.items() if n != "Audit"})
        order.prepare()
        output = self.directory / "modules"
        output.mkdir()
        completed = {}
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            pending = {}
            while order.is_active():
                for name in order.get_ready():
                    pending[executor.submit(self.check, root, output, name, graph[name])] = name
                for task in wait(pending, return_when=FIRST_COMPLETED).done:
                    name = pending.pop(task)
                    try:
                        completed[name] = task.result()
                    except Exception:
                        for other in pending:
                            other.cancel()
                        raise
                    order.done(name)
                if len(completed) % 50 == 0:
                    print(f"Audited {len(completed)} modules", flush=True)
        require(completed.keys() == graph.keys() - {"Audit"}, "incomplete structural audit")
        return graph, completed


def audit(root, jobs, environment=None):
    before = snapshot(root)
    policy = {name: digest(ROOT / name) for name in POLICY}
    with tempfile.TemporaryDirectory(prefix="qleisli-source-audit-") as directory:
        checker = Auditor(root, Path(directory).resolve() / "build", environment)
        graph, completed = checker.audit(root, jobs)
    require(before == snapshot(root) and policy == {name: digest(ROOT / name) for name in POLICY},
            "source or policy changed during the structural check")
    return dict(revision=LEAN_REVISION, inputs=before, policy=policy, imports=graph, commands=completed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    report = {}
    try:
        report.update(audit(args.root.resolve(), args.jobs))
        commands = report["commands"]
        print(f"Lean reviewed {sum(commands.values())} commands in {len(commands)} modules.")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        print(f"Lean source audit: {error}", file=sys.stderr)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return int("error" in report)


if __name__ == "__main__":
    sys.exit(main())
