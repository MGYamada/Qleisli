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
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.35.0"
LAKE_BUILD = {
    "name": "qleisli_kernel",
    "defaultTargets": ["QleisliKernel", "qleisli-kernel"],
    "lean_lib": [{"name": "QleisliKernel", "roots": ["QleisliKernel", "Protocol"],
                  "globs": ["QleisliKernel.*", "Protocol.*", "Cli.+"]}],
    "lean_exe": [{"name": "qleisli-kernel", "root": "Main"}],
    "leanOptions": {"autoImplicit": False, "warningAsError": True},
}


# Explicit, shared allowlist of compile-time inputs outside lean-kernel.
_JUDGMENTS = "tests/fixtures/authoring_sessions/source-judgments-v033"
_LOWERING = "tests/fixtures/authoring_sessions/structural-lowering-v034"
_USAGE = "tests/fixtures/authoring_sessions/source-usage-v035"
_AFFINE = "tests/fixtures/authoring_sessions/affine-ownership-v035"
_CONTRACTS = "tests/fixtures/authoring_sessions/source-meaning-v036"
CHECKER_FIXTURES = (
    "tests/fixtures/interop/clean-reuse.qasm",
    f"{_JUDGMENTS}/attempt-05/leaf.qli",
    f"{_JUDGMENTS}/attempt-05/main.qli",
    f"{_JUDGMENTS}/attempt-05/Qlirgo.toml",
    f"{_JUDGMENTS}/caller.qlv3.hex",
    f"{_JUDGMENTS}/project.qirf",
    f"{_LOWERING}/attempt-01/leaf.qli",
    f"{_LOWERING}/attempt-01/main.qli",
    f"{_LOWERING}/attempt-01/Qlirgo.toml",
    f"{_LOWERING}/attempt-03/main.qli",
    f"{_LOWERING}/caller.qlv3.hex",
    f"{_LOWERING}/project.qirf",
    f"{_LOWERING}/branches.qlv3.hex",
    f"{_LOWERING}/branches.qirf",
    f"{_CONTRACTS}/attempt-01/main.qli",
    f"{_CONTRACTS}/attempt-01/Qlirgo.toml",
    f"{_CONTRACTS}/caller.qlv3.hex",
    f"{_CONTRACTS}/project.qirf",
    f"{_USAGE}/attempt-03/main.qli",
    f"{_USAGE}/attempt-03/Qlirgo.toml",
    f"{_USAGE}/attempt-05/main.qli",
    f"{_USAGE}/caller.qlv3.hex",
    f"{_USAGE}/project.qirf",
    f"{_USAGE}/affine.qlv3.hex",
    f"{_USAGE}/affine-moved.qlv3.hex",
    f"{_USAGE}/affine.qirf",
    f"{_USAGE}/workspace.qlv3.hex",
    f"{_USAGE}/workspace.qirf",
    f"{_AFFINE}/attempt-01/main.qli",
    f"{_AFFINE}/attempt-01/Qlirgo.toml",
    f"{_AFFINE}/counterexample/main.qli",
)
LEAN_REVISION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
POLICY = ("scripts/SourceAudit.lean", "scripts/lean-syntax.txt", "scripts/check_lean_kernel.py")
METADATA = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")
WORKERS = min(4, os.cpu_count() or 1)


def lake_config_errors(package: Path) -> list[str]:
    alternate = package / "lakefile.lean"
    errors = []
    if alternate.exists() or alternate.is_symlink():
        errors.append("executable kernel must use only lakefile.toml")
    manifest = tomllib.loads((package / "lakefile.toml").read_text(encoding="utf-8"))
    version = manifest.pop("version", None)
    if not isinstance(version, str) or not version:
        errors.append("kernel lakefile.toml must specify a package version")
    if "require" in manifest:
        errors.append("executable kernel must have no external Lake requirements")
        del manifest["require"]
    options = manifest.get("leanOptions")
    if isinstance(options, dict):
        # TOML integers and booleans compare equal in Python. Check the pinned
        # option values by identity before comparing the manifest structure.
        for key, expected in LAKE_BUILD["leanOptions"].items():
            if options.get(key) is not expected:
                errors.append(f"kernel lakefile.toml must pin leanOptions.{key} to {str(expected).lower()}")
    for key in sorted(manifest.keys() | LAKE_BUILD.keys()):
        if key not in manifest or key not in LAKE_BUILD or manifest[key] != LAKE_BUILD[key]:
            errors.append(f"kernel lakefile.toml does not match the approved {key} configuration")
    return errors


def require(value, reason):
    if not value:
        raise ValueError(reason)


def layout_errors(package: Path) -> list[str]:
    def unique_fields(pairs):
        fields = dict(pairs)
        require(len(fields) == len(pairs), "duplicate Lake manifest field")
        return fields

    errors = []
    try:
        for name in METADATA:
            require(not (package / name).is_symlink(), f"linked package metadata: {name}")
        errors.extend(lake_config_errors(package))
        if (package / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
            errors.append(f"executable kernel must use {TOOLCHAIN}")
        lock = json.loads((package / "lake-manifest.json").read_text(encoding="utf-8"),
                          object_pairs_hook=unique_fields)
        if (not isinstance(lock, dict) or lock.get("fixedToolchain") is not False or
                lock != dict(version="1.2.0", packagesDir=".lake/packages", packages=[],
                             name="qleisli_kernel", lakeDir=".lake", fixedToolchain=False)):
            errors.append("executable kernel manifest must pin its paths and contain zero external packages")
    except (OSError, ValueError) as error:
        errors.append(f"kernel package metadata: {error}")
    return errors


def source_paths(root):
    """Only map canonical module names to files. Lean owns the entire import policy."""
    package = root / "lean-kernel"
    require(not package.is_symlink(), "linked kernel package")
    errors = layout_errors(package)
    require(not errors, "\n".join(errors))
    paths = {}

    def fail(error):
        raise error

    for base in (package, root / "lean/Qleisli/Semantics"):
        require(base.resolve() == root.resolve() / base.relative_to(root), f"linked source directory: {base}")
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
                require(not path.is_symlink(), f"linked source: {path}")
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
    files = list(paths.values()) + [root / "lean-kernel" / name for name in METADATA]
    for fixture in CHECKER_FIXTURES:
        path = root / fixture
        require(path.resolve() == root.resolve() / fixture, f"linked fixture: {fixture}")
        files.append(path)
    return {p.relative_to(root).as_posix(): digest(p) for p in files}


def lean_panicked(result):
    # Lake can relay a child process's stderr as ordinary informational
    # output. A zero exit status is insufficient on either stream.
    return any(re.search(r"\bPANIC\b", stream) for stream in (result.stdout, result.stderr))


def invoke(command, root, env, data=None):
    result = subprocess.run(command, cwd=root, env=env, input=None if data is None else json.dumps(data),
                            text=True, capture_output=True, timeout=600)
    require(result.returncode == 0 and not lean_panicked(result), (result.stdout + result.stderr).strip() or
            f"{command[0]} failed with exit {result.returncode}")
    return result.stdout.strip()


def build_environment(prefix=None, environment=None):
    """Select the checked installation and exclude ambient compiler overrides."""
    env = dict(os.environ if environment is None else environment)
    for key in list(env):
        if key in ("LEAN", "LAKE") or key.startswith(("LEAN_", "LAKE_", "DYLD_", "LD_")):
            del env[key]
    if prefix:
        env.update(LEAN_SYSROOT=str(prefix), PATH=str(Path(prefix) / "bin") + os.pathsep + env["PATH"])
    return env


class Auditor:
    """Build once per check. No candidate module or Lake plugins are on the tool path."""

    def __init__(self, root, directory, environment=None):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=False)
        env = build_environment(environment=environment)
        prefix = Path(invoke(["lean", "--print-prefix"], root / "lean-kernel", env)).resolve(strict=True)
        lean = prefix / "bin/lean"
        require(invoke([lean, "--githash"], directory, env) == LEAN_REVISION and
                invoke([lean, "--short-version"], directory, env) == "4.35.0",
                "source audit requires the reviewed Lean 4.35.0 revision")
        env = build_environment(prefix, env)
        env["LEAN_NUM_THREADS"] = "2"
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
        result = json.loads(invoke([self.binary, "check"], root, {**self.env, "LEAN_PATH": str(output)}, request))
        require(isinstance(result, list) and len(result) == 2 and type(result[0]) is int and
                result[0] >= 0 and isinstance(result[1], list) and all(p in CHECKER_FIXTURES for p in result[1])
                and (name == "Tests" or target.is_file()),
                f"missing or malformed source audit result for {name}")
        return result

    def audit(self, root, jobs, *, expected_graph=None):
        graph = self.plan(root)
        if expected_graph is not None:
            require(expected_graph == graph, "staged import graph differs")
        # Audit.lean is a separately reviewed metaprogram. Its header was
        # checked against both roots and the test closure in plan().
        order = TopologicalSorter({n: graph.keys() & set(deps) for n, deps in graph.items() if n != "Audit"})
        order.prepare()
        output = self.directory / "modules"
        output.mkdir()
        completed = {}
        fixtures = set()
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            pending = {}
            while order.is_active():
                for name in order.get_ready():
                    pending[executor.submit(self.check, root, output, name, graph[name])] = name
                for task in wait(pending, return_when=FIRST_COMPLETED).done:
                    name = pending.pop(task)
                    try:
                        completed[name], paths = task.result()
                        fixtures.update(paths)
                    except Exception as error:
                        for other in pending:
                            other.cancel()
                        raise ValueError(f"{name}: {error}") from error
                    order.done(name)
                if len(completed) % 50 == 0:
                    print(f"Audited {len(completed)} modules", flush=True)
        require(completed.keys() == graph.keys() - {"Audit"}, "incomplete structural audit")
        require(fixtures == set(CHECKER_FIXTURES),
                f"unreferenced build fixtures: {sorted(set(CHECKER_FIXTURES) - fixtures)}")
        return graph, completed


def policy_snapshot(root=ROOT):
    return {name: digest(root / name) for name in POLICY}


def bind_inputs(root, original=None):
    report = dict(revision=LEAN_REVISION, inputs=snapshot(root), policy=policy_snapshot())
    if original is not None:
        # Native packages omit the external Mathlib reference tree. Retain
        # its source hashes and validate its one-way edges in the original.
        original = original.resolve()
        files = snapshot(original)
        kernel = {name: sha for name, sha in files.items() if not name.startswith("lean/")}
        require(kernel == report["inputs"], "staged sources differ from the checked original")
        require(policy_snapshot(original) == policy_snapshot(root) == report["policy"],
                "staged source policy differs from the checked original")
        report["original"] = dict(root=str(original), inputs=files)
    return report


def verify_inputs(root, report):
    require(report["inputs"] == snapshot(root) and report["policy"] == policy_snapshot(),
            "source or policy changed during the checked build")
    if "original" in report:
        original = Path(report["original"]["root"])
        require(snapshot(original) == report["original"]["inputs"] and
                policy_snapshot(original) == policy_snapshot(root) == report["policy"],
                "original source, reference header or staged policy changed during the checked build")


def audit(root, jobs=WORKERS, environment=None, *, original=None, expected_prefix=None):
    report = bind_inputs(root, original)
    with tempfile.TemporaryDirectory(prefix="qleisli-source-audit-") as directory:
        checker = Auditor(root, Path(directory).resolve() / "build", environment)
        if expected_prefix is not None:
            require(checker.toolchain == expected_prefix.resolve(), "different Lean toolchain selected")
        original_graph = checker.plan(original) if original is not None else None
        graph, completed = checker.audit(root, jobs, expected_graph=original_graph)
    verify_inputs(root, report)
    report.update(toolchain=str(checker.toolchain), imports=graph, commands=completed)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--jobs", type=int, default=WORKERS)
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
