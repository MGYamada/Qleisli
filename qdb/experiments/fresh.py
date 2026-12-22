"""Offline replay of the reconstructed, kernel-checked QDB scripts."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from records import reconstruct, require, worker

IMPORT = "import QPTL.UnitaryEquiv\n"


def collect(trials, inputs):
    """Deduplicate only identical scripts. Keep the binding of every individual trial."""
    checked = {}
    for case, name, result in trials:
        source = reconstruct(case, result, inputs)
        if source is None:
            continue
        group = checked.setdefault(source, dict(axioms=result["axioms"], trials={}))
        require(group["axioms"] == result["axioms"], "different axiom report for the same proof")
        require(name not in group["trials"], "duplicate trial")
        group["trials"][name] = result["obligation_sha256"]
    return checked


def combined(checked):
    require(checked, "no checked scripts to verify")
    pieces = [IMPORT]
    scripts = {}
    for i, (source, group) in enumerate(checked.items()):
        require(source.startswith(IMPORT), "unexpected proof template")
        # Use generated names exclusively. No report text is interpolated into Lean.
        namespace = f"Trial{i}"
        pieces.extend([f"namespace {namespace}\n", source.removeprefix(IMPORT), f"end {namespace}\n"])
        scripts[f"{namespace}.QDB.original"] = dict(lean_sha256=worker.digest(source), **group)
    return "".join(pieces), scripts


def audit(checked, lean, path):
    source, scripts = combined(checked)
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        module = "QDBChecked"
        (work/f"{module}.lean").write_text(source)
        # leanchecker asks 'lean' for its sysroot. Only the pinned toolchain
        # can answer, even if the host PATH contains another Lean installation.
        env = dict(HOME=directory, TMPDIR=directory, PATH=str(lean.parent), LEAN_PATH=path)
        compile_result = subprocess.run(
            [lean, "-j1", "-DwarningAsError=true", "-DautoImplicit=false",
             "-o", f"{module}.olean", f"{module}.lean"],
            cwd=work, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=120, check=True)
        observed = {}
        for line in compile_result.stdout.decode().splitlines():
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match and match[1] not in observed, "unexpected duplicate or malformed axiom report")
            observed[match[1]] = sorted(match[2].split(", "))
        require(observed == {k: v["axioms"] for k, v in scripts.items()}, "axiom audit failed")
        env["LEAN_PATH"] = directory+os.pathsep+path
        checked_module = worker.checksum(work/f"{module}.olean")
        fresh = subprocess.run([lean.with_name("leanchecker"), "--fresh", "--verbose", module],
                               cwd=work, env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=900, check=True)
        require(fresh.stdout.decode().strip() == f"replaying {module} with --fresh"
                and checked_module == worker.checksum(work/f"{module}.olean"),
                "missing fresh replay or altered module")
    return dict(scripts=scripts, source_sha256=worker.digest(source), olean_sha256=checked_module,
                fresh_module=module, elapsed_ms=int((time.monotonic()-started)*1000))
