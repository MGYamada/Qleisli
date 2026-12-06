"""Check an installed Qleisli/qlirgo pair in an empty user environment.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_qleisli_sources import check_bundled_std, file_digest, inventory, tool_result
from check_ratification_packet import json_object
from check_release_ready import require

PROJECT = """schema-version = 2
[qrate]
name = "first-qubit"
version = "0.1.0"
edition = "2026"
[source]
root = "src"
[tests]
root = "tests"
[docs]
root = "docs"
"""

SOURCE = """use std::gate::x;
use std::state::init0;

observe fn main() -> Bit {
    measure_z(x(init0()))
}
"""

EXECUTION = {"coefficient_paradigm": "R_infty", "distribution": [{"bits": [True], "probability": 1}]}


def reject_without_checker(command, tool, schema, code_key, diagnostic, cwd, env):
    process = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=90)
    report = json_object(process.stdout, f"{tool} missing checker")
    require(process.returncode == 1 and report.get("outcome") == "error"
            and report.get("format") == f"{tool}.result" and type(report.get("version")) is int
            and report["version"] == schema and report.get("command") == "check"
            and any(row.get(code_key) == "project" and diagnostic in row.get("message", "")
                    for row in report.get("diagnostics", [])),
            f"{tool} did not report the missing native checker")


def check_first_use(cli, companion, checker, stdlib):
    """Run the installed files and bind observations to the supplied bytes."""
    inputs = {"qleisli": cli, "qlirgo": companion, "qleisli-kernel": checker}
    executable_hashes = {name: file_digest(path) for name, path in inputs.items()}
    std_manifest = file_digest(stdlib / "Qlirgo.toml")
    std_sources = inventory(stdlib / "src")
    with tempfile.TemporaryDirectory(prefix="qleisli-v031-first-use-") as temporary:
        base = Path(temporary).resolve()
        prefix = base / "prefix" / "bin"
        prefix.mkdir(parents=True)
        home, scratch, project = (base / name for name in ("home", "tmp", "project"))
        for directory in (home, scratch, project / "src", project / "tests", project / "docs"):
            directory.mkdir(parents=True)
        manifest = project / "Qlirgo.toml"
        manifest.write_text(PROJECT, encoding="utf-8")
        (project / "src" / "main.qli").write_text(SOURCE, encoding="utf-8")
        before = inventory(project)
        installed = {name: prefix / name for name in inputs}
        for name in ("qleisli", "qlirgo"):
            shutil.copy2(inputs[name], installed[name])
        env = dict(HOME=str(home), XDG_CONFIG_HOME=str(home / ".config"), PATH=str(prefix),
                   TMPDIR=str(scratch), LC_ALL="C")
        source_root = str(project / "src")
        cli_check = [str(installed["qleisli"]), "check", source_root, "--format=json"]
        pair_check = ["check", "--manifest-path", str(manifest)]
        reject_without_checker(cli_check, "qleisli", 1, "code",
                               "select the matching Lean checker", project, env)
        reject_without_checker([str(installed["qlirgo"]), *pair_check, "--format=json"],
                               "qlirgo", 2, "id", "Native checker selection failed", project, env)

        kernel = installed["qleisli-kernel"]
        shutil.copy2(checker, kernel)
        env["QLEISLI_KERNEL"] = str(kernel)
        checked = tool_result(installed["qlirgo"], pair_check, "qlirgo", 2, "check",
                              executable_hashes["qlirgo"], "0.3.1", "0.3.1", env, cwd=project)
        effective_std = check_bundled_std(checked, "0.3.1", std_sources, std_manifest, kernel)
        native = checked["native_decisions"]
        require(checked.get("source_count") == 1 and native["concrete_ir_roots"].get("local") == 1
                and type(native.get("requests_checked")) is int and native["requests_checked"] > 0,
                "first use must check a nonempty project with a native request")

        process = subprocess.run([str(installed["qleisli"]), "run", source_root, "--format=json"],
                                 cwd=project, env=env, capture_output=True, timeout=90)
        report = json_object(process.stdout, "Qleisli first-qubit run")
        require(process.returncode == 0 and report.get("outcome") == "ok"
                and report.get("format") == "qleisli.result" and type(report.get("version")) is int
                and report["version"] == 1 and report.get("command") == "run"
                and report.get("result") == EXECUTION,
                "first qubit did not produce bit 1 with the default coefficients")
        require(inventory(project) == before, "tools changed the first-use project")
        require({name: file_digest(path) for name, path in installed.items()} == executable_hashes
                and {name: file_digest(path) for name, path in inputs.items()} == executable_hashes,
                "first-use executable bytes changed")
        return dict(executables_sha256=executable_hashes, effective_std=effective_std,
                    sources=before, native_requests=native["requests_checked"],
                    missing_checker=["qleisli", "qlirgo"], execution=report["result"])
