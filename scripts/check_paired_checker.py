"""Exercise first use and checker selection for the paired Qleisli CLI build.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import EXECUTION, PROJECT, SOURCE

REFUSALS = {
    "explicit": "omit --lean-kernel and --kernel",
    "missing": "os error 2",
    "symlink": "expected a regular executable file",
    "modified": "SHA-256 differs from the packaged checker",
}


def smoke(cli, checker, *, legacy=None, runner=subprocess.run, require_bound_identity=False):
    """Exercise copied executables without changing the registered installation."""
    with tempfile.TemporaryDirectory(prefix="qleisli-paired-checker-") as temporary:
        root = Path(temporary).resolve()
        prefix = root / "prefix"
        source = root / "project" / "src"
        for directory in (prefix, source, root / "home", root / "tmp"):
            directory.mkdir(parents=True)
        (source.parent / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
        (source / "main.qli").write_text(SOURCE, encoding="utf-8")
        marker = root / "home" / "substitute-started"
        ambient = root / "ambient"
        ambient.mkdir()
        for substitute in (root / "qleisli-kernel", ambient / "qleisli-kernel", ambient / "override"):
            substitute.write_text('#!/bin/sh\necho started > "$HOME/substitute-started"\nexit 99\n')
            substitute.chmod(0o755)
        overrides = {"PATH": str(ambient), "QLEISLI_KERNEL": str(ambient / "override")}
        installed_cli = prefix / "qleisli"
        installed_checker = prefix / "qleisli-kernel"
        shutil.copy2(cli, installed_cli)
        env = dict(HOME=str(root / "home"), PATH=str(prefix),
                   TMPDIR=str(root / "tmp"), LC_ALL="C")

        def invoke(operation, *flags, overrides=None):
            process = runner(
                [str(installed_cli), operation, str(source), "--format=json", *flags],
                cwd=root, env=env | (overrides or {}), capture_output=True, timeout=90,
            )
            require(not marker.exists(), "paired CLI started an ambient checker")
            report = json_object(process.stdout, f"paired CLI {operation}")
            require(report.get("format") == "qleisli.result" and type(report.get("version")) is int
                    and report["version"] == 1
                    and report.get("command") == operation,
                    f"unexpected paired CLI response: {report}")
            # CI rehearses the current build. Historical packages also use
            # this probe and can predate the paired identity value.
            if require_bound_identity and operation == "check" and process.returncode == 0:
                result = report.get("result")
                require(isinstance(result, dict) and result.get("checker_identity") == "package-bound-sha256-v1",
                        "expected the verified sibling identity in a paired check")
            return process.returncode, report

        def refusal(*messages, flags=(), selection=overrides):
            code, report = invoke("check", *flags, overrides=selection)
            diagnostics = report.get("diagnostics")
            require(code == 1 and report.get("outcome") == "error"
                    and "result" in report and report["result"] is None
                    and isinstance(diagnostics, list) and len(diagnostics) == 1
                    and isinstance(diagnostics[0], dict) and diagnostics[0].get("code") == "project"
                    and any(message in diagnostics[0].get("message", "") for message in messages),
                    f"expected checker refusal {messages!r}: {report}")
            return diagnostics[0]["message"]

        shutil.copy2(checker, installed_checker)
        code, checked = invoke("check")
        require(code == 0 and checked.get("outcome") == "ok", f"first check failed: {checked}")
        report = checked["result"]
        require(report["checker_paths"] == [str(installed_checker)]
                and report["native_decisions"]["requests_checked"] > 0,
                "first use must exercise the installed checker")
        code, run = invoke("run")
        require(code == 0 and run.get("outcome") == "ok" and run.get("result") == EXECUTION,
                f"first qubit did not produce bit 1: {run}")
        code, checked = invoke("check", overrides=overrides)
        require(code == 0 and checked.get("outcome") == "ok"
                and checked["result"]["checker_paths"] == [str(installed_checker)]
                and checked["result"]["native_decisions"]["requests_checked"] > 0,
                f"ambient checker selection changed the paired CLI: {checked}")
        refusals = {"explicit": refusal(REFUSALS["explicit"], flags=(f"--lean-kernel={checker}",))}
        installed_checker.unlink()

        developer_selection = {"QLEISLI_KERNEL": str(checker), "PATH": str(checker.parent)}
        refusals["missing"] = refusal(REFUSALS["missing"])
        refusal("reinstall the matching package", selection=developer_selection)
        installed_checker.symlink_to(checker)
        refusals["symlink"] = refusal(REFUSALS["symlink"], selection=developer_selection)
        installed_checker.unlink()
        shutil.copy2(checker, installed_checker)
        with installed_checker.open("r+b") as output:
            first = output.read(1)
            require(first, "empty packaged checker")
            output.seek(0)
            output.write(bytes([first[0] ^ 1]))
        refusals["modified"] = refusal(REFUSALS["modified"])
        result = dict(ambient_substitution_refused=True, refusals=refusals)
        if legacy is not None:
            path, digest = legacy
            installed_checker.unlink()
            shutil.copyfile(path, installed_checker)
            installed_checker.chmod(0o755)
            require(file_digest(installed_checker) == digest, "wrong-release control differs from its target pin")
            refusals["wrong_release"] = refusal("file length differs from the packaged checker",
                                                "SHA-256 differs from the packaged checker")
            result["legacy_kernel_sha256"] = digest
        return result


def record_smoke(cli, checker, report):
    executables = {path.name: file_digest(path) for path in (cli, checker)}
    result = smoke(cli, checker, require_bound_identity=True)
    require(executables == {path.name: file_digest(path) for path in (cli, checker)}, "changed pair during first use")
    if report is not None:
        with report.open("x") as stream:
            json.dump(dict(format="qleisli.paired-checker-smoke", version=1, executables=executables,
                           **result), stream, sort_keys=True, indent=2)
            stream.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--report", type=Path, help="new file for the executable identities and refusal diagnostics")
    args = parser.parse_args()
    record_smoke(args.cli.resolve(strict=True), args.checker.resolve(strict=True), args.report)
    print("Paired CLI first use and checker refusals passed.")
