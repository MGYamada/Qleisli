"""Exercise first use and checker selection for the paired Qleisli CLI build.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_release_ready import require
from check_v031_first_use import EXECUTION, PROJECT, SOURCE


def smoke(cli, checker):
    with tempfile.TemporaryDirectory(prefix="qleisli-paired-checker-") as temporary:
        root = Path(temporary).resolve()
        prefix = root / "prefix"
        source = root / "project" / "src"
        for directory in (prefix, source, root / "home", root / "tmp"):
            directory.mkdir(parents=True)
        (source.parent / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
        (source / "main.qli").write_text(SOURCE, encoding="utf-8")
        installed_cli = prefix / "qleisli"
        installed_checker = prefix / "qleisli-kernel"
        shutil.copy2(cli, installed_cli)
        env = dict(HOME=str(root / "home"), PATH=str(prefix),
                   TMPDIR=str(root / "tmp"), LC_ALL="C")

        def invoke(operation, *flags, overrides=None):
            process = subprocess.run(
                [str(installed_cli), operation, str(source), "--format=json", *flags],
                cwd=root, env=env | (overrides or {}), capture_output=True, timeout=90,
            )
            report = json.loads(process.stdout)
            require(report.get("format") == "qleisli.result" and report.get("version") == 1
                    and report.get("command") == operation,
                    f"unexpected paired CLI response: {report}")
            return process.returncode, report

        def refusal(message, *flags, overrides=None):
            code, report = invoke("check", *flags, overrides=overrides)
            require(code == 1 and report.get("outcome") == "error"
                    and any(message in row.get("message", "") for row in report["diagnostics"]),
                    f"expected checker refusal {message!r}: {report}")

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
        code, checked = invoke("check", overrides={"QLEISLI_KERNEL": str(root / "absent")})
        require(code == 0 and checked.get("outcome") == "ok",
                f"ambient checker selection changed the paired CLI: {checked}")
        refusal("omit --lean-kernel and --kernel", f"--lean-kernel={checker}")
        installed_checker.unlink()

        developer_selection = {"QLEISLI_KERNEL": str(checker), "PATH": str(checker.parent)}
        refusal("reinstall the matching package", overrides=developer_selection)
        installed_checker.symlink_to(checker)
        refusal("expected a regular executable file", overrides=developer_selection)
        installed_checker.unlink()
        with installed_checker.open("wb") as output:
            output.truncate(checker.stat().st_size)
        installed_checker.chmod(0o755)
        refusal("SHA-256 differs from the packaged checker", overrides=developer_selection)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    args = parser.parse_args()
    smoke(args.cli.resolve(strict=True), args.checker.resolve(strict=True))
    print("Paired CLI first use and checker refusals passed.")
