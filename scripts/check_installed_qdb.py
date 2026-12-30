#!/usr/bin/env python3
"""Offline QDB checks on a verified package prefix, without installing anything.

Supply the CLI and checker identities independently from the reviewed package.
No activation, installed qualification, provider executable or live credentials.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_installation import quickstart, quickstart_manifest, require

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/first-source"
DEBUG = ("debug", "source", "--entry=main::hh", "--claim=I")
# The five concatenated embedded sources agree in the public 0.3.5 payload
# and the local 0.3.6 rehearsal. Review a new worker before accepting it.
WORKER_SHA256 = "17251bb5ce2e19b2d0ecb46ea62244007e9bad5e9e29c199d8078da21c05539e"
# Reviewed fixture identities. A matching hash of a substituted goal and
# response is insufficient. The specialization and stdlib depend on release.
GOALS = {
    "0.3.5": "0c009bbddd8957a02c6154239c6f187bbce74b1ed4375cbc4152986031a082cc",
    "0.3.6": "832c8f7e62f0d5d5a734711afabdf11d2e54b5f6ba8f63bf16f7e8b95b369fcb",
}


def unique_object(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_pair(prefix, cli, kernel):
    paths = [prefix / "bin" / name for name in ("qleisli", "qleisli-kernel")]
    for path, expected in zip(paths, (cli, kernel), strict=True):
        require(path.is_file() and not path.is_symlink() and path.resolve() == path
                and os.access(path, os.X_OK) and sha(path) == expected,
                f"different or missing package member {path.name}")
    return paths


def validate_goal(row, version):
    require(set(row) == {"status", "obligation", "obligation_sha256"} and
            row["status"] == "inconclusive", "ordinary debug unexpectedly used a worker")
    goal = row["obligation"]
    canonical = json.dumps(goal, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    require(hashlib.sha256(canonical.encode()).hexdigest() == row["obligation_sha256"] == GOALS.get(version),
            "different obligation identity")
    subject = goal["subject"]
    require(subject["entry"] == "main::hh" and subject["compiler_release"] == version
            and subject["edition"] == "2026" and goal["phase"] == "exact" and goal["assumptions"] == []
            and goal["axis_order"] == "low_first" and goal["width"] == 1
            and goal["claim"] == "I" and goal["matrix_product"] == ["H", "H"]
            and goal["binding"] == "qdb.hierarchy.v1", "unexpected bound obligation")


def unavailable(result, original, mode):
    require(set(result) == {"mode", "status", "reason", "stats", "worker_sha256",
                            "obligation", "obligation_sha256"}
            and result["mode"] == mode and result["status"] == "inconclusive"
            and result["reason"] == "environment_unavailable"
            and result["worker_sha256"] == WORKER_SHA256
            and all(type(result["stats"][key]) is int and result["stats"][key] == 0
                    for key in ("candidates", "work", "applications", "lemmas", "reuse"))
            and json.dumps(result["obligation"], sort_keys=True) == json.dumps(original["obligation"], sort_keys=True)
            and result["obligation_sha256"] == original["obligation_sha256"],
            "unavailable proof environment must stop before search")


def check(prefix, version, cli, kernel, *, incompatible_qptl=None):
    binary, native = verify_pair(prefix, cli, kernel)
    with tempfile.TemporaryDirectory(prefix="qdb-payload-") as d:
        work = Path(d).resolve()
        tools = work / "empty"
        tools.mkdir()
        # In particular there is no installed elan, provider, Python or user config.
        env = dict(PATH=str(tools), HOME=str(work), LC_ALL="C", TMPDIR=str(work))

        def invoke(*args, executable=binary, outcome="ok", text=False):
            call = subprocess.run([executable, *args, *([] if text else ["--format=json"])],
                                  cwd=work, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=180)
            require(call.returncode == int(outcome != "ok"), f"unexpected {args[0]} exit status")
            require(not call.stderr, f"unexpected {args[0]} stderr")
            if text:
                return call.stdout.decode().strip()
            result = json.loads(call.stdout, object_pairs_hook=unique_object)
            require(result["outcome"] == outcome, f"wrong {args[0]} outcome")
            if args[0] == "debug":
                require(result["tool"] == "qdb" and result["draft_version"] == 1, "wrong debugger")
            else:
                require(result["format"] == "qleisli.result" and result["command"] == args[0]
                        and result["version"] == 1, "wrong native command")
            return result

        require(invoke("--version", text=True) == f"qleisli {version}"
                and invoke("debug", "--version", text=True) == f"qdb {version}", "different release")
        help_text = invoke("debug", "--help", text=True)
        require("Experimental QDB" in help_text and "--thinking" in help_text, "missing opt-in notice")
        readme, bell = quickstart(ROOT / "README.md")
        (work / "bell").mkdir()
        (work / "bell/main.qli").write_text(bell)
        (work / "bell/Qlirgo.toml").write_text(quickstart_manifest(readme))
        shutil.copytree(SOURCE, work / "source")
        checked = invoke("check", "bell")["result"]
        require(checked["checker_identity"] == "package-bound-sha256-v1"
                and checked["checker_paths"] == [str(native)]
                and checked["native_decisions"]["count"] > 0, "expected the bundled verifier")
        dist = invoke("run", "bell")["result"]["distribution"]
        require(len(dist) == 2 and {tuple(p["bits"]) for p in dist} == {(False, False), (True, True)}
                and all(math.isclose(p["probability"], 0.5, abs_tol=1e-12, rel_tol=0) for p in dist),
                "unexpected Bell observation")
        ordinary = invoke(*DEBUG)["result"]
        validate_goal(ordinary, version)
        stale = invoke(*DEBUG, "--expect-obligation=" + "0" * 64, outcome="error")["result"]
        require(stale["code"] == "stale_subject", "changed obligation accepted")

        # Only change disposable siblings, leaving the original prefix intact.
        isolated = work / "missing/bin"
        isolated.mkdir(parents=True)
        moved = isolated / binary.name
        shutil.copy2(binary, moved)
        for condition in ("missing", "changed"):
            if condition == "changed":
                # A valid executable of the wrong length. No need to modify any binary.
                shutil.copy2(binary, isolated / native.name)
            for command in ("check", "run"):
                record = invoke(command, "bell", executable=moved, outcome="error")
                require(any("bundled Lean checker" in e["message"] for e in record["diagnostics"]),
                        "unrelated refusal for a missing or different verifier")
            rejected = invoke(*DEBUG, executable=moved, outcome="error")
            require(rejected["result"]["code"] == "checker_error", "debug accepted a different verifier")

        # Give only the worker interpreter to the opt-in path. Both QPTL and
        # the requested provider path are absent. Never accept a provider option.
        (tools / "python3").symlink_to(sys.executable)
        unavailable(invoke(*DEBUG, f"--qptl={work/'missing-qptl'}", "--thinking",
                           f"--codex={work/'absent-provider'}", outcome="failed")["result"], ordinary, "live")
        if incompatible_qptl is not None:
            require(incompatible_qptl.is_dir() and (incompatible_qptl / "lake-manifest.json").is_file(),
                    "provide an existing mismatched development tree")
            env["HOME"] = str(Path.home())
            unavailable(invoke(*DEBUG, f"--qptl={incompatible_qptl}", "--method=direct",
                               outcome="failed")["result"], ordinary, "direct")
            unavailable(invoke(*DEBUG, f"--qptl={incompatible_qptl}", "--thinking",
                               f"--codex={work/'absent-provider'}", outcome="failed")["result"], ordinary, "live")
            env["HOME"] = str(work)
        (tools / "python3").unlink()
        require(invoke(*DEBUG)["result"] == ordinary, "ordinary debugging changed after worker refusal")
        require(not (work / ".elan").exists(), "unexpected toolchain installation")
        verify_pair(prefix, cli, kernel)
    return dict(version=version, cli_sha256=cli, kernel_sha256=kernel,
                obligation_sha256=ordinary["obligation_sha256"], ordinary=["check", "run", "debug"],
                rejected_siblings=["missing", "changed"], missing_qptl="environment_unavailable",
                mismatched_qptl="environment_unavailable" if incompatible_qptl else "not_requested",
                installed_qualification=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--version", choices=tuple(GOALS), required=True)
    parser.add_argument("--cli-sha256", required=True)
    parser.add_argument("--kernel-sha256", required=True)
    parser.add_argument("--incompatible-qptl", type=Path)
    args = parser.parse_args()
    directory = args.incompatible_qptl.resolve(strict=True) if args.incompatible_qptl else None
    print(json.dumps(check(args.prefix.resolve(strict=True), args.version, args.cli_sha256,
                           args.kernel_sha256, incompatible_qptl=directory), sort_keys=True))


if __name__ == "__main__":
    main()
