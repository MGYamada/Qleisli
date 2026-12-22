#!/usr/bin/env python3
"""Measure the maintained-source audit with two fresh companion builds.

Both builds use Cargo's release profile. Only the proposed smoke build sets
opt-level=0. Neither output can be used to qualify a release or a package.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

import check_maintained_support as support
import ci_profiles
from check_distribution import clean_candidate, require
from check_qleisli_sources import file_digest, inventory

ROOT = Path(__file__).resolve().parents[1]


def selection(root, head, base, case):
    require(ci_profiles.SHA.fullmatch(head) and ci_profiles.SHA.fullmatch(base) and head != base,
            "supply distinct exact source and comparison commits")
    require(clean_candidate(root)["commit"] == head and os.environ.get("GITHUB_SHA", head) == head,
            "source commit differs from the checked out candidate")
    subprocess.run(["git", "--no-replace-objects", "merge-base", "--is-ancestor", base, head],
                   cwd=root, check=True)
    # Describe the actual diff without changing the hosted smoke selection.
    impact = ci_profiles.plan(root, "push", {"before": base}, head, "refs/heads/shadow")
    require(impact.get("paths"), "expected an observable nonempty diff")
    if case == "descriptive":
        require(impact["profile"] == "docs", "expected only descriptive files or result records")
    elif case == "source-proof":
        require(impact["profile"] == "full"
                and any(p.endswith((".rs", ".lean", ".qli")) for p in impact["paths"]),
                "expected a source or proof change")
    else:
        require(case == "manual-kernel", "unknown measurement case")
    return dict(case=case, base=base, head=head, paths=impact["paths"],
                diff_profile=impact["profile"], diff_proof_lane=impact["proof_lane"])


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def registry(seed, homes, state):
    """Give both arms equal registry inputs and separate initially empty targets."""
    require(state in {"cold", "primed"}, "unknown dependency state")
    observations = []
    for home in homes:
        home.mkdir()
        if state == "primed":
            for kind in ("index", "cache"):
                shutil.copytree(seed / "registry" / kind, home / "registry" / kind)
            require(any((home / "registry/cache").rglob("*.crate")), "no primed dependency archives")
        files = inventory(home)
        observations.append(dict(state=state, files=len(files), sha256=digest(files)))
    require(len(observations) == 2 and observations[0] == observations[1],
            "different Cargo dependency inputs")
    return observations[0]


def checked_observation(work, root, head, kernel, kernel_report):
    """Validate the arm's actual tool digests before comparing visible behavior."""
    report_path = work / "report.json"
    report = json.loads(report_path.read_bytes())
    reference = json.loads((work / "stdlib/reference.json").read_bytes())
    version = tomllib.loads((root / "Cargo.toml").read_text())["package"]["version"]
    identity = dict(commit=head, tree=clean_candidate(root)["tree"], product_version=version)
    context = support.capture_context(root, os.environ) if os.environ.get("GITHUB_ACTIONS") == "true" else None
    archive = work / "package-target/package" / f"{support.NAME}-{version}.crate"
    support.verify_stdlib_support(root, reference, identity, context, report_path, archive)
    require(file_digest(kernel) == report["kernel_sha256"]
            and file_digest(kernel_report) == report["native_runtime_report_sha256"],
            "changed checker or native build report")
    tools = {name: file_digest(work / "target/release" / name) for name in support.TOOLS}
    require(tools == reference["tools"], "observed companion binaries changed")
    for layout in ("markdown", "html"):
        if layout in reference:
            require(inventory(work / "stdlib" / layout) == reference[layout], "changed stdlib output")
    # The original manifests and both lock identities are invariant. The
    # linked manifests point at different absolute scratch paths. Check each
    # actual manifest, then compare with exactly that package path removed.
    for workspace, row in report["workspaces"].items():
        label = Path(workspace).name or "qlirgo"
        manifest = work / "companion" / workspace / "Cargo.toml"
        require(file_digest(manifest) == row.pop("linked_manifest_sha256")
                and file_digest(work / f"{label}.metadata.json") == row.pop("metadata_sha256")
                and file_digest(work / f"{label}-build.log") == row.pop("build_log_sha256"),
                "changed linked manifest, resolution or build log")
        linked = manifest.read_text()
        path = json.dumps(str(work / "support"))
        require(linked.count(path) == 1, "unexpected support package link")
        row["linked_manifest"] = linked.replace(path, '"<verified support>"')
        row.pop("tools")
    # The producer verifies each tool's own identity in every JSON reply.
    # Keep all project and probe diagnostics, requests, stdlib and output hashes.
    report["audit"].pop("tools")
    for key in ("tools", "companion_workspaces", "support_audit_sha256"):
        reference.pop(key)
    return dict(report=report, reference=reference)


def compare(args, report):
    kernel, kernel_report = args.kernel.resolve(), args.kernel_report.resolve()
    support.verify_native_runtime(ROOT, kernel, file_digest(kernel), kernel_report)
    require(not any(k.startswith("CARGO_PROFILE_RELEASE_") for k in os.environ),
            "inherited release profile override")
    require(not any(k in os.environ for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR")),
            "inherited compiler or build target override")
    order = ["standalone", "shared"]
    if args.first == "shared":
        order.reverse()
    observations = {}
    seed = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    with tempfile.TemporaryDirectory(prefix="support-registry-") as temporary:
        homes = [Path(temporary) / arm for arm in order]
        report["registry"] = registry(seed, homes, args.dependencies)
        for mode, home in zip(order, homes, strict=True):
            work = args.output / mode
            env = os.environ | {"CARGO_HOME": str(home)}
            if mode == "shared":
                env["CARGO_PROFILE_RELEASE_OPT_LEVEL"] = "0"
            arm = report["arms"][mode] = dict(status="running", profile="release",
                                               opt_level=env.get("CARGO_PROFILE_RELEASE_OPT_LEVEL", "default"))
            command = [sys.executable, "scripts/check_maintained_support.py", "--commit", args.head,
                       "--kernel", str(kernel), "--kernel-report", str(kernel_report),
                       "--work", str(work), "--stage-stdlib"]
            arm["command"] = command
            started = time.monotonic()
            result = subprocess.run(command, cwd=ROOT, env=env)
            arm.update(seconds=time.monotonic() - started, exit_code=result.returncode)
            result.check_returncode()
            observations[mode] = checked_observation(work, ROOT, args.head, kernel, kernel_report)
            arm.update(status="checked", observation_sha256=digest(observations[mode]))
    require(observations["standalone"] == observations["shared"],
            "unequal support package, audit, diagnostics or stdlib output")
    require(report["selection"] == selection(ROOT, args.head, args.base, args.case),
            "comparison inputs changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--case", required=True, choices=("source-proof", "descriptive", "manual-kernel"))
    parser.add_argument("--first", required=True, choices=("standalone", "shared"))
    parser.add_argument("--dependencies", required=True, choices=("cold", "primed"))
    parser.add_argument("--kernel", type=Path, required=True)
    parser.add_argument("--kernel-report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    args.output = args.output.resolve()
    if args.output.is_relative_to(ROOT) or args.output.exists():
        parser.error("select a new external output directory")
    report = dict(format="qleisli.support-smoke-shadow", version=1, status="failed", arms={},
                  run_id=os.environ.get("GITHUB_RUN_ID"), attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                  first=args.first, dependencies=args.dependencies)
    try:
        report["selection"] = selection(ROOT, args.head, args.base, args.case)
        if args.plan:
            print(json.dumps(report | {"status": "not-run"}, indent=2))
            return 0
        args.output.mkdir(parents=True)
        compare(args, report)
        report["status"] = "matched"
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        print(error, file=sys.stderr)
    if not args.plan and args.output.is_dir():
        with (args.output / "comparison.json").open("x") as stream:
            json.dump(report, stream, indent=2)
            stream.write("\n")
    return int(report["status"] != "matched")


if __name__ == "__main__":
    sys.exit(main())
