#!/usr/bin/env python3
"""Audit maintained Qleisli source with the same-run support library and checker.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tomllib

from check_distribution import (
    DistributionError, clean_candidate, digest, extract_checked, git, preview_log, require,
    verify_extracted_source,
)
from check_qleisli_sources import PIN, audit_maintained, file_digest
from check_qlirgo_support import TOOLS, WORKSPACES, capture_companion, verify_resolution
from check_ratification_packet import json_object
from check_release_ready import COMMIT, SHA, capture_context
from ci_source_checks import describe, snapshot
from stage_qlirgo_support import NAME, ROOT, support_files, verify_package
from stage_stdlib_api import generate as generate_stdlib, source_id

COMPANION = "https://github.com/MGYamada/qlirgo.git"
RUST = "1.99.1"


def selected_pin(root, version):
    return support_pin((root / PIN).read_bytes(), version)


def support_pin(raw, version):
    config = tomllib.loads(raw.decode("utf-8"))
    pin = config.get("support-pair", {}).get(version)
    require(type(config.get("format")) is int and config["format"] == 1 and isinstance(pin, dict)
            and set(pin) == {"version", "commit", "linter", "locks"}
            and pin["version"] == version and pin["linter"] == "qlilint"
            and type(pin["commit"]) is str and COMMIT.fullmatch(pin["commit"]),
            "no exact support-linked companion pin")
    locks = pin["locks"]
    require(type(locks) is dict and set(locks) == set(WORKSPACES)
            and all(type(value) is str and SHA.fullmatch(value) for value in locks.values()),
            "the support pairing must pin all four original companion locks")
    return pin


def verify_locks(workspaces, expected):
    actual = {workspace: info["original_lock_sha256"] for workspace, info in workspaces.items()}
    require(actual == expected, "original companion workspace locks differ from the pairing pin")


def fetch_companion(work, commit):
    root = work / "companion-git"
    root.mkdir()
    git(root, "init", "--quiet")
    git(root, "fetch", "--quiet", "--depth=1", "--no-tags", COMPANION, commit)
    require(git(root, "rev-parse", "--verify", "FETCH_HEAD").decode().strip() == commit,
            "companion fetch did not return the pinned commit")
    return root


def verify_native_runtime(root, kernel, kernel_sha, report_path):
    raw = report_path.read_bytes()
    record = json_object(raw, "native runtime build report")
    require(type(record.get("format")) is int and record["format"] == 1
            and record.get("group") == "native-runtime" and record.get("status") == "passed"
            and record.get("binding") == snapshot(root)
            and record.get("manifest_sha256") == file_digest(root / ".github/ci/source-checks.json"),
            "native runtime build report does not bind the candidate inputs")
    expected = describe("native-runtime", root=root)["commands"]
    commands = record.get("commands")
    require(type(commands) is list and len(commands) == len(expected)
            and all(type(row) is dict and row.get("argv") == command and row.get("status") == "passed"
                    for row, command in zip(commands, expected, strict=True)),
            "native runtime build and audit did not complete the reviewed command set")
    recorded_kernel = record.get("kernel")
    require(type(recorded_kernel) is dict and type(recorded_kernel.get("path")) is str
            and Path(recorded_kernel["path"]).resolve() == kernel
            and recorded_kernel.get("sha256") == kernel_sha,
            "selected checker differs from the audited native build")
    return digest(raw)


def run_logged(args, cwd, env, log):
    with log.open("xb") as out:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        preview_log(log, "support-linked build log")
    require(result.returncode == 0, f"{log.stem} failed")


def toolchains(root, env):
    info = {}
    for name in ("rustc", "cargo"):
        text = subprocess.check_output([name, "-vV"], cwd=root, env=env, text=True).strip()
        require(f"release: {RUST}" in text.splitlines(), f"expected {name} {RUST}")
        info[name] = text
    lean = subprocess.check_output(["lean", "--version"], cwd=root / "lean-kernel",
                                   env=env, text=True).strip()
    pinned_lean = (root / "lean-kernel" / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    require(lean.startswith(f"Lean (version {pinned_lean},"), "Lean differs from the candidate toolchain")
    host, = [line.removeprefix("host: ") for line in info["rustc"].splitlines() if line.startswith("host: ")]
    return info | dict(lean=lean), host


def build_workspace(cwd, label, package, version, host, work, env, *, offline):
    if not offline:
        run_logged(["cargo", "fetch", "--locked", "--target", host], cwd, env, work / f"{label}-fetch.log")
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--frozen", "--format-version=1", "--filter-platform", host], cwd=cwd, env=env)
    manifest = work / f"{label}.metadata.json"
    manifest.write_bytes(metadata)
    verify_resolution(json.loads(metadata), package, version)
    log = work / f"{label}-build.log"
    run_logged(["cargo", "build", "--frozen", "--release", "--bins"], cwd, env, log)
    return dict(metadata_sha256=file_digest(manifest), build_log_sha256=file_digest(log))


def check(root, commit, kernel, kernel_report, work, *, companion_root=None, offline=False, stage_stdlib=False):
    return _audit(root, commit, kernel, kernel_report, work, companion_root=companion_root, offline=offline,
                  stage_stdlib=stage_stdlib)


def _audit(root, commit, kernel, kernel_report, work, *, companion_root, offline, stage_stdlib, pages_commit=None):
    candidate = clean_candidate(root)
    require(commit == candidate["commit"], "maintained source audit must use the exact checkout commit")
    require(kernel.is_file(), "same-source native checker is missing")
    kernel_sha = file_digest(kernel)
    native_report_sha = verify_native_runtime(root, kernel, kernel_sha, kernel_report)
    archive_files, source = support_files(root, commit)
    require(source["source_tree"] == candidate["tree"], "support archive is for a different tree")
    version = source["product_version"]
    pin = selected_pin(root, version)
    if pages_commit is not None:
        require(stage_stdlib and offline and version == "0.3.2", "unexpected Pages-only build")
        pin = pin | {"commit": pages_commit}
    require(not (offline and companion_root is None), "offline audit requires a local companion Git repository")
    work.mkdir()
    if companion_root is None:
        print(f"Fetching pinned companion {pin['commit']}", flush=True)
        companion_root = fetch_companion(work, pin["commit"])

    env = dict(os.environ, QLEISLI_KERNEL=str(kernel))
    versions, host = toolchains(root, env)
    staged = work / "support-source"
    extract_checked(archive_files, staged)
    package_dir = work / "package-target"
    # The frozen workspace builds below compile the extracted, verified archive.
    # Archive staging itself does not need a duplicate verification build.
    flag = ["--offline"] if offline else []
    print(f"Packaging {NAME} {version} from {commit}", flush=True)
    run_logged(["cargo", "package", "--locked", "--no-verify", *flag], staged,
               env | {"CARGO_TARGET_DIR": str(package_dir)}, work / "support-package.log")
    archive = package_dir / "package" / f"{NAME}-{version}.crate"
    archive_bytes = archive.read_bytes()
    archive_sha = digest(archive_bytes)
    packaged = verify_package(archive_bytes, archive_files, version)
    package = work / "support"
    sources, workspaces = capture_companion(companion_root, pin["commit"], package, version,
                                           packaged["Cargo.lock"].data)
    verify_locks(workspaces, pin["locks"])
    companion = work / "companion"
    extract_checked(packaged, package)
    extract_checked(sources, companion)

    target = work / "target"
    binaries = target / "release"
    for workspace in WORKSPACES:
        label = Path(workspace).name or "qlirgo"
        print(f"Checking {workspace} against verified {NAME} {version}", flush=True)
        info = workspaces[workspace]
        info.update(build_workspace(companion / workspace, label, package, version, host,
                                    work, env | {"CARGO_TARGET_DIR": str(target)}, offline=offline))
        names = TOOLS if workspace == "." else (label,)
        info["tools"] = {name: file_digest(binaries / name) for name in names}

    print("Checking maintained source inventory and paired compiler controls", flush=True)
    audit = audit_maintained(root, binaries, kernel, pin["version"], pin["linter"])
    tools = workspaces["."]["tools"]
    require(audit["kernel_sha256"] == kernel_sha
            and audit["tools"] == {name: tools[name] for name in audit["tools"]},
            "audit used a different kernel or companion build")
    reference = None
    context = None
    if stage_stdlib and audit["status"] == "passed":
        if os.environ.get("GITHUB_ACTIONS") == "true":
            context = capture_context(root, os.environ)
        identity = dict(candidate=candidate, tools=tools, companion_commit=pin["commit"],
                        companion_workspaces=workspaces, support_package_sha256=archive_sha,
                        kernel_sha256=kernel_sha, native_runtime_report_sha256=native_report_sha)
        reference = generate_stdlib(root, binaries, kernel, pin["version"], version, identity, work / "stdlib")
        require(reference["effective_std"] == audit["effective_std"], "reference used a different checked stdlib")
    require(file_digest(kernel) == kernel_sha
            and all(file_digest(binaries / name) == sha for name, sha in tools.items()),
            "companion tools or checker changed during the audit")
    verify_extracted_source(packaged, package)
    verify_extracted_source(sources, companion)
    require(file_digest(archive) == archive_sha, "support archive changed during the audit")
    require(file_digest(kernel_report) == native_report_sha, "native build report changed during the audit")
    require(clean_candidate(root) == candidate, "candidate changed during the audit")
    report = dict(format="qleisli.maintained-support-source-check", version=1,
                  candidate=candidate, product_version=version, companion_commit=pin["commit"],
                  support_package_sha256=archive_sha, kernel_sha256=kernel_sha,
                  native_runtime_report_sha256=native_report_sha,
                  toolchains=versions, workspaces=workspaces, audit=audit)
    if reference is not None:
        report["context"] = context
    (work / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    require(audit["status"] == "passed", "maintained Qleisli source did not pass both checks")
    if reference is not None:
        reference.update(context=context, support_audit_sha256=file_digest(work / "report.json"))
        (work / "stdlib" / "reference.json").write_text(
            json.dumps(reference, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return work / "report.json"


def verify_stdlib_support(root, reference, identity, context, audit_path, package_path):
    pin = selected_pin(root, identity["product_version"])
    return _verify_support(root, reference, identity, context, audit_path, package_path, pin)


def _verify_support(root, reference, identity, context, audit_path, package_path, pin):
    audit_bytes = audit_path.read_bytes()
    require(digest(audit_bytes) == reference.get("support_audit_sha256"),
            "stdlib API used a different maintained support audit")
    report = json_object(audit_bytes, "maintained support audit")
    audit = report["audit"]
    version = identity["product_version"]
    candidate = dict(commit=identity["commit"], tree=identity["tree"], clean=True)
    require(report.get("format") == "qleisli.maintained-support-source-check"
            and type(report.get("version")) is int and report["version"] == 1
            and report["candidate"] == reference["candidate"] == candidate
            and report.get("context") == context
            and report["product_version"] == audit["product_version"] == version
            and audit["status"] == "passed",
            "stdlib API requires a passing maintained support audit for the same candidate or run")
    workspaces = report["workspaces"]
    require(set(workspaces) == set(WORKSPACES), "support audit did not verify all companion workspaces")
    verify_locks(workspaces, pin["locks"])
    tools = reference["tools"]
    require(set(tools) == set(TOOLS)
            and all(isinstance(value, str) and SHA.fullmatch(value)
                    for value in (*tools.values(), report["kernel_sha256"], report["native_runtime_report_sha256"])),
            "stdlib API requires the four companion, checker and native audit identities")
    require(report["companion_commit"] == reference["companion_commit"] == pin["commit"]
            and audit["companion_version"] == reference["companion_version"] == pin["version"]
            and workspaces == reference["companion_workspaces"]
            and workspaces["."]["tools"] == tools
            and audit["tools"] == {name: tools[name] for name in TOOLS if name != "qlidoc"}
            and report["kernel_sha256"] == audit["kernel_sha256"] == reference["kernel_sha256"]
            and report["native_runtime_report_sha256"] == reference["native_runtime_report_sha256"]
            and audit["effective_std"] == reference["effective_std"],
            "stdlib API differs from the audited companion, checker or bundled std")

    package = package_path.read_bytes()
    package_sha = digest(package)
    require(package_sha == report["support_package_sha256"] == reference["support_package_sha256"],
            "stdlib API used a different support package")
    expected, source = support_files(root, identity["commit"])
    require(source["source_tree"] == identity["tree"], "support package is for a different candidate tree")
    packaged = verify_package(package, expected, version)
    std = reference["effective_std"]
    manifest_digest = digest(packaged["stdlib/Qlirgo.toml"].data)
    sources = {path.removeprefix("stdlib/src/"): entry.data for path, entry in packaged.items()
               if path.startswith("stdlib/src/") and path.endswith(".qli")}
    qlidoc_sources = {"std/" + path: data for path, data in sources.items()}
    modules = sorted(
        (dict(name="std::" + path.removesuffix(".qli").replace("/", "::"),
              sha256=f"sha256:{digest(data)}") for path, data in sources.items()),
        key=lambda item: item["name"],
    )
    require(sources and std["manifest_sha256"] == f"sha256:{manifest_digest}"
            and audit["std_manifest_sha256"] == manifest_digest
            and std["modules"] == modules and reference["source_id"] == source_id(qlidoc_sources)
            and reference["source_count"] == len(sources),
            "stdlib API sources differ from the checked support package")
    return digest(audit_bytes), package_sha


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--kernel", type=Path, required=True)
    parser.add_argument("--kernel-report", type=Path, required=True, help="same-run native-runtime results.json")
    parser.add_argument("--work", type=Path, required=True, help="new directory for logs and report")
    parser.add_argument("--companion-root", type=Path, help="local exact companion Git repository")
    parser.add_argument("--offline", action="store_true", help="use only cached dependencies and local Git")
    parser.add_argument("--stage-stdlib", action="store_true", help="stage checked stdlib API for a local Pages rehearsal")
    args = parser.parse_args()
    try:
        report = check(args.root.resolve(), args.commit, args.kernel.resolve(), args.kernel_report.resolve(),
                       args.work.resolve(), companion_root=args.companion_root, offline=args.offline,
                       stage_stdlib=args.stage_stdlib)
    except (DistributionError, OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"maintained support-linked source check failed: {error}\n")
    print(report)


if __name__ == "__main__":
    main()
