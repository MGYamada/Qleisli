#!/usr/bin/env python3
"""Authenticate a hosted unsigned macOS rehearsal before opening its component.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
from xml.etree import ElementTree
import zipfile

from audit_macos_native import version_number
from build_pinned_gmp import BuildError, load_baselines, verify_receipt
from check_ratification_packet import PacketError, ROOT, json_object
from check_release_ready import COMMIT, SHA, git, require
from check_v032_wide_package import WIDE_VERSIONS
from legacy_kernel import LegacyError, load_pins
from rehearse_macos_pkg import CHECKER, CLI, GMP, TARGETS, readback, rehearsal_component, run
from sign_macos_package import DISTRIBUTION_VERSIONS, SIGNING_VERSIONS, identity_of
from stable_readiness import github, positive_id

REPOSITORY = "MGYamada/Qleisli"
API = f"repos/{REPOSITORY}/actions"
VERSION = "0.3.2"
# Keep authenticating artifacts from the original manual dispatch before the workflow move.
REHEARSAL_WORKFLOW = {
    "aarch64-apple-darwin": ".github/workflows/unsigned-package-macos-arm64.yml",
    "x86_64-apple-darwin": ".github/workflows/unsigned-package-macos-intel.yml",
}
PREVIOUS_REHEARSAL_WORKFLOW = ".github/workflows/ci.yml"
MAX_COMPONENT = 256 * 1024 * 1024
MAX_RECEIPT = 1024 * 1024
# The unsigned run's GMP prefix; the signing job relinks the CLI against these bytes.
GMP_PREFIX = {"gmp-install/include/gmp.h": 1024 * 1024, "gmp-install/lib/libgmp.a": 64 * 1024 * 1024}


def select_artifact(source, run_id, attempt, target, expected_sha256, *, api=github):
    require(COMMIT.fullmatch(source) and SHA.fullmatch(expected_sha256)
            and positive_id(run_id) and positive_id(attempt) and target in TARGETS,
            "supply an exact commit, run, attempt, macOS target and artifact SHA-256")
    run_path = f"{API}/runs/{run_id}"
    attempt_path = f"{run_path}/attempts/{attempt}"
    meta = json_object(api(attempt_path), "unsigned rehearsal attempt")
    require(meta["id"] == int(run_id) and meta["run_attempt"] == int(attempt)
            and meta["head_sha"] == source and meta["head_branch"] == "main"
            and meta["head_repository"]["full_name"] == REPOSITORY
            and meta["path"] in (REHEARSAL_WORKFLOW[target], PREVIOUS_REHEARSAL_WORKFLOW)
            and meta["event"] == "workflow_dispatch"
            and meta["status"] == "completed" and meta["conclusion"] == "success",
            "expected a successful unsigned rehearsal on the selected main commit")
    jobs = json_object(api(f"{attempt_path}/jobs?per_page=100"), "unsigned rehearsal jobs")
    matches = [job for job in jobs["jobs"] if job["name"] == f"Rehearse unsigned package ({target})"]
    require(len(matches) == 1 and matches[0]["status"] == "completed"
            and matches[0]["conclusion"] == "success", "the requested native rehearsal job did not pass")
    name = f"development-macos-pair-{target}-{source}-{attempt}"
    artifacts = json_object(api(f"{run_path}/artifacts?name={name}&per_page=100"), "unsigned rehearsal artifacts")
    matching = [item for item in artifacts["artifacts"] if item["name"] == name]
    require(len(matching) == 1, "expected one exact named unsigned rehearsal artifact")
    item = matching[0]
    require(item["workflow_run"]["id"] == int(run_id) and item["workflow_run"]["head_sha"] == source
            and item["expired"] is False and type(item["id"]) is int and item["id"] > 0
            and type(item["size_in_bytes"]) is int and 0 < item["size_in_bytes"] <= MAX_COMPONENT
            and item["digest"] == f"sha256:{expected_sha256}",
            "artifact metadata differs from the reviewed run and digest")
    return dict(source_commit=source, run_id=run_id, attempt=attempt, target=target,
                artifact_id=item["id"], artifact=dict(size=item["size_in_bytes"], sha256=expected_sha256))


def member(bundle, name, limit):
    matches = [entry for entry in bundle.infolist() if entry.filename == name]
    require(len(matches) == 1 and not matches[0].is_dir() and 0 < matches[0].file_size <= limit,
            f"missing, duplicate or oversized artifact member: {name}")
    return matches[0]


def read_gmp(bundle, report, source, target, directory):
    """Stage the unsigned run's GMP prefix after binding it to both build receipts."""
    gmp_bytes = bundle.read(member(bundle, "evidence/gmp-build.json", MAX_RECEIPT))
    paired = json_object(bundle.read(member(bundle, "evidence/paired-native-build.json", MAX_RECEIPT)),
                         "paired native build receipt")
    for name, limit in GMP_PREFIX.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with bundle.open(member(bundle, name, limit)) as data, path.open("xb") as output:
            shutil.copyfileobj(data, output)
    (directory / "gmp-build.json").write_bytes(gmp_bytes)
    gmp = json_object(gmp_bytes, "GMP build receipt")
    try:
        floor = verify_receipt(gmp, directory / "gmp-install", target, load_baselines())["minimum_macos"]
    except BuildError as error:
        raise PacketError(str(error)) from error
    library = gmp["library"]["sha256"]
    binding = dict(receipt_sha256=hashlib.sha256(gmp_bytes).hexdigest(), library_sha256=library,
                   header_sha256=gmp["header"]["sha256"])
    require(paired["format"] == "qleisli.paired-native-build" and paired["version"] == 1
            and paired["target"] == target and paired["source_commit"] == source and paired["gmp"] == binding
            and paired["checker"]["sha256"] == report["payload"][CHECKER]["sha256"]
            and paired["cli"]["sha256"] == report["payload"][CLI]["sha256"]
            and paired["cli"]["link_map"]["gmp_archive_sha256"] == library,
            "the paired build receipt does not bind this package to its GMP prefix")
    deployment = report["deployment"]
    require(deployment.get("minimum_macos") == floor
            and all(version_number(value) == version_number(floor)
                    for value in deployment["image_minimum_macos"].values()),
            f"the unsigned package does not declare the reviewed macOS floor {floor}")
    return floor, binding


def stage_legacy_control(bundle, target, directory, *, version=None):
    name = "evidence/v0.3.1-compatibility-checker"
    markers = {name, "evidence/legacy-r3-compatibility.json", "evidence/legacy-compatibility.json"}
    if version in (None, "0.3.2") and markers.isdisjoint(bundle.namelist()):
        return  # Earlier runs predate the separate wrong-release control.
    control = directory / "legacy-checker"
    with bundle.open(member(bundle, name, MAX_COMPONENT)) as source, control.open("xb") as output:
        shutil.copyfileobj(source, output)
    require(identity_of(control)["sha256"] == load_pins()["targets"][target]["checker_sha256"],
            "wrong-release control differs from the pinned v0.3.1 checker")


def source_product(source, *, unsigned_version=None, distribution=False):
    require(type(source) is str and COMMIT.fullmatch(source), "expected an exact unsigned source commit")
    raw = git(ROOT, "--no-replace-objects", "show", f"{source}:Cargo.toml")
    package = tomllib.loads(raw.decode())["package"]
    require(not distribution or unsigned_version is None, "unsigned and distribution selections are exclusive")
    allowed = DISTRIBUTION_VERSIONS if distribution else SIGNING_VERSIONS
    if unsigned_version is not None:
        allowed = (unsigned_version,)
    require(package["name"] == "qleisli" and package["version"] in WIDE_VERSIONS and package["version"] in allowed,
            "unsupported unsigned source package")
    tree = git(ROOT, "--no-replace-objects", "rev-parse", f"{source}^{{tree}}").decode().strip()
    require(COMMIT.fullmatch(tree), "expected an exact unsigned source tree")
    return package["version"], tree


def verify_wide_observation(report, version):
    wide = report["wide_phase"]
    require(isinstance(wide, dict) and wide.get("format") == "qleisli.packaged-wide-phase-preflight"
            and type(wide.get("version")) is int and wide["version"] == 1
            and wide.get("product_version") == version
            and wide.get("executables") == {Path(path).name: report["payload"][path]["sha256"]
                                           for path in (CLI, CHECKER)},
            "wide-phase observation differs from the selected product or payload")


def read_component(archive, selection, component, gmp_directory, *, unsigned_version=None, distribution=False):
    require(identity_of(archive) == selection["artifact"], "downloaded archive differs from the selected artifact")
    source, target = selection["source_commit"], selection["target"]
    version, tree = source_product(source, unsigned_version=unsigned_version, distribution=distribution)
    filename = f"qleisli-{version}-{target}-rehearsal.pkg"
    expected_context = (
        f"source_commit={source}\nworkflow_commit={source}\n"
        f"run_id={selection['run_id']}\nrun_attempt={selection['attempt']}\n"
    ).encode()
    with zipfile.ZipFile(archive) as bundle:
        context = bundle.read(member(bundle, "evidence/run-context.txt", 4096))
        require(context == expected_context, "archive run context differs from the authenticated attempt")
        source_report = json_object(bundle.read(member(bundle, "evidence/compiler-source.json", 16384)),
                                    "compiler source receipt")
        require(source_report["format"] == "qleisli.cli-source" and source_report["version"] == 1
                and source_report["source_commit"] == source and source_report["product_version"] == version
                and source_report["source_tree"] == tree, "compiler source receipt differs")
        report = json_object(bundle.read(member(bundle, "evidence/rehearsal.json", MAX_RECEIPT)),
                             "unsigned macOS rehearsal receipt")
        identifier, install_location = rehearsal_component(target, version)
        require(report["format"] == "qleisli.macos-pkg-rehearsal" and report["version"] == 1
                and report["target"] == target and report["checkout_version"] == version
                and report["identifier"] == identifier and report["install_location"] == install_location
                and report["archive"]["filename"] == filename and CLI in report["payload"]
                and CHECKER in report["payload"] and GMP not in report["payload"],
                "unexpected unsigned package route or contents")
        verify_wide_observation(report, version)
        version_number(report["deployment"]["host_macos"])
        floor, gmp = read_gmp(bundle, report, source, target, gmp_directory)
        stage_legacy_control(bundle, target, gmp_directory, version=version)
        with bundle.open(member(bundle, f"output/{filename}", MAX_COMPONENT)) as data, component.open("xb") as output:
            shutil.copyfileobj(data, output)
    require(identity_of(component) == {name: report["archive"][name] for name in ("size", "sha256")},
            "component bytes differ from the rehearsal receipt")
    return report, source_report["source_tree"], floor, gmp


def stage_input(archive, selection, destination, *, unsigned_version=None, distribution=False):
    require(not os.path.lexists(destination), "choose a new signing input directory")
    with tempfile.TemporaryDirectory(prefix=".qleisli-gh-signing-", dir=destination.parent) as directory:
        root = Path(directory)
        component = root / "component.pkg"
        stage = root / "input"
        stage.mkdir()
        report, tree, floor, gmp = read_component(archive, selection, component, stage,
                                                  unsigned_version=unsigned_version, distribution=distribution)
        expanded = root / "expanded"
        run("/usr/sbin/pkgutil", "--expand-full", component, expanded)
        version = report["checkout_version"]
        payload = readback(expanded, report["payload"], report["identifier"], version, report["install_location"])
        payload.rename(stage / "payload")
        verified = selection | dict(source_tree=tree, identifier=report["identifier"], product_version=version,
                                    install_location=report["install_location"], checker=report["payload"][CHECKER],
                                    minimum_macos=floor, gmp=gmp)
        (stage / "selection.json").write_text(json.dumps(verified, indent=2, sort_keys=True) + "\n")
        stage.rename(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    select = commands.add_parser("select")
    select.add_argument("--source-commit", required=True)
    select.add_argument("--run", required=True)
    select.add_argument("--attempt", required=True)
    select.add_argument("--target", required=True, choices=TARGETS)
    select.add_argument("--sha256", required=True)
    stage = commands.add_parser("stage")
    stage.add_argument("--archive", required=True, type=Path)
    stage.add_argument("--selection", required=True, type=Path)
    stage.add_argument("--output", required=True, type=Path)
    for command in (select, stage):
        mode = command.add_mutually_exclusive_group()
        mode.add_argument("--unsigned-version", choices=WIDE_VERSIONS,
                          help="require this version for a read-only rehearsal without signing")
        mode.add_argument("--distribution-candidate", action="store_true",
                          help="select a distribution input for a separate approval check")
    args = parser.parse_args()
    try:
        if args.command == "select":
            source_product(args.source_commit, unsigned_version=args.unsigned_version,
                           distribution=args.distribution_candidate)
            selection = select_artifact(args.source_commit, args.run, args.attempt, args.target, args.sha256)
            print(json.dumps(selection, sort_keys=True))
        else:
            stage_input(args.archive, json_object(args.selection.read_bytes(), "authenticated selection"), args.output,
                        unsigned_version=args.unsigned_version, distribution=args.distribution_candidate)
    except (PacketError, LegacyError, OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile,
            ElementTree.ParseError, subprocess.SubprocessError) as error:
        parser.exit(1, f"GitHub macOS signing input failed: {error}\n")


if __name__ == "__main__":
    main()
