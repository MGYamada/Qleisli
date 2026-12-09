#!/usr/bin/env python3
"""Authenticate a hosted unsigned macOS rehearsal before opening its component.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from xml.etree import ElementTree
import zipfile

from audit_macos_native import version_number
from check_ratification_packet import PacketError, json_object
from check_release_ready import COMMIT, SHA, require
from rehearse_macos_pkg import CHECKER, CLI, GMP, TARGETS, readback, run
from sign_macos_package import identity_of
from stable_readiness import WORKFLOW_PATH, github, positive_id

REPOSITORY = "MGYamada/Qleisli"
API = f"repos/{REPOSITORY}/actions"
VERSION = "0.3.2"
MAX_COMPONENT = 256 * 1024 * 1024
MAX_RECEIPT = 1024 * 1024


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
            and meta["path"] == WORKFLOW_PATH and meta["event"] == "workflow_dispatch"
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


def read_component(archive, selection, component):
    require(identity_of(archive) == selection["artifact"], "downloaded archive differs from the selected artifact")
    source, target = selection["source_commit"], selection["target"]
    filename = f"qleisli-{VERSION}-{target}-rehearsal.pkg"
    expected_context = (
        f"source_commit={source}\nworkflow_commit={source}\n"
        f"run_id={selection['run_id']}\nrun_attempt={selection['attempt']}\n"
    ).encode()
    with zipfile.ZipFile(archive) as bundle:
        context = bundle.read(member(bundle, "evidence/run-context.txt", 4096))
        require(context == expected_context, "archive run context differs from the authenticated attempt")
        source_report = json_object(bundle.read(member(bundle, "evidence/compiler-source.json", 16384)),
                                    "compiler source receipt")
        require(source_report["format"] == "qleisli.wide-cli-source" and source_report["version"] == 1
                and source_report["source_commit"] == source and source_report["product_version"] == VERSION
                and COMMIT.fullmatch(source_report["source_tree"]), "compiler source receipt differs")
        report = json_object(bundle.read(member(bundle, "evidence/rehearsal.json", MAX_RECEIPT)),
                             "unsigned macOS rehearsal receipt")
        identifier = f"io.github.mgyamada.qleisli.rehearsal.{TARGETS[target].replace('_', '-')}"
        require(report["format"] == "qleisli.macos-pkg-rehearsal" and report["version"] == 1
                and report["target"] == target and report["checkout_version"] == VERSION
                and report["identifier"] == identifier and report["install_location"] == f"/Library/Qleisli-Rehearsal/{VERSION}"
                and report["archive"]["filename"] == filename and CLI in report["payload"]
                and CHECKER in report["payload"] and GMP not in report["payload"]
                and bool(report["wide_phase"]), "unexpected unsigned package route, contents or first use")
        minimum = report["deployment"]["host_macos"]
        version_number(minimum)
        with bundle.open(member(bundle, f"output/{filename}", MAX_COMPONENT)) as data, component.open("xb") as output:
            shutil.copyfileobj(data, output)
    require(identity_of(component) == {name: report["archive"][name] for name in ("size", "sha256")},
            "component bytes differ from the rehearsal receipt")
    return report, source_report["source_tree"]


def stage_input(archive, selection, destination):
    require(not os.path.lexists(destination), "choose a new signing input directory")
    with tempfile.TemporaryDirectory(prefix=".qleisli-gh-signing-", dir=destination.parent) as directory:
        root = Path(directory)
        component = root / "component.pkg"
        report, tree = read_component(archive, selection, component)
        expanded = root / "expanded"
        run("/usr/sbin/pkgutil", "--expand-full", component, expanded)
        payload = readback(expanded, report["payload"], report["identifier"], VERSION, report["install_location"])
        stage = root / "input"
        stage.mkdir()
        payload.rename(stage / "payload")
        verified = selection | dict(source_tree=tree, identifier=report["identifier"], product_version=VERSION,
                                    install_location=report["install_location"], checker=report["payload"][CHECKER],
                                    minimum_macos=report["deployment"]["host_macos"])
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
    args = parser.parse_args()
    try:
        if args.command == "select":
            selection = select_artifact(args.source_commit, args.run, args.attempt, args.target, args.sha256)
            print(json.dumps(selection, sort_keys=True))
        else:
            stage_input(args.archive, json_object(args.selection.read_bytes(), "authenticated selection"), args.output)
    except (PacketError, OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile,
            ElementTree.ParseError, subprocess.SubprocessError) as error:
        parser.exit(1, f"GitHub macOS signing input failed: {error}\n")


if __name__ == "__main__":
    main()
