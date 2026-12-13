#!/usr/bin/env python3
"""Authenticate the fixed v0.3.2 inputs and select the versioned Mac installer.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import subprocess

from check_ratification_packet import ROOT, json_object
from check_release_ready import git, require
from check_v032_requirements import check
from rehearse_macos_pkg import TARGETS
from stage_github_macos_signing_input import VERSION

SOURCE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
TREE = "0e541ea5c59d1e0e860dfb4170421eeca719354d"
CRITERIA = "6c5a5388e1870e9672469f507647cff80c5afb84"
APPROVAL = "43f61fe6f0647f4902f0a8c33172e2901038b0f3"
CRITERIA_SHA256 = "10914c61e3119e37e297a1c9591f57a168ef7bd7c4a441b954562e9bbd5a3813"
PREFIX = Path("/Library/Qleisli")


def reviewed(target):
    inputs = json_object((ROOT / "release/v0.3.2-unsigned-macos.json").read_bytes(), "unsigned inputs")
    record = inputs[target]
    require(record["target"] == target and record["source_commit"] == SOURCE and record["source_tree"] == TREE
            and record["product_version"] == VERSION == "0.3.2" and record["minimum_macos"] == "15.0",
            "unexpected v0.3.2 source or target")
    return record


def preflight(selection, *, api=None):
    record = reviewed(selection["target"])
    keys = ("source_commit", "target", "run_id", "attempt", "artifact_id", "artifact")
    require(selection == {key: record[key] for key in keys}, "unexpected unsigned artifact selection")
    require(git(ROOT, "--no-replace-objects", "rev-parse", SOURCE + "^{tree}").decode().strip() == TREE,
            "candidate tree mismatch")
    for commit in (SOURCE, CRITERIA, APPROVAL):
        git(ROOT, "--no-replace-objects", "merge-base", "--is-ancestor", commit, "HEAD")
    approval = check(ROOT, CRITERIA, APPROVAL, candidate=SOURCE, api=api)
    require(approval["requirements_sha256"] == CRITERIA_SHA256, "unexpected v0.3.2 requirements")
    return approval


def component(target):
    arch = TARGETS[target].replace("_", "-")
    return f"io.github.mgyamada.qleisli.{arch}", str(PREFIX / VERSION)


def signing_input(selection):
    """Derive new component metadata only after verifying the entire unsigned receipt."""
    target = selection["target"]
    require(selection == reviewed(target), "expanded input differs from the reviewed unsigned build")
    identifier, location = component(target)
    return selection | dict(identifier=identifier, install_location=location)


def check_product(product, target):
    expected, location = component(target)
    require(product["component"]["version"] == VERSION and product["component"]["identifier"] == expected
            and product["install_location"] == location and product["target"] == target
            and product["minimum_macos"] == "15.0", "unexpected distribution component or install location")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(preflight(json_object(args.selection.encode(), "selection")), sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Distribution preflight failed: {error}\n")
