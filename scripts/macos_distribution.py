#!/usr/bin/env python3
"""Bind both unsigned Mac inputs to the reviewed v0.3.3 criteria before signing.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import subprocess

import check_v033_requirements as criteria
import v032_distribution as previous
from check_ratification_packet import ROOT, exact_keys, json_object, read_file
from check_release_ready import COMMIT, SHA, digest, git, require, resolve_requirements_commit
from rehearse_macos_pkg import TARGETS, rehearsal_component
from stable_readiness import positive_id
from stage_github_macos_signing_input import MAX_COMPONENT

VERSION = criteria.PRODUCT_VERSION
PREFIX = previous.PREFIX
INPUTS = "release/v0.3.3-unsigned-macos.json"
SELECTED = ("source_commit", "target", "run_id", "attempt", "artifact_id", "artifact")


def same(left, right):
    # JSON booleans and floats must never compare equal to sizes or run identities.
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def unsigned_inputs(data):
    inputs = json_object(data, INPUTS)
    exact_keys(inputs, set(TARGETS), "both v0.3.3 Mac inputs")
    for target, item in inputs.items():
        exact_keys(item, {*SELECTED, "source_tree", "product_version", "minimum_macos", "checker",
                          "identifier", "install_location", "gmp"}, target)
        require(item["target"] == target and item["product_version"] == VERSION and item["minimum_macos"] == "15.0"
                and (item["identifier"], item["install_location"]) == rehearsal_component(target, VERSION),
                "expected an unsigned v0.3.3 rehearsal component for this target")
        require(all(type(item[k]) is str and COMMIT.fullmatch(item[k]) for k in ("source_commit", "source_tree"))
                and all(positive_id(item[k]) for k in ("run_id", "attempt"))
                and type(item["artifact_id"]) is int and item["artifact_id"] > 0,
                "invalid unsigned run identity")
        for name in ("checker", "artifact"):
            value = item[name]
            fields = {"size", "sha256"}
            if name == "checker":
                fields.add("mode")
            exact_keys(value, fields, name)
            require(type(value["size"]) is int and 0 < value["size"] <= MAX_COMPONENT
                    and type(value["sha256"]) is str and SHA.fullmatch(value["sha256"]),
                    "invalid unsigned file identity")
        require(item["checker"]["mode"] == "100755", "expected an executable checker")
        exact_keys(item["gmp"], {"header_sha256", "library_sha256", "receipt_sha256"}, "paired GMP")
        require(all(type(v) is str and SHA.fullmatch(v) for v in item["gmp"].values()), "invalid GMP input")
    for key in ("source_commit", "source_tree"):
        require(len({row[key] for row in inputs.values()}) == 1, "Mac inputs span different sources")
    for key in ("run_id", "artifact_id"):
        require(len({row[key] for row in inputs.values()}) == len(TARGETS), "reused unsigned Mac run or artifact")
    return inputs


def preflight(selection, approval_commit, *, root=ROOT, api=None):
    """Run on protected main before requesting access to the signing environment."""
    raw = read_file(root, INPUTS)
    record = unsigned_inputs(raw)[selection["target"]]
    require(same(selection, {key: record[key] for key in SELECTED}), "unexpected v0.3.3 unsigned selection")
    source = record["source_commit"]
    resolve_requirements_commit(root, approval_commit)
    approval = json_object(git(root, "--no-replace-objects", "show", f"{approval_commit}:{criteria.APPROVAL}"),
                           criteria.APPROVAL)
    base = approval["requirements_base"]
    resolve_requirements_commit(root, base)
    for earlier, later in ((source, base), (base, approval_commit), (approval_commit, "HEAD")):
        git(root, "--no-replace-objects", "merge-base", "--is-ancestor", earlier, later)
    reviewed = git(root, "--no-replace-objects", "show", f"{base}:{INPUTS}")
    requirements = json_object(git(root, "--no-replace-objects", "show", f"{base}:{criteria.REQUIREMENTS}"),
                               criteria.REQUIREMENTS)
    binding = dict(path=INPUTS, sha256=digest(raw))
    require(raw == reviewed and requirements["scope"].get("macos_inputs") == binding,
            "Mac inputs differ from the v0.3.3 requirements")
    result = criteria.check(root, base, approval_commit, candidate=source, api=api)
    require(result["source_tree"] == record["source_tree"], "unsigned source tree mismatch")
    return result | dict(macos_inputs=binding, target=selection["target"], artifact_id=selection["artifact_id"])


def component(target):
    arch = TARGETS[target].replace("_", "-")
    return f"io.github.mgyamada.qleisli.{arch}", str(PREFIX / VERSION)


def signing_input(selection):
    """Match the staged ZIP contents against the same records checked in preflight."""
    if selection["product_version"] == previous.VERSION:
        return previous.signing_input(selection)
    target = selection["target"]
    require(same(selection, unsigned_inputs(read_file(ROOT, INPUTS))[target]),
            "expanded input differs from the reviewed v0.3.3 unsigned build")
    identifier, location = component(target)
    return selection | dict(identifier=identifier, install_location=location)


def check_product(product, target, version):
    if version == previous.VERSION:
        return previous.check_product(product, target)
    expected, location = component(target)
    require(version == VERSION and product["component"]["version"] == version
            and product["component"]["identifier"] == expected and product["install_location"] == location
            and product["target"] == target and product["minimum_macos"] == "15.0",
            "unexpected v0.3.3 distribution component or install location")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", required=True)
    parser.add_argument("--approval-commit", required=True)
    args = parser.parse_args()
    try:
        selection = json_object(args.selection.encode(), "selection")
        print(json.dumps(preflight(selection, args.approval_commit), sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"v0.3.3 distribution preflight failed: {error}\n")
