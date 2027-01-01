#!/usr/bin/env python3
"""Bind both unsigned Mac inputs to the reviewed release criteria before signing.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import subprocess
import tomllib

import check_v033_requirements as criteria
import check_v034_requirements as v034
import check_v035_requirements as v035
import check_v036_requirements as v036
import v032_distribution as previous
from check_ratification_packet import ROOT, exact_keys, json_object, read_file
from check_release_ready import COMMIT, SHA, digest, git, require, resolve_requirements_commit
from rehearse_macos_pkg import TARGETS, rehearsal_component
from stable_readiness import positive_id
from stage_github_macos_signing_input import MAX_COMPONENT

VERSION = criteria.PRODUCT_VERSION
PROFILES = {item.PRODUCT_VERSION: item for item in (criteria, v034, v035, v036)}
# Unsigned file comparison cannot opt a release into protected distribution.
UNSIGNED_VERSIONS = tuple(PROFILES)
PREFIX = previous.PREFIX
SELECTED = ("source_commit", "target", "run_id", "attempt", "artifact_id", "artifact")


def same(left, right):
    # JSON booleans and floats must never compare equal to sizes or run identities.
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def input_path(version):
    require(version in PROFILES, "unsupported Mac release version")
    return f"release/v{version}-unsigned-macos.json"


def unsigned_inputs(data, version=VERSION):
    require(version in UNSIGNED_VERSIONS, "unsupported Mac rehearsal version")
    inputs = json_object(data, f"release/v{version}-unsigned-macos.json")
    exact_keys(inputs, set(TARGETS), f"both v{version} Mac inputs")
    for target, item in inputs.items():
        exact_keys(item, {*SELECTED, "source_tree", "product_version", "minimum_macos", "checker",
                          "identifier", "install_location", "gmp"}, target)
        require(item["target"] == target and item["product_version"] == version and item["minimum_macos"] == "15.0"
                and (item["identifier"], item["install_location"]) == rehearsal_component(target, version),
                f"expected an unsigned v{version} rehearsal component for this target")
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


def check_rehearsals(records, scope):
    """Match both approved Mac rows to the independent three-host inventory."""
    hosts = scope["distribution"]["unsigned_rehearsals"]
    for target, row in records.items():
        host = hosts[target]
        expected = dict(artifact_id=row["artifact_id"], run_id=int(row["run_id"]),
                        attempt=int(row["attempt"]), zip_sha256=row["artifact"]["sha256"])
        require(same({key: host[key] for key in expected}, expected)
                and host["executables"]["qleisli-kernel"] == row["checker"]["sha256"],
                "Mac input differs from the approved host rehearsal")


def preflight(selection, approval_commit, *, root=ROOT, api=None):
    """Run on protected main before requesting access to the signing environment."""
    source = selection["source_commit"]
    require(type(source) is str and COMMIT.fullmatch(source), "expected an exact unsigned source commit")
    manifest = git(root, "--no-replace-objects", "show", f"{source}:Cargo.toml")
    version = tomllib.loads(manifest.decode())["package"]["version"]
    inputs = input_path(version)
    profile = PROFILES[version]
    raw = read_file(root, inputs)
    records = unsigned_inputs(raw, version)
    record = records[selection["target"]]
    require(same(selection, {key: record[key] for key in SELECTED}), f"unexpected v{version} unsigned selection")
    resolve_requirements_commit(root, approval_commit)
    approval = json_object(git(root, "--no-replace-objects", "show", f"{approval_commit}:{profile.APPROVAL}"),
                           profile.APPROVAL)
    base = approval["requirements_base"]
    resolve_requirements_commit(root, base)
    for earlier, later in ((source, base), (base, approval_commit), (approval_commit, "HEAD")):
        git(root, "--no-replace-objects", "merge-base", "--is-ancestor", earlier, later)
    reviewed = git(root, "--no-replace-objects", "show", f"{base}:{inputs}")
    requirements = json_object(git(root, "--no-replace-objects", "show", f"{base}:{profile.REQUIREMENTS}"),
                               profile.REQUIREMENTS)
    binding = dict(path=inputs, sha256=digest(raw))
    require(raw == reviewed and requirements["scope"].get("macos_inputs") == binding,
            f"Mac inputs differ from the v{version} requirements")
    if version in (v035.PRODUCT_VERSION, v036.PRODUCT_VERSION):
        # The reviewed sequence is C -> R -> A. Later controllers also contain the
        # same approval file, but are not the commit recording that decision.
        for commit, parent in ((base, source), (approval_commit, base)):
            parents = git(root, "--no-replace-objects", "rev-parse", f"{commit}^@").decode().splitlines()
            require(parents == [parent], f"expected the original v{version} criteria and approval commits")
        check_rehearsals(records, requirements["scope"])
        for commit, path in ((base, profile.REQUIREMENTS), (base, profile.REVIEW),
                             (approval_commit, profile.APPROVAL)):
            require(read_file(root, path) == git(root, "--no-replace-objects", "show", f"{commit}:{path}"),
                    f"controller differs from the approved v{version} records")
    result = profile.check(root, base, approval_commit, candidate=source, api=api)
    require(result["source_tree"] == record["source_tree"], "unsigned source tree mismatch")
    return result | dict(macos_inputs=binding, target=selection["target"], artifact_id=selection["artifact_id"])


def component(target, version=VERSION):
    require(version in PROFILES, "unsupported Mac release version")
    arch = TARGETS[target].replace("_", "-")
    return f"io.github.mgyamada.qleisli.{arch}", str(PREFIX / version)


def signing_input(selection):
    """Match the staged ZIP contents against the same records checked in preflight."""
    if selection["product_version"] == previous.VERSION:
        return previous.signing_input(selection)
    target = selection["target"]
    version = selection["product_version"]
    require(same(selection, unsigned_inputs(read_file(ROOT, input_path(version)), version)[target]),
            f"expanded input differs from the reviewed v{version} unsigned build")
    identifier, location = component(target, version)
    return selection | dict(identifier=identifier, install_location=location)


def check_product(product, target, version):
    if version == previous.VERSION:
        return previous.check_product(product, target)
    expected, location = component(target, version)
    require(product["component"]["version"] == version
            and product["component"]["identifier"] == expected and product["install_location"] == location
            and product["target"] == target and product["minimum_macos"] == "15.0",
            f"unexpected v{version} distribution component or install location")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", required=True)
    parser.add_argument("--approval-commit", required=True)
    args = parser.parse_args()
    try:
        selection = json_object(args.selection.encode(), "selection")
        print(json.dumps(preflight(selection, args.approval_commit), sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Mac distribution preflight failed: {error}\n")
