#!/usr/bin/env python3
"""Authenticate the separate release criteria and the exact pair selected by the candidate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import subprocess
import tomllib

from check_distribution import DistributionError
from check_maintained_support import support_pin
from check_qleisli_sources import PIN
from check_ratification_packet import PacketError, ROOT, json_object
from check_release_ready import digest, envelope, git, require
from stage_qlirgo_support import PAIRED_VERSIONS
from stable_readiness import approved_release_requirements


def check(root, base, approval_commit, *, version, api=None, candidate=None):
    require(version in PAIRED_VERSIONS, "unsupported paired release version")
    profile = "v" + version.replace(".", "")
    requirements_path = f"release/v{version}-requirements.json"
    approval_path = f"release/v{version}-requirements-approval.json"
    review_path = f"release/v{version}-requirements-review.md"
    candidate, raw = approved_release_requirements(
        root, base, approval_commit, product_version=version, requirements_path=requirements_path,
        approval_path=approval_path, api=api, candidate=candidate,
    )
    criteria = json_object(raw, requirements_path)
    envelope(criteria, f"{profile}-release-requirements", {"product_version", "candidate", "lineage", "scope"})
    require(criteria["candidate"] == candidate, f"v{version} requirements name a different candidate")
    scope = criteria["scope"]
    tree = git(root, "--no-replace-objects", "rev-parse", candidate + "^{tree}").decode().strip()
    require(type(scope) is dict and scope.get("source_tree") == tree, f"unreviewed v{version} source tree")
    manifest = git(root, "--no-replace-objects", "show", f"{candidate}:Cargo.toml")
    package = tomllib.loads(manifest.decode()).get("package", {})
    require(package.get("name") == "qleisli" and package.get("version") == version
            and package.get("publish") is False, f"expected the v{version} registry-retired Qleisli CLI")
    pin = support_pin(git(root, "--no-replace-objects", "show", f"{candidate}:{PIN}"), version)
    require(scope.get("support_pair") == pin, f"unreviewed v{version} companion or lock selection")
    # The issue dispositions and release stages live at the criteria commit,
    # separate from both the earlier candidate and the later approval record.
    review = git(root, "--no-replace-objects", "show", f"{base}:{review_path}")
    require(review.strip() and scope.get("review") == dict(path=review_path, sha256=digest(review)),
            f"unreviewed v{version} release review document")
    return dict(format=f"qleisli.{profile}-requirements-approval-receipt", version=1,
                product_version=version, candidate=candidate, source_tree=tree, support_pair=pin,
                review_sha256=digest(review),
                requirements_base=base, requirements_sha256=digest(raw), approval_commit=approval_commit,
                status="requirements-approved")


def main(version):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--base-ref", required=True)
    parser.add_argument("--approval-commit", required=True)
    parser.add_argument("--candidate", help="exact product commit to check instead of the root checkout's HEAD")
    args = parser.parse_args()
    try:
        report = check(args.root, args.base_ref, args.approval_commit, version=version, candidate=args.candidate)
    except (PacketError, DistributionError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"v{version} requirements approval failed: {error}\n")
    print(json.dumps(report, sort_keys=True))
