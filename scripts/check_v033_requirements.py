#!/usr/bin/env python3
"""Authenticate the separate v0.3.3 criteria and the exact pair selected by the candidate.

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
from stable_readiness import approved_release_requirements

PRODUCT_VERSION = "0.3.3"
REQUIREMENTS = "release/v0.3.3-requirements.json"
REVIEW = "release/v0.3.3-requirements-review.md"
APPROVAL = "release/v0.3.3-requirements-approval.json"


def check(root, base, approval_commit, *, api=None, candidate=None):
    candidate, raw = approved_release_requirements(
        root, base, approval_commit, product_version=PRODUCT_VERSION, requirements_path=REQUIREMENTS,
        approval_path=APPROVAL, api=api, candidate=candidate,
    )
    criteria = json_object(raw, REQUIREMENTS)
    envelope(criteria, "v033-release-requirements", {"product_version", "candidate", "lineage", "scope"})
    require(criteria["candidate"] == candidate, "v0.3.3 requirements name a different candidate")
    scope = criteria["scope"]
    tree = git(root, "--no-replace-objects", "rev-parse", candidate + "^{tree}").decode().strip()
    require(type(scope) is dict and scope.get("source_tree") == tree, "unreviewed v0.3.3 source tree")
    manifest = git(root, "--no-replace-objects", "show", f"{candidate}:Cargo.toml")
    package = tomllib.loads(manifest.decode()).get("package", {})
    require(package.get("name") == "qleisli" and package.get("version") == PRODUCT_VERSION
            and package.get("publish") is False, "expected the v0.3.3 registry-retired Qleisli CLI")
    pin = support_pin(git(root, "--no-replace-objects", "show", f"{candidate}:{PIN}"), PRODUCT_VERSION)
    require(scope.get("support_pair") == pin, "unreviewed v0.3.3 companion or lock selection")
    # The issue dispositions and release stages live at the criteria commit,
    # separate from both the earlier candidate and the later approval record.
    review = git(root, "--no-replace-objects", "show", f"{base}:{REVIEW}")
    require(review.strip() and scope.get("review") == dict(path=REVIEW, sha256=digest(review)),
            "unreviewed v0.3.3 release review document")
    return dict(format="qleisli.v033-requirements-approval-receipt", version=1,
                product_version=PRODUCT_VERSION, candidate=candidate, source_tree=tree, support_pair=pin,
                review_sha256=digest(review),
                requirements_base=base, requirements_sha256=digest(raw), approval_commit=approval_commit,
                status="requirements-approved")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--base-ref", required=True)
    parser.add_argument("--approval-commit", required=True)
    args = parser.parse_args()
    try:
        report = check(args.root, args.base_ref, args.approval_commit)
    except (PacketError, DistributionError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"v0.3.3 requirements approval failed: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
