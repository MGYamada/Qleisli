#!/usr/bin/env python3
"""Authenticate the separately reviewed Qleisli v0.3.2 requirements.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import subprocess
import tomllib

from check_ratification_packet import PacketError, ROOT, json_object
from check_release_ready import digest, envelope, git, require
from stable_readiness import approved_release_requirements

PRODUCT_VERSION = "0.3.2"
REQUIREMENTS = "release/v0.3.2-requirements.json"
APPROVAL = "release/v0.3.2-requirements-approval.json"


def check(root, base, approval_commit, *, api=None, candidate=None):
    candidate, raw = approved_release_requirements(
        root, base, approval_commit, product_version=PRODUCT_VERSION, requirements_path=REQUIREMENTS,
        approval_path=APPROVAL, api=api, candidate=candidate,
    )
    criteria = json_object(raw, REQUIREMENTS)
    envelope(criteria, "v032-release-requirements", {"product_version", "candidate", "lineage", "scope"})
    require(criteria["candidate"] == candidate, "v0.3.2 requirements name a different candidate")
    require(type(criteria["scope"]) is dict and criteria["scope"], "v0.3.2 requirements lack a reviewed scope")
    manifest = git(root, "--no-replace-objects", "show", f"{candidate}:Cargo.toml")
    product = tomllib.loads(manifest.decode()).get("package", {})
    require(type(product) is dict and product.get("name") == "qleisli" and product.get("version") == PRODUCT_VERSION,
            "v0.3.2 requirements need a Qleisli v0.3.2 candidate")
    return dict(format="qleisli.v032-requirements-approval-receipt", version=1,
                product_version=PRODUCT_VERSION, candidate=candidate, requirements_base=base,
                requirements_sha256=digest(raw), approval_commit=approval_commit,
                status="requirements-approved")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--base-ref", required=True)
    parser.add_argument("--approval-commit", required=True)
    args = parser.parse_args()
    try:
        report = check(args.root, args.base_ref, args.approval_commit)
    except (PacketError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"v0.3.2 requirements approval failed: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
