#!/usr/bin/env python3
"""Bind a manual package, relink or site rehearsal to the selected source.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import os
from pathlib import Path
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_qlirgo_support import support_pin
from check_qleisli_sources import PIN
from check_ratification_packet import ROOT
from check_release_ready import COMMIT, git, require
from check_v032_wide_package import WIDE_VERSIONS
from stage_qlirgo_support import GRAPH_VERSIONS, PAIRED_VERSIONS


def select(root, commit, tree, version, *, unsigned=False):
    require(COMMIT.fullmatch(commit) and
            git(root, "--no-replace-objects", "rev-parse", "HEAD").decode().strip() == commit and
            not git(root, "--no-replace-objects", "status", "--porcelain", "--untracked-files=all"),
            "expected the exact clean workflow checkout")
    package = tomllib.loads(git(root, "--no-replace-objects", "show", commit + ":Cargo.toml").decode())["package"]
    require(package["name"] == "qleisli" and package.get("publish") is False
            and package["version"] in WIDE_VERSIONS, "unsupported unsigned product")
    if unsigned:
        require(version is None and not tree, "unsigned package selects the version at the supplied commit")
        version = package["version"]
    else:
        require(version in GRAPH_VERSIONS and version == package["version"],
                "workflow selection differs from the candidate version")
        require(COMMIT.fullmatch(tree) and
                git(root, "--no-replace-objects", "rev-parse", "HEAD^{tree}").decode().strip() == tree,
                "expected the reviewed source tree")
    if version in PAIRED_VERSIONS:
        support_pin(git(root, "--no-replace-objects", "show", f"{commit}:{PIN}"), version)
    return version


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--tree", default="")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--version")
    mode.add_argument("--unsigned", action="store_true")
    args = parser.parse_args()
    require(os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch" and
            args.commit == os.environ["GITHUB_SHA"] == os.environ["GITHUB_WORKFLOW_SHA"],
            "expected a manual dispatch of the selected candidate")
    print(select(ROOT, args.commit, args.tree, args.version, unsigned=args.unsigned))


if __name__ == "__main__":
    main()
