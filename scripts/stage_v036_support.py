#!/usr/bin/env python3
"""Materialize the reviewed version-only tree for unpublished support tests.

This projection has no refreshed proof records, QDB pins or approval. Never use
it to qualify a CLI, create a tag or select a publishing source.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_distribution import extract_checked, require
import maintain_release as release
from stage_qlirgo_support import support_files

BASE = "6a4f9bf645b1d26d6e2c29327414ede9540ce84f"
TREE = "cf5096b7a8f0e6998937325dea62fdd20012ffe3"
PROJECTION = "b349f0f6f7343b83441f13563970a8ff0f36990b"
VERSION = "0.3.6"


def synchronize(root):
    changes = release.version_plan(root, VERSION)
    inventory, review = release.inventory_plan(root, changes, [])
    require(len(changes) == 25 and len(review) == 3
            and all(row["classification"] == "version-only" for row in review),
            "unreviewed source or version transition")
    coverage, update = release.coverage_plan(root, VERSION, inventory, review)
    require(update and update["before_version"] == "0.3.5", "unexpected inventory baseline")
    for name, text in changes.items():
        (root / name).write_text(text)
    release.write_metadata_json(root, release.INVENTORY, inventory)
    release.write_metadata_json(root, release.COVERAGE, coverage)
    return sorted([*changes, release.INVENTORY, release.COVERAGE])


def projection(root):
    """Use a private clone. Read the exact Git base, never the caller's worktree or index."""
    with tempfile.TemporaryDirectory(prefix="support-036-") as tmp:
        repo = Path(tmp) / "repo"
        env = os.environ.copy()
        for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
                    "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            env.pop(key, None)
        subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout",
                        str(root.resolve(strict=True)), str(repo)], env=env, check=True)

        def git(*args):
            return subprocess.check_output(["git", "--no-replace-objects", *args], env=env, cwd=repo,
                                           text=True).strip()

        git("checkout", "--quiet", "--detach", BASE)
        paths = synchronize(repo)
        git("add", "--", *paths)
        tree = git("write-tree")
        require(tree == TREE and git("diff", "--no-renames", "--name-only", BASE, tree).splitlines() == paths,
                "different support rehearsal tree")
        # Stable test provenance for the support receipt, independent of machine, time and user.
        stamp = git("show", "-s", "--format=%ct", BASE) + " +0000"
        for role in ("AUTHOR", "COMMITTER"):
            env.update({f"GIT_{role}_NAME": "Qleisli support rehearsal",
                        f"GIT_{role}_EMAIL": "rehearsal@example.invalid", f"GIT_{role}_DATE": stamp})
        commit = git("-c", "i18n.commitEncoding=UTF-8", "commit-tree", "--no-gpg-sign",
                     tree, "-p", BASE, "-m", "Test only the unpublished 0.3.6 support package")
        require(commit == PROJECTION, "different source identity for the support receipt")
        files, receipt = support_files(repo, commit)
        require(receipt["source_tree"] == TREE and receipt["product_version"] == VERSION,
                "different support input")
        return files, dict(base=BASE, commit=commit, tree=TREE, version=VERSION, changed=paths,
                           files=len(files), release_authority=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path, help="local Git checkout containing the reviewed base")
    parser.add_argument("destination", type=Path, help="new external directory for the support crate")
    options = parser.parse_args()
    files, report = projection(options.root)
    extract_checked(files, options.destination)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
