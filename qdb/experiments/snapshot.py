"""Propose a local proof-environment inventory for review without editing any pin."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
import json
from pathlib import Path
import platform
import subprocess
import tomllib

from records import PIN, RELEASE, ROOT, require, worker


def checkout(commit):
    require(worker.git(ROOT, "rev-parse", "HEAD").decode() == commit, "expected the full candidate commit")
    require(not worker.git(ROOT, "status", "--porcelain"), "expected a clean candidate checkout")
    require(tomllib.loads((ROOT/"lean-kernel/lakefile.toml").read_text())["version"] == RELEASE,
            "mismatched native verifier source version")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--commit", required=True, help="full synchronized source commit")
    parser.add_argument("--kernel", type=Path, required=True, help="matching locally built native checker")
    parser.add_argument("--output", type=Path, required=True, help="new file outside the checkout")
    args = parser.parse_args()
    checkout(args.commit)
    require(platform.system() == "Darwin" and platform.machine() == "arm64", "expected macOS arm64")
    require(not args.output.resolve().is_relative_to(ROOT), "write proposals outside the checkout")
    proposed, _, _ = worker.inventory(ROOT/"qptl", args.kernel.resolve(strict=True), RELEASE)
    checkout(args.commit)
    with args.output.open("x") as file:
        file.write(json.dumps(proposed, sort_keys=True, indent=2)+"\n")
    print(f"Proposed inventory for {RELEASE} at {args.commit}, SHA-256 {worker.checksum(args.output)}")
    print("Changed fields", sorted(k for k in proposed.keys() | PIN.keys() if proposed.get(k) != PIN.get(k)))
    print("Review source and binary provenance before embedding. No pins were changed.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as error:
        raise SystemExit(str(error)) from None
