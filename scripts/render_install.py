#!/usr/bin/env python3
"""Render the prebuilt installation guide from staged packages.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = (
    ("Apple Silicon, macOS 15 or newer", "aarch64-apple-darwin.pkg"),
    ("Intel Mac, macOS 15 or newer", "x86_64-apple-darwin.pkg"),
    ("Ubuntu 24.04, x86-64, glibc 2.39", "x86_64-unknown-linux-gnu.tar.gz"),
)


def render(version, commit, directory):
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError("expected a stable release version")
    if not re.fullmatch(r"[a-f0-9]{40}", commit):
        raise ValueError("expected the reviewed source commit")
    template = (ROOT / "release/INSTALL.md.in").read_text()
    guidance = template.split("## Verify the download\n\n", 1)[1].split("\n\n", 1)[0]
    book = (ROOT / "docs/src/learn/install.md").read_text()
    if guidance not in book:
        raise ValueError("review verification guidance in the Book and INSTALL.md together")
    rows = []
    for host, suffix in PACKAGES:
        path = directory / f"qleisli-{version}-{suffix}"
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        rows.append(f"| {host} | `{path.name}` | {path.stat().st_size} | `{digest}` |")
    return (template.replace("@VERSION@", version).replace("@COMMIT@", commit)
            .replace("@PACKAGES@", "\n".join(rows)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    parser.add_argument("commit")
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    guide = render(**vars(args))
    with (args.directory / "INSTALL.md").open("x", encoding="utf-8") as output:
        output.write(guide)
