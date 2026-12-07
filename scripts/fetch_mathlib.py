#!/usr/bin/env python3
"""Fetch the official prebuilt closure of the Mathlib imports used by a Lake package."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import subprocess
import sys

from check_docs import lean_imports


def imports(roots):
    modules = set()
    for root in roots:
        files = root.rglob("*.lean") if root.is_dir() else [root]
        for path in files:
            if ".lake" in path.parts:
                continue
            modules.update(name for name in lean_imports(path.read_text(encoding="utf-8"))
                           if name == "Mathlib" or name.startswith("Mathlib."))
    if not modules:
        raise ValueError("no Mathlib imports found")
    return sorted(modules)


def fetch(roots):
    modules = imports(roots)
    subprocess.run(["lake", "exe", "cache", "get", *modules], check=True)
    # A cache miss can be a warning. Refuse a cold source build on the runner.
    subprocess.run(["lake", "--no-build", "build", *("+" + m for m in modules)], check=True)


if __name__ == "__main__":
    fetch([Path(arg) for arg in sys.argv[1:]])
