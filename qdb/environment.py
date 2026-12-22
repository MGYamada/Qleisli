"""Offline proof environment inventory. Only a reviewed build can set the pins."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

MODULES = ("Dagger", "FiniteMatrix", "OrderedCircuit", "UnitaryEquiv")
SYSTEM = "/usr/bin:/bin:/usr/sbin:/sbin"
MANIFEST = "334da4f0c7d5e5bbb3d457555de7a0bf41599486bfaaa7b868051d6fdff90ff2"


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def checksum(path):
    with path.open("rb") as reader:
        return hashlib.file_digest(reader, "sha256").hexdigest()


def inventory(root, native):
    if not root.is_absolute() or ":" in str(root) or not native.is_file():
        raise ValueError("paths")
    manifest = root / "lake-manifest.json"
    version = "leanprover/lean4:v4.35.0"
    home = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0"
    if checksum(manifest) != MANIFEST or (root / "lean-toolchain").read_text().strip() != version:
        raise ValueError("toolchain")
    builds = []
    revisions = {}
    for package in json.loads(manifest.read_bytes())["packages"]:
        name = package["name"]
        directory = root / ".lake/packages" / name

        def git(*args):
            return subprocess.run(["/usr/bin/git", "--no-optional-locks", "-c", "core.fsmonitor=false",
                                   *args], cwd=directory, env={"PATH": SYSTEM, "GIT_CONFIG_NOSYSTEM": "1"},
                                  check=True, timeout=30, capture_output=True).stdout.strip()

        if (git("rev-parse", "HEAD").decode() != package["rev"] or
                git("status", "--porcelain", "--untracked-files=no")):
            raise ValueError("dependency")
        revisions[name] = package["rev"]
        builds.append(directory / ".lake/build/lib/lean")
    builds.append(root / ".lake/build/lib/lean")
    # Bind imported binaries too. A clean git checkout alone says nothing
    # about local Lake products, including shadowing modules.
    paths = {}
    for i, base in enumerate(builds):
        for directory, folders, names in os.walk(base):
            for name in folders + names:
                if not (name.endswith((".olean", ".olean.private", ".olean.server", ".ir"))
                        or name in folders):
                    continue
                path = Path(directory) / name
                if path.is_symlink():
                    raise ValueError("indirection")
                if name not in folders:
                    paths[f"{i}/{path.relative_to(base)}"] = path
    with ThreadPoolExecutor(max_workers=4) as pool:
        binaries = dict(zip(paths, pool.map(checksum, paths.values()), strict=True))
    files = ["lean-toolchain", "lakefile.toml"] + [f"QPTL/{m}.lean" for m in MODULES]
    lean = home / "bin/lean"
    result = dict(toolchain=version, manifest=MANIFEST, packages=revisions,
                  sources={p: checksum(root / p) for p in files},
                  qptl_commit="04e10a6f80da62a7fa165a62c0790c7781f9c69b",
                  modules=digest(canonical(binaries)), native=checksum(native),
                  lean=checksum(lean), checker=checksum(home / "bin/leanchecker"),
                  runtime=checksum(home / "lib/lean/libleanshared.dylib"))
    return result, lean, os.pathsep.join(map(str, builds))
