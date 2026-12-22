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
import tomllib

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


def git(directory, *args):
    return subprocess.run(["/usr/bin/git", "--no-optional-locks", "--no-replace-objects",
                           "-c", "core.fsmonitor=false", *args], cwd=directory,
                          env={"PATH": SYSTEM, "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull},
                          check=True, timeout=30, capture_output=True).stdout.strip()


def qptl_revision(root, release):
    # The QPTL tree changes when its product version changes. Capture the
    # actual source revision even when the debugger is built in a later commit.
    if (git(root, "rev-parse", "--show-prefix") != b"qptl/" or
            git(root, "status", "--porcelain", "--untracked-files=no", "--", ".") or
            tomllib.loads((root/"lakefile.toml").read_text())["version"] != release):
        raise ValueError("QPTL source")
    revision = git(root, "log", "-1", "--format=%H", "--", ".").decode()
    if len(revision) != 40 or any(c not in "0123456789abcdef" for c in revision):
        raise ValueError("QPTL revision")
    return revision


def inventory(root, native, release):
    if not root.is_absolute() or ":" in str(root) or not native.is_file():
        raise ValueError("paths")
    manifest = root / "lake-manifest.json"
    version = "leanprover/lean4:v4.35.0"
    home = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0"
    if checksum(manifest) != MANIFEST or (root / "lean-toolchain").read_text().strip() != version:
        raise ValueError("toolchain")
    revision = qptl_revision(root, release)
    builds = []
    revisions = {}
    for package in json.loads(manifest.read_bytes())["packages"]:
        name = package["name"]
        directory = root / ".lake/packages" / name

        if (git(directory, "rev-parse", "HEAD").decode() != package["rev"] or
                git(directory, "status", "--porcelain", "--untracked-files=no")):
            raise ValueError("dependency")
        revisions[name] = package["rev"]
        builds.append(directory / ".lake/build/lib/lean")
    builds.append(root / ".lake/build/lib/lean")
    if not all((builds[-1] / "QPTL" / f"{m}.olean").is_file() for m in MODULES):
        raise ValueError("missing QPTL modules")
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
                  qptl_commit=revision,
                  modules=digest(canonical(binaries)), native=checksum(native),
                  lean=checksum(lean), checker=checksum(home / "bin/leanchecker"),
                  runtime=checksum(home / "lib/lean/libleanshared.dylib"))
    return result, lean, os.pathsep.join(map(str, builds))
