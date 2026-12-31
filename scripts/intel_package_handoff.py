#!/usr/bin/env python3
"""Transfer the intact unsigned Intel package between native jobs of one run.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from pathlib import Path
import re
import shutil
import stat
import subprocess
import zipfile

from build_pinned_gmp import host_target
from check_qleisli_sources import file_digest
from check_release_ready import COMMIT, SHA, require
from stable_readiness import positive_id
from stage_qlirgo_support import rehearsal_version
from stage_github_macos_signing_input import GMP_PREFIX, MAX_COMPONENT, stage_input

TARGET = "x86_64-apple-darwin"
VERSION = rehearsal_version()
PACKAGE = f"output/qleisli-{VERSION}-{TARGET}-rehearsal.pkg"
CONTROL = "evidence/v0.3.1-compatibility-checker"
STATIC = {PACKAGE, *GMP_PREFIX}
REQUIRED = STATIC | {
    CONTROL, "evidence/run-context.txt", "evidence/paired-native-build.json", "evidence/compiler-source.json",
    "evidence/rehearsal.json", "evidence/gmp-build.json", "evidence/book-qft/report.json",
    "evidence/legacy-compatibility.json", "evidence/matrix-wire-cutover.json", "evidence/wide-limit-timings.json",
    *(f"evidence/ac5-benchmark-{i}.txt" for i in (1, 2, 3)),
}
if VERSION in ("0.3.5", "0.3.6"):
    REQUIRED.add("evidence/checker-selection.json")


def check_entries(items):
    names = set()
    total = 0
    for name, size in items:
        require(name in STATIC or (re.fullmatch(r"evidence/(?:book-qft/)?[A-Za-z0-9][A-Za-z0-9._-]*", name)
                                    and not name.endswith(".")), "unexpected intermediate path")
        require(name not in names and 0 <= size <= MAX_COMPONENT, "duplicate or oversized intermediate entry")
        total += size
        names.add(name)
    require(REQUIRED <= names and len(names) <= 128 and total <= 3 * MAX_COMPONENT,
            "missing or excessive Intel rehearsal inputs")


def pack(work, archive):
    sources = [work / name for name in STATIC]
    for path in (work / "evidence").rglob("*"):
        require(not path.is_symlink(), "unexpected link in evidence")
        if not path.is_dir():
            sources.append(path)
    items = {}
    for path in sources:
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and path.resolve() == path, "expected a regular file in the work tree")
        items[path.relative_to(work).as_posix()] = info.st_size
    check_entries(items.items())
    with zipfile.ZipFile(archive, "x", zipfile.ZIP_DEFLATED, compresslevel=1) as bundle:
        for name in sorted(items):
            bundle.write(work / name, name)
    return file_digest(archive)


def transfer(args):
    require(COMMIT.fullmatch(args.commit) and SHA.fullmatch(args.sha256)
            and positive_id(args.run_id) and positive_id(args.attempt), "invalid Intel transfer selection")
    info = args.archive.lstat()
    require(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= MAX_COMPONENT
            and file_digest(args.archive) == args.sha256, "wrong intermediate archive")
    selection = dict(source_commit=args.commit, target=TARGET, run_id=args.run_id, attempt=args.attempt,
                     artifact=dict(size=info.st_size, sha256=args.sha256))
    with zipfile.ZipFile(args.archive) as bundle:
        check_entries((item.filename, item.file_size) for item in bundle.infolist())
        for item in bundle.infolist():
            require(item.orig_filename == item.filename and stat.S_ISREG(item.external_attr >> 16),
                    "unexpected non-file in intermediate archive")
        if args.mode == "stage":
            args.work.mkdir(mode=0o700)
            # Verify the run context, Git tree, paired GMP, checker, legacy
            # control, component BOM, modes and payload before execution.
            stage_input(args.archive, selection, args.work / "expanded", unsigned_version=VERSION)
            (args.work / "expanded/legacy-checker").chmod(0o700)
        for item in bundle.infolist():
            dest = args.work / item.filename
            if args.mode == "stage":
                dest.parent.mkdir(parents=True, exist_ok=True)
                with bundle.open(item) as source, dest.open("xb") as output:
                    shutil.copyfileobj(source, output)
            else:
                require(dest.resolve() == dest and dest.is_file() and dest.stat().st_size == item.file_size,
                        "changed intermediate file")
                with bundle.open(item) as source, dest.open("rb") as output:
                    while block := source.read(1 << 20):
                        require(block == output.read(len(block)), "different package or evidence after companion tests")
    require(file_digest(args.archive) == args.sha256, "changed transfer archive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pack", "stage", "verify"))
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    for name in ("commit", "run-id", "attempt", "sha256"):
        parser.add_argument("--" + name, default="")
    args = parser.parse_args()
    args.work = args.work.resolve()
    try:
        require(host_target() == TARGET, "Intel Mac required for both jobs")
        if args.mode == "pack":
            print(pack(args.work, args.archive))
        else:
            transfer(args)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError, zipfile.BadZipFile) as error:
        parser.exit(1, f"Intel package transfer failed: {error}\n")


if __name__ == "__main__":
    main()
