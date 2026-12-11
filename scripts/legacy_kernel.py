#!/usr/bin/env python3
"""Obtain one target's v0.3.1 checker for the compatibility matrix (#823, D14 and D15).

packaging/legacy-kernels.toml pins every target. A published release archive must
match its release digest and hold exactly one checker. A target that v0.3.1 did
not publish is rebuilt from the tagged commit with the pinned Lean toolchain, and
its checker must match the pinned digest. The report names the checker and its
digest for scripts/check_v032_wide_package.py.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tomllib

from build_pinned_gmp import file_digest

ROOT = Path(__file__).resolve().parents[1]
PINS = ROOT / "packaging/legacy-kernels.toml"
SHA = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
RELEASES = "https://github.com/MGYamada/Qleisli/releases/download"
MAX_ARCHIVE_BYTES = 100_000_000
CHECKER = "qleisli-kernel"
ROUTES = ("release", "tag-build")
# The tag build sees only these variables. v0.3.1's own build set no deployment
# target, so its checker records leanc's default floor; an exported
# MACOSX_DEPLOYMENT_TARGET (the paired lanes set one) would change the bytes.
BUILD_ENVIRONMENT = ("PATH", "HOME", "ELAN_HOME")
ENTRY_KEYS = {"archive", "archive_sha256", "checker_sha256"}


class LegacyError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise LegacyError(message)


def run(command, **options):
    options.setdefault("check", True)
    return subprocess.run(command, **options)


def load_pins(path=PINS):
    data = tomllib.loads(Path(path).read_text(encoding="utf-8"))
    require((data.get("format"), data.get("version")) == ("qleisli.legacy-kernels", 1),
            "unexpected legacy checker table format")
    source = data["source"]
    require(set(source) == {"version", "tag", "commit", "toolchain"} and COMMIT.fullmatch(source["commit"])
            and source["tag"] == f"v{source['version']}" and source["toolchain"].startswith("leanprover/lean4:v"),
            "the legacy source must name its version, tag, commit and Lean toolchain")
    for target, entry in data["targets"].items():
        require(set(entry) <= ENTRY_KEYS, f"{target}: unknown legacy checker fields {sorted(set(entry) - ENTRY_KEYS)}")
        require(("archive" in entry) == ("archive_sha256" in entry),
                f"{target}: a published archive needs its release digest")
        require("archive" not in entry or entry["archive"] == f"qleisli-kernel-{source['version']}-{target}.tar.gz",
                f"{target}: unexpected archive name {entry.get('archive')}")
        for key in ("archive_sha256", "checker_sha256"):
            require(key not in entry or SHA.fullmatch(entry[key]), f"{target}: {key} is not a SHA-256")
    return data


def choose_route(target, entry, requested=None):
    default = "release" if "archive" in entry else "tag-build"
    chosen = requested or default
    # Rebuilding a published target is allowed only against a pinned checker digest.
    require(chosen == default or (chosen == "tag-build" and "checker_sha256" in entry),
            f"{target}: the {chosen} route needs a published archive or a pinned checker digest")
    return chosen


def single_checker(directory):
    found = sorted(directory.rglob(CHECKER))
    require(len(found) == 1, f"expected one {CHECKER} in the legacy archive, found {len(found)}")
    mode = found[0].lstat().st_mode
    require(stat.S_ISREG(mode) and mode & 0o111, f"the legacy {CHECKER} is not an executable regular file")
    return found[0]


def from_release(pins, target, entry, work, runner):
    name = entry["archive"]
    archive = work / name
    runner(["curl", "--disable", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
            "--proto", "=https", "--proto-redir", "=https", "--max-filesize", str(MAX_ARCHIVE_BYTES),
            "--output", str(archive), f"{RELEASES}/{pins['source']['tag']}/{name}"])
    require(file_digest(archive) == entry["archive_sha256"], f"{name} differs from its release digest")
    extract = work / "extract"
    extract.mkdir()
    runner(["tar", "-xzf", str(archive), "-C", str(extract)])
    return dict(archive=dict(filename=name, sha256=entry["archive_sha256"])), single_checker(extract)


def from_tag(pins, target, work, runner, environ):
    source = pins["source"]
    commit = source["commit"]
    if runner(["git", "cat-file", "-e", f"{commit}^{{commit}}"], cwd=ROOT, check=False,
              capture_output=True).returncode != 0:
        runner(["git", "fetch", "--no-tags", "--depth=1", "origin", commit], cwd=ROOT, stdout=subprocess.DEVNULL)
    tree = work / "source"
    tree.mkdir()
    exported = runner(["git", "archive", "--format=tar", commit, "lean-kernel"], cwd=ROOT,
                      capture_output=True).stdout
    runner(["tar", "-x", "-C", str(tree)], input=exported)
    package = tree / "lean-kernel"
    require((package / "lean-toolchain").read_text(encoding="utf-8").strip() == source["toolchain"],
            f"the tagged lean-toolchain differs from {source['toolchain']}")
    environment = {name: environ[name] for name in BUILD_ENVIRONMENT if name in environ}
    lean = runner(["lean", "--version"], cwd=package, env=environment, capture_output=True,
                  text=True).stdout.strip()
    release = source["toolchain"].split(":v", 1)[1]
    require(lean.startswith(f"Lean (version {release},"), f"expected Lean {release}, found {lean!r}")
    log = work / "lake-build.log"
    with open(log, "wb") as stream:
        try:
            runner(["lake", "build", CHECKER], cwd=package, env=environment, timeout=3600,
                   stdout=stream, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError as error:
            raise LegacyError(f"the tag build failed; see {log}") from error
    record = dict(source=dict(tag=source["tag"], commit=commit, toolchain=source["toolchain"], lean=lean,
                              environment=sorted(environment)), build_log=str(log))
    return record, package / ".lake/build/bin" / CHECKER


def prepare(target, work, *, route=None, pins=None, runner=run, environ=os.environ):
    pins = load_pins() if pins is None else pins
    require(target in pins["targets"], f"no reviewed v0.3.1 checker for {target}")
    entry = pins["targets"][target]
    chosen = choose_route(target, entry, route)
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    require(not any(work.iterdir()), f"choose an empty work directory: {work}")
    if chosen == "release":
        record, built = from_release(pins, target, entry, work, runner)
    else:
        record, built = from_tag(pins, target, work, runner, environ)
    digest = file_digest(built)
    pinned = entry.get("checker_sha256")
    require(pinned is not None or chosen == "release",
            f"no pinned checker digest for {target}; this build produced {digest}")
    require(pinned in (None, digest), f"the {target} checker {digest} differs from the pinned {pinned}")
    checker = work / "bin" / CHECKER
    checker.parent.mkdir()
    shutil.copy2(built, checker)
    require(file_digest(checker) == digest, "the legacy checker changed while it was copied")
    return dict(format="qleisli.legacy-kernel", version=1, product_version=pins["source"]["version"],
                target=target, route=chosen, checker=str(checker), checker_sha256=digest, **record)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--target", required=True)
    parser.add_argument("--work", type=Path, required=True, help="empty directory for the archive or build")
    parser.add_argument("--route", choices=ROUTES, help="override the target's route (rebuild a pinned checker)")
    args = parser.parse_args(argv)
    try:
        report = prepare(args.target, args.work, route=args.route)
    except (LegacyError, OSError, KeyError, TypeError, ValueError, tomllib.TOMLDecodeError,
            subprocess.SubprocessError) as error:
        parser.exit(1, f"legacy checker: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
