#!/usr/bin/env python3
"""Measure stock source companion tools, without exporting an executable or issuing a pair.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tomllib
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_pinned_gmp import host_target
from check_distribution import clean_candidate, digest, extract_checked, require, verify_extracted_source
from check_maintained_support import selected_pin, verify_locks
from check_qlirgo_support import TOOLS, WORKSPACES, capture_companion, verify_resolution
from stage_qlirgo_support import support_files, verify_package

PRODUCT = "27f99702dfaba6e9940f1823e1e86dd0d363db47"
TREE = "c5bfdb62bc47fe244f75d0094d8c55218599715a"
COMPANION = "d1ab741303eaa1f6543c6c62ae9fb942b30958e0"
CTREE = "f16c9e73c2e78993387285b8f6270112bb264133"
ZIP = "c8e808e8309da7bb4f5a95d4c4ae2ff8bac86430ceec403053b941f822ae2ed0"
SUPPORT = "2e4e7b777dff57b04e3bb2193ba8b0275e7047e76ba5ae54e072a5eadd361edb"
VERSION = "0.3.3"
CRATE = f"qleisli-tooling-{VERSION}.crate"


def identity(raw):
    return dict(bytes=len(raw), sha256="sha256:" + digest(raw))


def tool_identity(binary):
    require(not binary.is_symlink() and binary.is_file() and os.access(binary, os.X_OK),
            f"missing tool {binary.name}")
    data = binary.read_bytes()
    require(0 < len(data) <= 64 * 1024 * 1024, "unexpected tool size")
    return identity(data)


def selection(product, companion, archive):
    require(clean_candidate(product) == dict(commit=PRODUCT, tree=TREE, clean=True), "wrong product")
    require(clean_candidate(companion) == dict(commit=COMPANION, tree=CTREE, clean=True), "wrong companion")
    require(archive.is_file() and not archive.is_symlink() and archive.stat().st_size == 1307021
            and digest(archive.read_bytes()) == ZIP, "unexpected CI input")
    key = "maintained-support/package-target/package/" + CRATE
    with ZipFile(archive) as z:
        require(z.namelist().count(key) == 1, "ambiguous support artifact")
        raw = z.read(key)
    require(digest(raw) == SUPPORT, "wrong support crate")
    files, record = support_files(product, PRODUCT)
    require(record["source_tree"] == TREE and record["product_version"] == VERSION, "unexpected source")
    pin = selected_pin(product, VERSION)
    require(pin["commit"] == COMPANION, "companion pin changed")
    return pin, raw, verify_package(raw, files, VERSION)


def resolution(root, package, workspace, target, env):
    raw = subprocess.check_output(["cargo", "metadata", "--frozen", "--format-version=1",
                                   "--filter-platform", target], cwd=root / workspace, env=env)
    data = json.loads(raw)
    verify_resolution(data, package, VERSION)
    selected = sorted((p["name"], p["version"], p["source"]) for p in data["packages"])
    for name, version in (("rustix", "1.1.6"), ("libc", "0.2.191")):
        require([v for n, v, _ in selected if n == name] == [version], f"wrong {name}")
    require(not any("gmp" in n or "mpfr" in n for n, _, _ in selected), "unexpected native library")
    return dict(packages=len(selected), resolution=identity(json.dumps(selected).encode()))


def pack(root, archive):
    infos = {name: tool_identity(root / name) for name in TOOLS}
    require(len({item["sha256"] for item in infos.values()}) == len(TOOLS), "duplicate image")
    with tarfile.open(archive, "x:", format=tarfile.USTAR_FORMAT) as tf:
        for name in sorted(TOOLS):
            item = tarfile.TarInfo("bin/" + name)
            item.mode, item.size = 0o755, infos[name]["bytes"]
            with (root / name).open("rb") as source:
                tf.addfile(item, source)
    return infos, identity(archive.read_bytes())


def reconstruct(archive, images, expected, dest):
    require(not archive.is_symlink() and identity(archive.read_bytes()) == expected, "archive mismatch")
    require(set(images) == set(TOOLS), "wrong inventory")
    dest.mkdir(mode=0o700)
    with tarfile.open(archive, "r:") as tf:
        require(tf.getnames() == ["bin/" + k for k in sorted(TOOLS)], "wrong archive members")
        for item in tf.getmembers():
            name = Path(item.name).name
            require(item.type == tarfile.REGTYPE and item.mode == 0o755 and not item.pax_headers
                    and item.uid == item.gid == item.mtime == 0 and not item.linkname
                    and item.size == images[name]["bytes"], "wrong member metadata")
            raw = tf.extractfile(item).read()
            require(identity(raw) == images[name], "wrong tool contents")
            path = dest / name
            with path.open("xb") as out:
                out.write(raw)
            path.chmod(0o755)
            require(tool_identity(path) == images[name], "changed installed bytes")


def observe(dest, images, work):
    empty = work / "empty"
    empty.mkdir()
    env = dict(PATH=str(empty), HOME=str(work / "home"), LC_ALL="C")
    reports = {}
    for name, info in images.items():
        tool = dest / name
        result = subprocess.run([tool, "--version", "--format=json"], cwd=empty, env=env,
                                capture_output=True, check=True, timeout=20)
        expected = dict(name=name, profile="finite-v0", version=VERSION, qleisli_version=VERSION,
                        executable_sha256=info["sha256"])
        if name in ("qlifmt", "qlilint"):
            expected = dict(tool=expected)
        report = json.loads(result.stdout)
        require(not result.stderr and report == dict(command="version", format=name + ".result", outcome="ok",
                                                     diagnostics=[], version=2 if name == "qlirgo" else 1,
                                                     result=expected), f"inconsistent tool report for {name}")
        require(tool_identity(tool) == info, "changed executable")
        reports[name] = report
    return reports


def linkage(image, target):
    def out(*command):
        return subprocess.check_output([*command, image], text=True, env=dict(PATH="/usr/bin:/bin", LC_ALL="C"))

    if target.endswith("darwin"):
        names = sorted(s.strip().split(" (compatibility")[0] for s in out("/usr/bin/otool", "-L").splitlines()[1:])
        load = out("/usr/bin/otool", "-l")
        require(names == ["/usr/lib/libSystem.B.dylib", "/usr/lib/libiconv.2.dylib"]
                and "cmd LC_RPATH" not in load
                and re.findall(r"(?m)^\s*minos (\S+)$", load) == ["15.0"], "unexpected macOS linkage")
        return dict(needed=names, minimum_macos="15.0")
    dynamic = out("/usr/bin/readelf", "--wide", "--dynamic")
    names = sorted(re.findall(r"\(NEEDED\).*?\[([^\]]+)\]", dynamic))
    require("libc.so.6" in names and set(names) <= {"libc.so.6", "libgcc_s.so.1", "libm.so.6",
                                                    "libpthread.so.0", "ld-linux-x86-64.so.2", "libdl.so.2"}
            and "(RPATH)" not in dynamic and "(RUNPATH)" not in dynamic, "unexpected Linux linkage")
    return dict(needed=names, baseline="Ubuntu 24.04, glibc 2.39")


def measure(args, *, prepare_only=False):
    require(not any(k in {"GH_TOKEN", "GITHUB_TOKEN"} or (k.startswith("CARGO_") and k.endswith("_TOKEN"))
                    for k in os.environ),
            "run without repository or registry credentials")
    require(args.target == host_target(), "unexpected native target")
    work = args.work
    require(work.is_absolute() and work.resolve(strict=True) == work, "noncanonical work directory")
    require(work.stat().st_uid == os.getuid() != 0 and work.stat().st_mode & 0o077 == 0, "private work required")
    pin, raw, package = selection(args.product, args.companion, work / "support.zip")
    support = work / "support"
    linked, locks = capture_companion(args.companion, COMPANION, support, VERSION, package["Cargo.lock"].data)
    verify_locks(locks, pin["locks"])
    require(all(r["original_lock_sha256"] == r["linked_lock_sha256"] for r in locks.values()),
            "link changed a source lock")
    require(tomllib.loads(linked["Cargo.toml"].data.decode())["package"]["publish"] is False,
            "wrong source companion")
    root = work / "linked"
    extract_checked(package, support)
    extract_checked(linked, root)
    for folder in ("home", "tmp", "target"):
        (work / folder).mkdir(mode=0o700)
    if not args.offline:
        (work / "cargo").mkdir(mode=0o700)
    env = dict(HOME=str(work / "home"), TMPDIR=str(work / "tmp"), LC_ALL="C", CARGO_INCREMENTAL="0",
               CARGO_PROFILE_RELEASE_STRIP="none",
               CARGO_HOME=str(work / "cargo"), CARGO_TARGET_DIR=str(work / "target"),
               PATH=f"{args.rust_bin}:/usr/bin:/bin:/usr/sbin:/sbin", CARGO_BUILD_JOBS="3")
    if args.target.endswith("darwin"):
        env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
    rustc = subprocess.check_output(["rustc", "-vV"], env=env, text=True)
    cargo = subprocess.check_output(["cargo", "-V"], env=env, text=True).strip()
    require("release: 1.99.1" in rustc.splitlines() and f"host: {args.target}" in rustc.splitlines()
            and cargo.startswith("cargo 1.99.1 "), "wrong toolchain")
    if not args.offline:
        for path in WORKSPACES:
            subprocess.run(["cargo", "fetch", "--target", args.target, "--locked"],
                           cwd=root / path, env=env, check=True)
    env["CARGO_NET_OFFLINE"] = "true"
    graph = {path: resolution(root, support, path, args.target, env) for path in WORKSPACES}
    command = ["cargo", "build", "--frozen", "--release", "--bins"]
    subprocess.run(command, cwd=root, env=env, check=True)
    binaries = work / "target/release"
    archive = work / "source-tools.tar"
    tools, asset = pack(binaries, archive)
    reviewer_cmd = ["cargo", "build", "--frozen", "--release", "--example", "review_pair_trial"]
    subprocess.run(reviewer_cmd, cwd=root, env=env, check=True)
    reviewer = tool_identity(binaries / "examples/review_pair_trial")
    require(tools == {name: tool_identity(binaries / name) for name in TOOLS}, "stock tools changed")
    if prepare_only:
        # A separate trial host installs and invokes the stock images only after acquisition.
        verify_extracted_source(package, support)
        verify_extracted_source(linked, root)
        require((pin, raw, package) == selection(args.product, args.companion, work / "support.zip"),
                "inputs changed after preparing the trial")
        return dict(executables=tools, companion_asset=asset, reviewer=reviewer, locks=locks, graphs=graph,
                    target=args.target, rustc=rustc, cargo=cargo, support_crate=identity(raw),
                    command=command, reviewer_command=reviewer_cmd, strip=env["CARGO_PROFILE_RELEASE_STRIP"])
    dest = work / "relocated" / "bin"
    dest.parent.mkdir(mode=0o700)
    reconstruct(archive, tools, asset, dest)
    dependencies = {name: linkage(dest / name, args.target) for name in TOOLS}
    versions = observe(dest, tools, work)
    verify_extracted_source(package, support)
    verify_extracted_source(linked, root)
    require((pin, raw, package) == selection(args.product, args.companion, work / "support.zip"),
            "inputs changed after building")
    return dict(format="qleisli.v033-source-measurement", version=1, product_version=VERSION, target=args.target,
                source=PRODUCT, tree=TREE, companion=COMPANION, companion_tree=CTREE, locks=locks, graphs=graph,
                support_crate=identity(raw), support_zip=ZIP, support_run=49691061216, support_artifact=16951922914,
                rustc=rustc, cargo=cargo, command=command, reviewer_command=reviewer_cmd, executables=tools,
                strip=env["CARGO_PROFILE_RELEASE_STRIP"], direct_dependencies=dependencies, companion_asset=asset,
                reviewer=reviewer, versions=versions, authority="source-measurement-only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("product", "companion", "work", "rust-bin"):
        parser.add_argument("--" + field, type=lambda v: Path(v).resolve(strict=True), required=True)
    parser.add_argument("--target", required=True)
    parser.add_argument("--offline", action="store_true", help="test locally with a pre-filled Cargo cache")
    args = parser.parse_args()
    os.umask(0o077)
    record = measure(args)
    if not args.offline:
        system = platform.mac_ver()[0] if sys.platform == "darwin" else os.confstr("CS_GNU_LIBC_VERSION")
        require(system.startswith("15.") if sys.platform == "darwin" else
                system == "glibc 2.39" and platform.freedesktop_os_release()["VERSION_ID"] == "24.04",
                "wrong measurement baseline")
        env = {k: os.environ[k] for k in ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                                         "GITHUB_REF", "ImageVersion", "ImageOS", "BUILD_NUMBER")}
        require(env["BUILD_NUMBER"] in ("1", "2") and re.fullmatch(r"[a-f0-9]{40}", env["GITHUB_SHA"]),
                "unexpected build selection")
        record.update(context=env, os_version=system)
    record["local_offline_build"] = args.offline
    with (args.work / "measurement.json").open("x") as f:
        print(json.dumps(record, sort_keys=True, indent=2), file=f)
    print(args.target, "candidate source tools", record["companion_asset"])


if __name__ == "__main__":
    main()
