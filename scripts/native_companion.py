#!/usr/bin/env python3
"""Build a reproducible source companion for a native trial without executing the product.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import tarfile
import tomllib
from typing import NamedTuple

from check_distribution import clean_candidate, extract_checked, git, verify_extracted_source
from check_qleisli_sources import PIN
from check_qlirgo_support import TOOLS, WORKSPACES, capture_companion, support_pin, verify_locks, verify_resolution
from check_release_ready import COMMIT, require
from stage_qlirgo_support import GRAPH_VERSIONS, NAME, support_files, verify_package
from verify_v033_acquisition import GNU, TARGETS

ARCHIVE = "companion.archive"


class Pair(NamedTuple):
    version: str
    commit: str
    tree: str

    @property
    def support(self):
        return f"{NAME}-{self.version}.crate"


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def pin(data):
    return "sha256:" + sha256(data).hexdigest()


def identity(data):
    return dict(bytes=len(data), sha256=pin(data))


def native_host(target):
    require(target in TARGETS, "unsupported native target")
    if target == GNU:
        release = platform.freedesktop_os_release()
        require(platform.system() == "Linux" and platform.machine() == "x86_64"
                and release["ID"] == "ubuntu" and release["VERSION_ID"] == "24.04"
                and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39", "expected Ubuntu 24.04 x86-64")
        return dict(architecture=platform.machine(), os=release["PRETTY_NAME"], libc="2.39")
    from sign_macos_package import require_native_target
    require_native_target(target)
    require(platform.mac_ver()[0].startswith("15."), "expected native macOS 15")
    return dict(architecture=platform.machine(), os=platform.mac_ver()[0],
                build=subprocess.check_output(["/usr/bin/sw_vers", "-buildVersion"], text=True).strip())


def image(path):
    require(path.is_file() and not path.is_symlink() and os.access(path, os.X_OK)
            and 0 < path.stat().st_size <= 64 << 20, "invalid executable image")
    return path.read_bytes()


def pack(binaries, output):
    identities = {}
    with tarfile.open(output, mode="x:", format=tarfile.USTAR_FORMAT) as archive:
        for name in sorted(TOOLS):
            data = image(binaries / name)
            identities[name] = identity(data)
            item = tarfile.TarInfo("bin/" + name)
            item.size, item.mode = len(data), 0o755
            archive.addfile(item, io.BytesIO(data))
    require(len({record["sha256"] for record in identities.values()}) == len(TOOLS), "duplicate tool")
    return identities


def install(archive, expected, destination):
    require(identity(archive.read_bytes()) == expected["companion_asset"], "source archive changed")
    destination.mkdir(mode=0o700)
    with tarfile.open(archive, "r:") as source:
        require(source.getnames() == ["bin/" + name for name in sorted(TOOLS)], "wrong companion tools")
        for member in source.getmembers():
            name = Path(member.name).name
            require(member.type == tarfile.REGTYPE and member.mode == 0o755 and not member.linkname
                    and not member.pax_headers and member.uid == member.gid == member.mtime == 0,
                    "unexpected companion member")
            contents = source.extractfile(member).read()
            require(identity(contents) == expected["executables"][name], "changed companion executable")
            path = destination / name
            with path.open("xb") as output:
                output.write(contents)
            path.chmod(0o755)
            require(image(path) == contents, "installed image changed")


def resolve(workspace, package, target, env, product):
    info = json.loads(subprocess.check_output(["cargo", "metadata", "--frozen", "--format-version=1",
                                              "--filter-platform", target], cwd=workspace, env=env))
    verify_resolution(info, package, product)
    deps = sorted((row["name"], row["version"], row["source"]) for row in info["packages"])
    for name, version in (("rustix", "1.1.6"), ("libc", "0.2.191")):
        require([v for n, v, _ in deps if n == name] == [version], "unexpected Unix dependency")
    require(not any("gmp" in n.lower() or "mpfr" in n.lower() for n, _, _ in deps), "unexpected native library")
    return dict(packages=len(deps), sha256=pin(encode(deps)))


def build(work, product, companion, rust_bin, plan, pair, *, offline=False):
    require(pair.version in GRAPH_VERSIONS
            and all(type(value) is str and COMMIT.fullmatch(value) for value in (pair.commit, pair.tree)),
            "expected an exact reviewed companion version, commit and tree")
    target = plan["target"]
    native_host(target)
    require(clean_candidate(product) == dict(commit=plan["source"], tree=plan["tree"], clean=True)
            and clean_candidate(companion) == dict(commit=pair.commit, tree=pair.tree, clean=True),
            "unexpected source pair")
    reviewed = support_pin(git(product, "--no-replace-objects", "show", f"{plan['source']}:{PIN}"), pair.version)
    raw = (work / pair.support).read_bytes()
    require(reviewed["commit"] == pair.commit and pin(raw) == plan["support_sha256"], "unreviewed pair")
    sources, record = support_files(product, plan["source"])
    require(record["source_tree"] == plan["tree"] and record["product_version"] == pair.version, "wrong source")
    package = verify_package(raw, sources, pair.version)
    support, root = work / "support", work / "linked"
    linked, locks = capture_companion(companion, pair.commit, support, pair.version, package["Cargo.lock"].data)
    verify_locks(locks, reviewed["locks"])
    require(tomllib.loads(linked["Cargo.toml"].data.decode())["package"]["publish"] is False,
            "expected the unpublished source companion")
    extract_checked(package, support)
    extract_checked(linked, root)
    for name in ("build-home", "build-tmp", "target"):
        (work / name).mkdir(mode=0o700)
    if not offline:
        (work / "cargo").mkdir(mode=0o700)
    remap_root = "/qleisli-v" + pair.version.replace(".", "")
    env = dict(PATH=f"{rust_bin}:/usr/bin:/bin:/usr/sbin:/sbin", HOME=str(work / "build-home"),
               TMPDIR=str(work / "build-tmp"), LC_ALL="C", CARGO_TARGET_DIR=str(work / "target"),
               CARGO_HOME=str(work / "cargo"), CARGO_PROFILE_RELEASE_STRIP="none",
               CARGO_INCREMENTAL="0", CARGO_BUILD_JOBS="3",
               RUSTFLAGS=f"--remap-path-prefix={work}={remap_root}")
    if target != GNU:
        env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
    rustc = subprocess.check_output(["rustc", "-vV"], text=True, env=env)
    cargo = subprocess.check_output(["cargo", "-V"], text=True, env=env).strip()
    require("release: 1.99.1" in rustc.splitlines() and f"host: {target}" in rustc.splitlines()
            and cargo.startswith("cargo 1.99.1 "), "unexpected Rust toolchain")
    if not offline:
        for path in WORKSPACES:
            subprocess.run(["cargo", "fetch", "--locked", "--target", target],
                           cwd=root / path, env=env, check=True)
    env["CARGO_NET_OFFLINE"] = "true"
    graphs = {path: resolve(root / path, support, target, env, pair.version) for path in WORKSPACES}
    command = ["cargo", "build", "--frozen", "--release"]
    binaries = work / "target/release"
    subprocess.run([*command, "--bins"], cwd=root, env=env, check=True)
    tools = pack(binaries, work / ARCHIVE)
    subprocess.run([*command, "--example", "review_pair_trial"], cwd=root, env=env, check=True)
    reviewer = identity(image(binaries / "examples/review_pair_trial"))
    require(tools == {name: identity(image(binaries / name)) for name in TOOLS}, "source tools changed")
    verify_extracted_source(package, support)
    verify_extracted_source(linked, root)
    require((work / pair.support).read_bytes() == raw, "support archive changed")
    return dict(source=pair.commit, tree=pair.tree, upstream=plan["source"], target=target,
                rustc=rustc, cargo=cargo, locks=locks, graphs=graphs, executables=tools,
                support_crate=identity(raw), companion_asset=identity((work / ARCHIVE).read_bytes()),
                reviewer=reviewer, commands=[[*command, "--bins"], [*command, "--example", "review_pair_trial"]],
                strip=env["CARGO_PROFILE_RELEASE_STRIP"], remap_root=remap_root)
