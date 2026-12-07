#!/usr/bin/env python3
"""Audit the declared Mach-O image dependencies of an installed Qleisli payload.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile

from check_distribution import DistributionError, digest, require
from check_ratification_packet import PacketError, json_object

EXECUTABLES = ("bin/qleisli", "bin/qleisli-kernel")
GMP = "lib/libgmp.10.dylib"
GMP_INSTALL_NAME = "@rpath/libgmp.10.dylib"
GMP_DIRECT_NAME = "@loader_path/../" + GMP
PACKAGE_RUNPATH = "@loader_path/../lib"
DYLD = "/usr/lib/dyld"
TARGETS = {"aarch64-apple-darwin": "ARM64", "x86_64-apple-darwin": "X86_64"}
OS_ROOTS = ("/usr/lib/", "/System/Library/Frameworks/", "/System/Library/PrivateFrameworks/")
DYLIB_COMMANDS = {"LC_LOAD_DYLIB", "LC_LOAD_WEAK_DYLIB", "LC_REEXPORT_DYLIB", "LC_LOAD_UPWARD_DYLIB"}
INFORMATION_COMMANDS = {
    "LC_SEGMENT_64", "LC_SYMTAB", "LC_DYSYMTAB", "LC_UUID", "LC_SOURCE_VERSION", "LC_MAIN",
    "LC_FUNCTION_STARTS", "LC_DATA_IN_CODE", "LC_CODE_SIGNATURE", "LC_DYLD_INFO", "LC_DYLD_INFO_ONLY",
    "LC_DYLD_CHAINED_FIXUPS", "LC_DYLD_EXPORTS_TRIE", "LC_LINKER_OPTIMIZATION_HINT",
    "LC_SEGMENT_SPLIT_INFO", "LC_DYLIB_CODE_SIGN_DRS", "LC_LINKER_OPTION", "LC_NOTE",
    "LC_ATOM_INFO", "LC_FUNCTION_VARIANTS", "LC_FUNCTION_VARIANT_FIXUPS",
}
MACHO_MAGICS = {
    bytes.fromhex(magic) for magic in ("feedface", "cefaedfe", "feedfacf", "cffaedfe", "cafebabe",
                                      "bebafeca", "cafebabf", "bfbafeca")
}


def version_number(text):
    require(type(text) is str and re.fullmatch(r"[0-9]{1,5}(?:\.[0-9]{1,5}){1,2}", text),
            f"invalid dotted version: {text!r}")
    values = [int(part) for part in text.split(".")]
    return tuple(values + [0] * (3 - len(values)))


def os_name(name):
    return (type(name) is str and name.startswith(OS_ROOTS)
            and PurePosixPath(name).as_posix() == name and ".." not in PurePosixPath(name).parts
            and not PurePosixPath(name).name.casefold().startswith("libgmp")
            and "\\" not in name and all(char.isprintable() for char in name))


def read_policy(raw, expected_sha256):
    actual = digest(raw)
    require(actual == expected_sha256, "macOS baseline policy digest differs from the trusted input")
    policy = json_object(raw, "macOS native baseline")
    require(policy.keys() == {"format", "version", "target", "minimum_macos", "os_libraries", "gmp"}
            and policy["format"] == "qleisli.macos-native-baseline"
            and type(policy["version"]) is int and policy["version"] == 1,
            "unknown macOS native baseline format")
    require(type(policy["target"]) is str and policy["target"] in TARGETS, "unsupported macOS target")
    version_number(policy["minimum_macos"])
    libraries = policy["os_libraries"]
    require(type(libraries) is list and all(os_name(name) for name in libraries)
            and len(set(libraries)) == len(libraries) and DYLD in libraries,
            "require exact canonical OS install names, including the system dyld")
    gmp = policy["gmp"]
    require(gmp is None or (type(gmp) is dict and gmp.keys() == {"path", "sha256"} and gmp["path"] == GMP
                            and type(gmp["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", gmp["sha256"])),
            "bundled GMP must identify the exact package path and digest")
    return policy


def inventory(root):
    require(root.is_dir(), "installed payload directory does not exist")
    files, images = {}, set()
    for path in sorted(root.rglob("*")):
        name = path.relative_to(root).as_posix()
        before = path.lstat()
        if stat.S_ISDIR(before.st_mode):
            continue
        require(stat.S_ISREG(before.st_mode), f"non-regular payload file: {name}")
        mode = stat.S_IMODE(before.st_mode)
        require(mode & 0o7000 == 0, f"unexpected special file mode: {name}")
        with path.open("rb") as file:
            magic = file.read(4)
            file.seek(0)
            sha256 = hashlib.file_digest(file, "sha256").hexdigest()
        after = path.lstat()
        require((before.st_ino, before.st_dev, before.st_size, before.st_mtime_ns, before.st_mode) ==
                (after.st_ino, after.st_dev, after.st_size, after.st_mtime_ns, after.st_mode),
                f"payload file changed while hashing: {name}")
        files[name] = dict(sha256=sha256, size=before.st_size, mode=mode)
        if magic in MACHO_MAGICS or magic == b"\x7fELF" or magic[:2] == b"MZ" or mode & 0o111:
            images.add(name)
    return files, images


def field(block, name, pattern):
    values = re.findall(rf"^[ \t]*{name}[ \t]+({pattern})[ \t]*$", block, re.M)
    require(len(values) == 1, f"missing or ambiguous Mach-O load field: {name}")
    return values[0]


def load_path(block, name):
    value = field(block, name, r"[^\r\n]+ \(offset [0-9]+\)")
    return value.rsplit(" (offset ", 1)[0]


def dylib(block):
    current = field(block, "current version", r"[0-9.]+")
    compatibility = field(block, "compatibility version", r"[0-9.]+")
    version_number(current)
    version_number(compatibility)
    return dict(install_name=load_path(block, "name"), current_version=current, compatibility_version=compatibility)


def parse_image(header, loads, target, kind):
    rows = header.splitlines()
    require(len(rows) == 4 and rows[1] == "Mach header", "expected one thin Mach-O image")
    values = rows[3].split()
    require(len(values) >= 7 and values[:3] == ["MH_MAGIC_64", TARGETS[target], "ALL"]
            and values[4] == kind and values[5].isdigit(), "Mach-O architecture or image type differs from the route")
    sections = re.split(r"^Load command ([0-9]+)[ \t]*$", loads, flags=re.M)
    require(len(sections) == 1 + 2 * int(values[5]), "incomplete or multiple Mach-O load command tables")
    dependencies, rpaths, identifiers, loaders, deployments = [], [], [], [], []
    for index, (number, block) in enumerate(zip(sections[1::2], sections[2::2])):
        require(number == str(index), "out-of-order Mach-O load command")
        command = field(block, "cmd", r"LC_[A-Z0-9_]+")
        if command in DYLIB_COMMANDS:
            dependencies.append(dict(command=command, **dylib(block)))
        elif command == "LC_RPATH":
            rpaths.append(load_path(block, "path"))
        elif command == "LC_ID_DYLIB":
            identifiers.append(dylib(block))
        elif command == "LC_LOAD_DYLINKER":
            loaders.append(load_path(block, "name"))
        elif command in {"LC_BUILD_VERSION", "LC_VERSION_MIN_MACOSX"}:
            if command == "LC_BUILD_VERSION":
                require(field(block, "platform", r"[A-Za-z0-9]+") in {"1", "MACOS", "macos"},
                        "Mach-O deployment platform is not macOS")
            key = "minos" if command == "LC_BUILD_VERSION" else "version"
            minimum = field(block, key, r"[0-9.]+")
            sdk = field(block, "sdk", r"[0-9.]+")
            version_number(sdk)
            version_number(minimum)
            deployments.append(dict(minimum=minimum, sdk=sdk))
        else:
            require(command in INFORMATION_COMMANDS, f"unsupported Mach-O load command: {command}")
    require(len(deployments) == 1, "expected exactly one macOS deployment target")
    require(len({edge["install_name"] for edge in dependencies}) == len(dependencies), "duplicate dylib install name")
    if kind == "EXECUTE":
        require(loaders == [DYLD] and not identifiers, "expected the system dyld and no dylib ID for the executable")
        dependencies.append(dict(command="LC_LOAD_DYLINKER", install_name=DYLD))
    else:
        require(not loaders and len(identifiers) == 1 and identifiers[0]["install_name"] == GMP_INSTALL_NAME,
                "unexpected bundled GMP install name or loader")
    return dict(deployment=deployments[0], rpaths=rpaths, dependencies=dependencies,
                dylib=identifiers[0] if identifiers else None)


def inspect(path, target, kind):
    def otool(option):
        return subprocess.check_output(["/usr/bin/otool", "-arch", "all", option, str(path)],
                                       env={"PATH": os.defpath, "LC_ALL": "C"}, timeout=30, text=True,
                                       stderr=subprocess.PIPE)

    return parse_image(otool("-hv"), otool("-l"), target, kind)


def resolved_edges(name, image, policy):
    allowed_rpaths = ([], [PACKAGE_RUNPATH]) if name in EXECUTABLES and policy["gmp"] else ([],)
    require(image["rpaths"] in allowed_rpaths, f"{name}: run path is outside the approved package layout")
    require(version_number(image["deployment"]["minimum"]) <= version_number(policy["minimum_macos"]),
            f"{name}: image requires macOS newer than the declared baseline")
    edges = []
    for dependency in image["dependencies"]:
        install_name = dependency["install_name"]
        if install_name in policy["os_libraries"]:
            edges.append(dict(dependency, location="os-baseline", resolved=install_name))
        else:
            direct = install_name == GMP_DIRECT_NAME
            runpath = install_name == GMP_INSTALL_NAME and image["rpaths"] == [PACKAGE_RUNPATH]
            require(policy["gmp"] is not None and name in EXECUTABLES and (direct or runpath)
                    and dependency["command"] == "LC_LOAD_DYLIB",
                    f"{name}: unapproved or unresolved native dependency: {install_name}")
            edges.append(dict(dependency, location="payload", resolved=GMP))
    return edges


def audit(root, raw_policy, expected_sha256, *, inspect_image=inspect):
    policy = read_policy(raw_policy, expected_sha256)
    files, images = inventory(root)
    expected_images = set(EXECUTABLES) | ({GMP} if policy["gmp"] else set())
    require(images == expected_images,
            f"native image inventory differs: missing={sorted(expected_images - images)}, extra={sorted(images - expected_images)}")
    require(all(files[name]["mode"] & 0o111 for name in EXECUTABLES), "payload executables lack execute permission")
    if policy["gmp"]:
        require(files[GMP]["sha256"] == policy["gmp"]["sha256"], "bundled GMP digest differs from the trusted input")
    graph = {}
    with tempfile.TemporaryDirectory(prefix="qleisli-macho-audit-") as snapshot:
        for name in sorted(images):
            image = Path(snapshot) / Path(name).name
            with (root / name).open("rb") as source, image.open("xb") as captured:
                shutil.copyfileobj(source, captured)
            with image.open("rb") as captured:
                require(hashlib.file_digest(captured, "sha256").hexdigest() == files[name]["sha256"],
                        f"native image changed before inspection: {name}")
            metadata = inspect_image(image, policy["target"], "EXECUTE" if name in EXECUTABLES else "DYLIB")
            graph[name] = dict(metadata, dependencies=resolved_edges(name, metadata, policy))
    reaches_gmp = {name: any(edge["location"] == "payload" for edge in graph[name]["dependencies"])
                   for name in EXECUTABLES}
    if policy["gmp"]:
        require(any(reaches_gmp.values()), "bundled GMP is not in either executable's declared graph")
        provided = version_number(graph[GMP]["dylib"]["current_version"])
        for name in EXECUTABLES:
            for edge in graph[name]["dependencies"]:
                if edge["location"] == "payload":
                    require(version_number(edge["compatibility_version"]) <= provided,
                            f"{name}: bundled GMP is older than the required dylib ABI")
    require((files, images) == inventory(root), "installed payload changed during native inspection")
    return dict(format="qleisli.macos-static-native-audit", version=1, target=policy["target"],
                minimum_macos=policy["minimum_macos"], baseline_sha256=expected_sha256,
                payload_inventory_sha256=digest(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()),
                files=files, images=graph, linked_bundled_gmp=reaches_gmp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payload", required=True, type=Path)
    parser.add_argument("--policy", required=True, type=Path)
    parser.add_argument("--policy-sha256", required=True)
    args = parser.parse_args()
    try:
        report = audit(args.payload.resolve(strict=True), args.policy.read_bytes(), args.policy_sha256)
    except (DistributionError, PacketError, OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"macOS native audit failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
