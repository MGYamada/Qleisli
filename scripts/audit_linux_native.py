#!/usr/bin/env python3
"""Check the installed Linux x86_64 startup closure of a trusted release build.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import stat
import subprocess

from check_distribution import DistributionError, digest, require
from check_ratification_packet import PacketError, json_object

TARGET = "x86_64-unknown-linux-gnu"
EXECUTABLES = ("bin/qleisli", "bin/qleisli-kernel")
GMP_NAME = "libgmp.so.10"
GMP_PATH = "lib/" + GMP_NAME
LOADER_NAME = "ld-linux-x86-64.so.2"
RUNPATH = "$ORIGIN/../lib"
SYSTEM_ROOTS = ("/lib/", "/lib64/", "/usr/lib/", "/usr/lib64/")
SONAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.+-]*\Z")
SHA256 = re.compile(r"[a-f0-9]{64}\Z")
FORBIDDEN_TAGS = {"RPATH", "AUDIT", "DEPAUDIT", "AUXILIARY", "FILTER"}
ELF_MAGIC = b"\x7fELF"
OTHER_IMAGE_MAGIC = {bytes.fromhex(value) for value in (
    "feedface", "cefaedfe", "feedfacf", "cffaedfe", "cafebabe", "bebafeca", "cafebabf", "bfbafeca",
)}


def system_path(value):
    return (type(value) is str and value.startswith(SYSTEM_ROOTS)
            and PurePosixPath(value).as_posix() == value and ".." not in PurePosixPath(value).parts
            and "\\" not in value and all(character.isprintable() for character in value))


def sha256(value):
    return type(value) is str and SHA256.fullmatch(value) is not None


def read_policy(raw, expected_digest):
    require(digest(raw) == expected_digest, "Linux baseline policy digest differs from the trusted input")
    policy = json_object(raw, "Linux native baseline")
    require(policy.keys() == {"format", "version", "target", "interpreter", "os_libraries", "gmp"}
            and policy["format"] == "qleisli.linux-native-baseline"
            and type(policy["version"]) is int and policy["version"] == 1 and policy["target"] == TARGET,
            "unknown Linux native baseline format or target")
    require(system_path(policy["interpreter"]) and PurePosixPath(policy["interpreter"]).name == LOADER_NAME,
            "require the reviewed system ELF interpreter path")
    libraries = policy["os_libraries"]
    require(type(libraries) is dict and LOADER_NAME in libraries, "missing system loader identity")
    for name, entry in libraries.items():
        require(SONAME.fullmatch(name) and not name.lower().startswith("libgmp")
                and type(entry) is dict and entry.keys() == {"path", "sha256"}
                and system_path(entry["path"]) and sha256(entry["sha256"])
                and not PurePosixPath(entry["path"]).name.lower().startswith("libgmp"),
                f"invalid OS library identity: {name}")
    gmp = policy["gmp"]
    require(gmp is None or (type(gmp) is dict and gmp.keys() == {"path", "sha256"}
                            and gmp["path"] == GMP_PATH and sha256(gmp["sha256"])),
            "bundled GMP must identify the exact package path and digest")
    return policy


def file_record(path):
    before = path.lstat()
    mode = stat.S_IMODE(before.st_mode)
    require(stat.S_ISREG(before.st_mode) and mode & 0o7000 == 0,
            f"expected a regular file with an ordinary mode: {path}")
    with path.open("rb") as stream:
        magic = stream.read(4)
        stream.seek(0)
        checksum = hashlib.file_digest(stream, "sha256").hexdigest()
    after = path.lstat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode)
            == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode),
            f"file changed while hashing: {path}")
    return dict(sha256=checksum, size=before.st_size, mode=mode), magic


def inventory(root):
    require(root.is_dir(), "missing installed payload")
    files, images = {}, set()
    for path in sorted(root.rglob("*")):
        if stat.S_ISDIR(path.lstat().st_mode):
            continue
        name = path.relative_to(root).as_posix()
        row, magic = file_record(path)
        files[name] = row
        if magic == ELF_MAGIC or magic in OTHER_IMAGE_MAGIC or magic.startswith(b"MZ") or row["mode"] & 0o111:
            images.add(name)
    return files, images


def run(*command, cwd, trace_loader=False):
    env = {"PATH": os.defpath, "LC_ALL": "C"}
    if trace_loader:
        # Older glibc needs the trace option to initialize whether the
        # executable itself appears in the loader's dependency listing.
        env["LD_TRACE_LOADED_OBJECTS"] = "1"
    result = subprocess.run(command, cwd=cwd, env=env,
                            capture_output=True, text=True, timeout=30, check=False)
    require(result.returncode == 0 and not result.stderr,
            f"{Path(command[0]).name} failed or reported a diagnostic: {result.stderr.strip()}")
    return result.stdout


def parse_elf(text):
    headers = {}
    for field in ("Class", "Data", "Machine", "Type"):
        values = re.findall(rf"^[ \t]*{field}:[ \t]+([^\n]+)$", text, re.M)
        require(len(values) == 1, f"missing or ambiguous ELF header field: {field}")
        headers[field] = values[0].strip()
    require(headers["Class"] == "ELF64" and headers["Data"].endswith("little endian")
            and headers["Machine"] in {"Advanced Micro Devices X86-64", "EM_X86_64"},
            "expected a little-endian x86_64 ELF image")
    fields = {name: [] for name in ("NEEDED", "RUNPATH", "SONAME")}
    for tag, info in re.findall(r"^[ \t]*0x[0-9a-fA-F]+[ \t]+\(([^)]+)\)[ \t]*(.*)$", text, re.M):
        require(tag not in FORBIDDEN_TAGS, f"unsupported ELF dynamic tag: {tag}")
        if tag in fields:
            value = re.search(r"\[([^\[\]]+)\][ \t]*$", info)
            require(value is not None, f"cannot read ELF {tag}")
            fields[tag].append(value[1])
    needed = fields["NEEDED"]
    require(len(needed) == len(set(needed)) and all(SONAME.fullmatch(name) for name in needed),
            "expected unique dependency names without paths")
    return dict(kind=headers["Type"].split()[0], needed=needed, runpath=fields["RUNPATH"],
                soname=fields["SONAME"], interpreter=re.findall(r"\[Requesting program interpreter: ([^\]\r\n]+)\]", text))


def declared_image(readelf, root, name, policy):
    image = parse_elf(run(readelf, "--wide", "--file-header", "--program-headers", "--dynamic", root / name, cwd=root))
    has_gmp = GMP_NAME in image["needed"]
    if name in EXECUTABLES:
        require(image["kind"] in {"DYN", "EXEC"} and image["interpreter"] == [policy["interpreter"]]
                and not image["soname"], f"{name}: expected a GNU executable with the declared interpreter")
        require(has_gmp == (policy["gmp"] is not None), f"{name}: dynamic GMP does not match the declared layout")
        require(image["runpath"] == ([RUNPATH] if has_gmp else []), f"{name}: unexpected ELF RUNPATH")
    else:
        require(image["kind"] == "DYN" and not image["interpreter"] and image["soname"] == [GMP_NAME]
                and not image["runpath"] and not has_gmp, "bundled GMP has an unexpected ELF identity")
    for needed in image["needed"]:
        require(needed in policy["os_libraries"] or (needed == GMP_NAME and has_gmp),
                f"{name}: dependency is outside the reviewed baseline: {needed}")
    return image


def parse_startup(text):
    paths = {}
    seen_vdso = False
    for row in text.splitlines():
        match = re.fullmatch(r"\s*(?:(\S.*?)\s+)?\(0x[0-9a-fA-F]+\)\s*", row)
        require(match is not None, f"cannot read dynamic loader entry: {row!r}")
        value = match[1]
        # glibc can list the kernel-supplied virtual object without a name.
        if value in (None, "linux-vdso.so.1"):
            require(not seen_vdso, f"multiple virtual dynamic loader entries: {text!r}")
            seen_vdso = True
            continue
        name, separator, path = value.partition(" => ")
        if not separator:
            path, name = name, PurePosixPath(name).name
        require(SONAME.fullmatch(name) and Path(path).is_absolute() and name not in paths,
                f"invalid resolved loader entry: {row!r}")
        paths[name] = Path(path)
    return paths


def bound_os_file(name, path, libraries):
    require(name in libraries, f"loader resolved a library outside the reviewed OS baseline: {name}")
    identity = libraries[name]
    resolved = path.resolve(strict=True)
    require(str(resolved) == identity["path"], f"{name}: loader selected a different OS library path: {resolved}")
    record, magic = file_record(resolved)
    require(magic == ELF_MAGIC and record["sha256"] == identity["sha256"],
            f"{name}: resolved OS library bytes differ from the reviewed baseline")
    return dict(location="os-baseline", path=str(resolved), sha256=record["sha256"])


def audit(root, raw_policy, expected_digest, *, readelf="readelf"):
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "run on the native Linux x86_64 baseline")
    policy = read_policy(raw_policy, expected_digest)
    root = root.absolute()
    require(not root.is_symlink(), "installed payload root must not be a symlink")
    root = root.resolve(strict=True)
    files, images = inventory(root)
    expected_images = set(EXECUTABLES) | ({GMP_PATH} if policy["gmp"] else set())
    require(images == expected_images,
            f"native image inventory differs: missing={sorted(expected_images - images)}, extra={sorted(images - expected_images)}")
    require(all(files[name]["mode"] & 0o111 for name in EXECUTABLES), "payload executables lack execute permission")
    if policy["gmp"]:
        require(files[GMP_PATH]["sha256"] == policy["gmp"]["sha256"], "bundled GMP digest differs from the trusted input")
    inspector = shutil.which(readelf)
    require(inspector is not None, "readelf is unavailable")
    declared = {name: declared_image(inspector, root, name, policy) for name in sorted(images)}

    loader = Path(policy["interpreter"])
    libraries = policy["os_libraries"]
    bound_os_file(LOADER_NAME, loader, libraries)
    startup = {}
    for name in EXECUTABLES:
        paths = parse_startup(run(loader, "--list", root / name, cwd=root, trace_loader=True))
        required = {LOADER_NAME, *declared[name]["needed"]}
        require(required <= paths.keys(), f"{name}: dynamic loader omitted a declared dependency")
        if policy["gmp"]:
            require(set(declared[GMP_PATH]["needed"]) <= paths.keys(), f"{name}: loader omitted a GMP dependency")
        resolved = {}
        for soname, path in paths.items():
            if soname == GMP_NAME and policy["gmp"]:
                require(path.resolve(strict=True) == root / GMP_PATH, f"{name}: loader selected GMP outside the payload")
                resolved[soname] = dict(location="payload", path=GMP_PATH, sha256=files[GMP_PATH]["sha256"])
            else:
                resolved[soname] = bound_os_file(soname, path, libraries)
        startup[name] = resolved
    require((files, images) == inventory(root), "installed payload changed during the Linux native audit")
    return dict(format="qleisli.linux-startup-native-audit", version=1, target=TARGET,
                baseline_sha256=expected_digest, interpreter=policy["interpreter"],
                payload_inventory_sha256=digest(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()),
                files=files, declared_images=declared, startup=startup)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payload", required=True, type=Path)
    parser.add_argument("--policy", required=True, type=Path)
    parser.add_argument("--policy-sha256", required=True)
    parser.add_argument("--readelf", default="readelf")
    args = parser.parse_args()
    try:
        report = audit(args.payload, args.policy.read_bytes(), args.policy_sha256, readelf=args.readelf)
    except (DistributionError, PacketError, OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Linux native audit failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
