#!/usr/bin/env python3
"""Verify macOS link inputs and archive contributions for one exact executable.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import struct

from check_distribution import DistributionError, digest, require
from check_ratification_packet import PacketError, json_object

TARGETS = {"aarch64-apple-darwin": ("arm64", 0x0100000C),
           "x86_64-apple-darwin": ("x86_64", 0x01000007)}
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
OBJECT_ROW = re.compile(r"\[[ \t]*([0-9]+)\][ \t]+(.+)")
ARCHIVE_MEMBER = re.compile(r"(.+\.(?:a|rlib))\(([^()]+)\)")
SECTION_ROW = re.compile(r"0x[0-9a-fA-F]+[ \t]+0x[0-9a-fA-F]+[ \t]+\S+[ \t]+\S+")
SYMBOL_ROW = re.compile(r"(0x[0-9a-fA-F]+|<<dead>>)[ \t]+(0x[0-9a-fA-F]+)[ \t]+\[[ \t]*([0-9]+)\][ \t]+.+")


def absolute_path(path):
    return (type(path) is str and path.startswith("/") and not path.startswith("//")
            and path != "/" and PurePosixPath(path).as_posix() == path and ".." not in PurePosixPath(path).parts
            and "\\" not in path and all(char.isprintable() for char in path))


def valid_sha256(value):
    return type(value) is str and SHA256.fullmatch(value) is not None


def link_path(name, build_directory):
    require("\\" not in name and all(char.isprintable() for char in name), f"invalid link path: {name!r}")
    if name and not name.startswith("/") and build_directory is not None:
        name = str((Path(build_directory) / name).resolve())
    require(absolute_path(name), f"invalid link path: {name!r}")
    return name


def read_policy(raw, expected_sha256):
    require(digest(raw) == expected_sha256, "link-input policy digest differs from the trusted input")
    policy = json_object(raw, "macOS link-input policy")
    require(policy.keys() == {"format", "version", "target", "build_directory", "link_output", "image_sha256",
                              "map_sha256", "inputs"}
            and policy["format"] == "qleisli.macos-link-input-policy"
            and type(policy["version"]) is int and policy["version"] == 1, "unknown link-input policy format")
    require(type(policy["target"]) is str and policy["target"] in TARGETS, "unsupported macOS link target")
    require(absolute_path(policy["build_directory"]) and absolute_path(policy["link_output"]),
            "policy must name the link working directory and recorded output path")
    require(valid_sha256(policy["image_sha256"]) and valid_sha256(policy["map_sha256"]),
            "policy must bind the exact image and map digests")
    inputs = policy["inputs"]
    require(type(inputs) is dict and inputs
            and all(absolute_path(name) and valid_sha256(sha256) for name, sha256 in inputs.items()),
            "policy must list the exact absolute paths and digests of reviewed link inputs")
    return policy


def parse_link_map(rows, build_directory=None):
    output_line = next(rows, "")
    arch_line = next(rows, "")
    require(output_line.startswith("# Path: ") and arch_line.startswith("# Arch: "),
            "missing link map output or architecture")
    output = link_path(output_line.removeprefix("# Path: "), build_directory)
    require(next(rows, "") == "# Object files:", "missing link map object table")
    synthesized = OBJECT_ROW.fullmatch(next(rows, ""))
    require(synthesized is not None and synthesized.groups() == ("0", "linker synthesized"),
            "missing synthesized link objects")

    objects, inputs = [None], {}
    for row in rows:
        if row == "# Sections:":
            break
        match = OBJECT_ROW.fullmatch(row)
        require(match is not None and int(match[1]) == len(objects), "invalid or out-of-order link object index")
        archive = ARCHIVE_MEMBER.fullmatch(match[2])
        path, member = archive.groups() if archive else (match[2], None)
        path = link_path(path, build_directory)
        if member is None:
            require(PurePosixPath(path).suffix not in {".a", ".rlib"} and not re.search(r"\.(?:a|rlib)\(", path),
                    f"archive entry lacks a valid member: {path}")
        else:
            require(all(char.isprintable() for char in member) and "/" not in member,
                    f"unsupported archive member: {member!r}")
        objects.append((path, member))
        if path not in inputs:
            inputs[path] = dict(archive_members=set(), members_with_sized_symbols=set(),
                                sized_live_symbols=0, live_symbol_bytes=0)
        if member is not None:
            inputs[path]["archive_members"].add(member)

    require(inputs and next(rows, "").split() == ["#", "Address", "Size", "Segment", "Section"],
            "missing link map section table")
    for row in rows:
        if row == "# Symbols:":
            break
        require(SECTION_ROW.fullmatch(row), "invalid link map section row")
    require(next(rows, "").split() == ["#", "Address", "Size", "File", "Name"],
            "missing live link map symbol table")

    dead = False
    found_live = False
    for row in rows:
        if not row:
            row = next(rows, None)
            if row is None:
                break
            require(row == "# Dead Stripped Symbols:" and not dead,
                    "unexpected blank line in link map symbol table")
        if row == "# Dead Stripped Symbols:" and not dead:
            require(next(rows, "").split() == ["#", "Size", "File", "Name"], "missing dead symbol table header")
            dead = True
            continue
        match = SYMBOL_ROW.fullmatch(row)
        require(match is not None and (match[1] == "<<dead>>") == dead,
                "invalid link map symbol row")
        size, index = int(match[2], 16), int(match[3])
        require(index < len(objects), "link map symbol references an unknown object")
        if not dead and index and size:
            found_live = True
            path, member = objects[index]
            inputs[path]["sized_live_symbols"] += 1
            inputs[path]["live_symbol_bytes"] += size
            if member is not None:
                inputs[path]["members_with_sized_symbols"].add(member)
    require(found_live, "no retained object symbols in link map")
    for entry in inputs.values():
        entry["archive_members"] = sorted(entry["archive_members"])
        entry["members_with_sized_symbols"] = sorted(entry["members_with_sized_symbols"])
    return output, arch_line.removeprefix("# Arch: "), inputs


def read_map(path, expected, build_directory):
    checksum = hashlib.sha256()
    with path.open("rb") as stream:
        def lines():
            symbols = False
            for line in stream:
                checksum.update(line)
                line = line.rstrip(b"\r\n")
                if line == b"# Symbols:":
                    symbols = True
                # The linker prints arbitrary literal bytes in symbol names.
                # The audit uses their row's numeric fields and object index.
                yield line.decode("utf-8", "surrogateescape" if symbols else "strict")

        parsed = parse_link_map(lines(), build_directory)
    require(checksum.hexdigest() == expected, "link map differs from the reviewed digest")
    return parsed


def identity(path, expected):
    with path.open("rb") as stream:
        metadata = os.fstat(stream.fileno())
        require(stat.S_ISREG(metadata.st_mode), f"not a regular link file: {path}")
        prefix = stream.read(16)
        checksum = hashlib.sha256(prefix)
        for block in iter(lambda: stream.read(1 << 20), b""):
            checksum.update(block)
        actual = checksum.hexdigest()
    require(actual == expected, f"link file differs from the reviewed digest: {path}")
    return prefix, metadata.st_size


def audit(image, link_map, raw_policy, expected_policy_sha256):
    policy = read_policy(raw_policy, expected_policy_sha256)
    recorded_output, arch, records = read_map(link_map, policy["map_sha256"], policy["build_directory"])
    approved_arch, cpu_type = TARGETS[policy["target"]]
    require(recorded_output == policy["link_output"] and arch == approved_arch,
            "link map output or architecture differs from the reviewed link")
    header, size = identity(image, policy["image_sha256"])
    require(len(header) == 16, "incomplete linked Mach-O header")
    magic, cpu, _, kind = struct.unpack("<IIII", header)
    require(magic == 0xFEEDFACF and cpu == cpu_type and kind == 2, "expected the target-native Mach-O executable")
    unexpected = sorted(records.keys() - policy["inputs"].keys())
    require(not unexpected, f"unreviewed link inputs: {unexpected}")
    missing = sorted(policy["inputs"].keys() - records.keys())
    require(not missing, f"reviewed link inputs absent from this link: {missing}")
    for path, entry in records.items():
        expected = policy["inputs"][path]
        magic, input_size = identity(Path(path), expected)
        require(magic[:8] != b"!<thin>\n", f"link input archive has external members: {path}")
        entry.update(sha256=expected, size=input_size)
    return dict(format="qleisli.macos-link-input-audit", version=1, target=policy["target"],
                build_directory=policy["build_directory"], build_output=recorded_output,
                policy_sha256=expected_policy_sha256, map_sha256=policy["map_sha256"],
                image=dict(sha256=policy["image_sha256"], size=size), inputs=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", required=True, type=Path)
    parser.add_argument("--link-map", required=True, type=Path)
    parser.add_argument("--policy", required=True, type=Path)
    parser.add_argument("--policy-sha256", required=True)
    args = parser.parse_args()
    try:
        report = audit(args.image, args.link_map, args.policy.read_bytes(), args.policy_sha256)
    except (DistributionError, PacketError, OSError, ValueError) as error:
        parser.exit(1, f"macOS link-input audit failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
