#!/usr/bin/env python3
"""Build the binary-package notices from the exact locked Cargo archives.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import io
import os
from pathlib import Path
import re
import tarfile
import tomllib

from check_ratification_packet import read_file

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "release/RUST-NOTICES.txt"
PAYLOAD = "share/licenses/Rust/THIRD-PARTY.txt"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
HEADER = """Qleisli CLI third-party Rust notices

This inventory includes every registry dependency in Cargo.lock, including
target-specific and build dependencies. Each component lists its declared
license expression and the numbered texts from its original crate archive.
Identical texts appear once. The archive SHA-256 identifies the exact source.
"""


def packages(root):
    locked = tomllib.loads(read_file(root, "Cargo.lock").decode())
    rows = []
    for item in locked["package"]:
        if "source" not in item:
            if item["name"] not in {"qleisli", "qleisli-gmp", "qleisli-rinf-gmp"}:
                raise ValueError("review the new local dependency for binary notices")
            continue
        name, version = item["name"], item["version"]
        checksum = item.get("checksum", "")
        if (item["source"] != REGISTRY or not re.fullmatch(r"[a-zA-Z0-9_-]+", name)
                or not re.fullmatch(r"[a-zA-Z0-9_.+-]+", version)
                or not re.fullmatch(r"[0-9a-f]{64}", checksum)):
            raise ValueError(f"unsupported or unpinned crate {name}")
        rows.append((name, version, checksum))
    if not rows or len(rows) != len({row[:2] for row in rows}):
        raise ValueError("expected distinct locked registry dependencies")
    return sorted(rows)


def archive(cache, package, checksum):
    for path in sorted(cache.glob(f"*/{package}.crate")):
        if path.is_file() and path.stat().st_size <= 64 << 20:
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() == checksum:
                return data
    raise ValueError(f"missing verified {package}.crate. Run cargo fetch --locked")


def texts(data, package):
    # Never extract paths to disk or use mutable files from registry/src.
    found = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as stream:
        for member in stream:
            path = member.name.removeprefix(package + "/")
            if path != "Cargo.toml" and not re.match(
                    r"(?:unlicense|licen[sc]e|notice|copying|copyright|authors)(?:$|[-._])",
                    path.split("/")[-1], re.I):
                continue
            if (not member.name.startswith(package + "/") or not member.isfile()
                    or not 0 < member.size <= 1 << 20 or path in found
                    or any(ch in path for ch in "\n\r\0")):
                raise ValueError(f"unexpected notice entry in {package}")
            raw = stream.extractfile(member).read()
            if not raw.decode().strip():
                raise ValueError(f"empty notice in {package}")
            found[path] = raw
    metadata = tomllib.loads(found.pop("Cargo.toml").decode())["package"]
    if (f"{metadata['name']}-{metadata['version']}" != package or not metadata.get("license")
            or not any("license" in path.lower() for path in found)):
        raise ValueError(f"review the missing license material for {package}")
    return metadata["license"], sorted(found.items())


def index(root):
    return (HEADER + "\n" + "".join(f"{name} {version}  sha256 {checksum}\n"
                                     for name, version, checksum in packages(root))).encode()


def render(root=ROOT, cache=None):
    if cache is None:
        cache = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry/cache"
    result = bytearray(index(root))
    numbers = {}
    for name, version, checksum in packages(root):
        package = f"{name}-{version}"
        expression, files = texts(archive(cache, package, checksum), package)
        result.extend(f"\n{name} {version}  ({expression})\n".encode())
        for path, data in files:
            number = numbers.setdefault(data, len(numbers) + 1)
            result.extend(f"  {path}  [text {number}]\n".encode())
    for data, number in numbers.items():
        result.extend(f"\n===== Text {number} =====\n\n".encode())
        result.extend(data)
        if not data.endswith(b"\n"):
            result.extend(b"\n")
    return bytes(result)


def matches(root, data):
    # The package assembly checks the entire source against the verified
    # archives. Recheck both the lock inventory and bytes at payload readback.
    return data == read_file(root, SOURCE) and data.startswith(index(root) + b"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the reviewed notice file")
    args = parser.parse_args()
    expected = render()
    if args.write:
        (ROOT / SOURCE).write_bytes(expected)
    if not matches(ROOT, expected):
        raise SystemExit(f"stale {SOURCE}. Review python3 scripts/rust_notices.py --write")
    print(f"Verified {len(packages(ROOT))} locked Rust dependencies and {len(expected)} notice bytes.")


if __name__ == "__main__":
    main()
