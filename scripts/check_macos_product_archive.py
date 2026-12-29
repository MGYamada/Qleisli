#!/usr/bin/env python3
"""Check the architecture and deployment floor of a paired macOS product archive.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile
from xml.etree import ElementTree

import rust_notices
from audit_macos_native import inspect, version_number
from check_qleisli_sources import file_digest
from check_ratification_packet import PacketError
from check_release_ready import require
from rehearse_macos_pkg import CHECKER, CLI, GMP, TARGETS, inventory, run


def verify_expanded(expanded, target, minimum, *, inspect_image=inspect):
    floor = version_number(minimum)
    distribution = ElementTree.parse(expanded / "Distribution").getroot()
    require(distribution.tag == "installer-gui-script", "expected a macOS product Distribution")
    options = distribution.findall("options")
    architecture = TARGETS[target]
    require(len(options) == 1 and options[0].get("hostArchitectures") == architecture,
            f"Distribution must declare only {architecture} in hostArchitectures")
    volume_checks = distribution.findall("volume-check")
    require(len(volume_checks) == 1, "Distribution must declare one volume check")
    allowed = volume_checks[0].findall("allowed-os-versions")
    require(len(allowed) == 1 and len(allowed[0]) == 1 and allowed[0][0].tag == "os-version",
            "Distribution must declare one allowed macOS version range")
    declared = allowed[0][0].get("min")
    require(declared is not None and version_number(declared) == floor,
            f"Distribution minimum macOS {declared!r} differs from the reviewed minimum {minimum}")

    references = [ref for ref in distribution.findall("pkg-ref") if (ref.text or "").strip()]
    require(len(references) == 1, "expected one local component archive reference")
    reference = references[0]
    name = reference.text.strip().removeprefix("#")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*\.pkg", name), "invalid component archive name")
    component = expanded / name
    payload = component / "Payload"
    require(component.is_dir() and not component.is_symlink()
            and payload.is_dir() and not payload.is_symlink(), "missing or linked component payload")
    metadata = ElementTree.parse(component / "PackageInfo").getroot()
    identifier = reference.get("id")
    version = reference.get("version")
    require(metadata.tag == "pkg-info" and identifier and version
            and metadata.get("identifier") == identifier and metadata.get("version") == version,
            "component identity differs from the Distribution pkg-ref")

    files = inventory(payload)
    require(files.get(rust_notices.PAYLOAD, {}).get("mode") == "100644"
            and rust_notices.matches(rust_notices.ROOT, (payload / rust_notices.PAYLOAD).read_bytes()),
            "missing or changed Rust dependency notices")
    for path in (CLI, CHECKER):
        entry = files.get(path, {})
        require("sha256" in entry and int(entry["mode"], 8) & 0o111,
                f"missing executable in component payload: {path}")
    images = (CLI, CHECKER, GMP) if GMP in files else (CLI, CHECKER)
    image_minima = {}
    for path in images:
        kind = "DYLIB" if path == GMP else "EXECUTE"
        image_minimum = inspect_image(payload / path, target, kind)["deployment"]["minimum"]
        require(version_number(image_minimum) <= floor,
                f"{path} declares minimum macOS {image_minimum}, above the product minimum {declared}")
        image_minima[path] = image_minimum
    return dict(target=target, host_architecture=architecture, minimum_macos=declared,
                component=dict(name=name, identifier=identifier, version=version),
                image_minima=image_minima, payload=files)


def check_archive(archive, expected_sha256, target, minimum):
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha256), "expected a lowercase archive SHA-256")
    require(stat.S_ISREG(archive.lstat().st_mode), "expected a regular product archive file")
    with tempfile.TemporaryDirectory(prefix="qleisli-macos-product-") as directory:
        root = Path(directory)
        snapshot = root / "product.pkg"
        shutil.copyfile(archive, snapshot)
        require(file_digest(snapshot) == expected_sha256, "product archive SHA-256 differs from the expected digest")
        expanded = root / "expanded"
        run("/usr/sbin/pkgutil", "--expand-full", snapshot, expanded)
        report = verify_expanded(expanded, target, minimum)
        return dict(archive=dict(sha256=expected_sha256, size=snapshot.stat().st_size), **report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--minimum-macos", required=True)
    args = parser.parse_args()
    try:
        report = check_archive(args.archive, args.archive_sha256, args.target, args.minimum_macos)
    except (PacketError, ElementTree.ParseError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"macOS product archive check failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
