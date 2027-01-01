#!/usr/bin/env python3
"""Distribution-sign the reviewed images and assemble a paired macOS product.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path, PurePosixPath
import platform
import plistlib
import re
import shutil
import stat
import subprocess
import tempfile
from xml.etree import ElementTree

from audit_macos_native import inspect, version_number
from check_macos_product_archive import verify_expanded
from check_qleisli_sources import file_digest
from check_ratification_packet import PacketError
from check_release_ready import SHA, require
from check_v032_wide_package import check as check_wide_phase
from rehearse_macos_pkg import CHECKER, CLI, GMP, INSTALLER_ENV, TARGETS, first_use, inventory, readback, run

# An unsigned probe must never enable another signing or installation profile.
SIGNING_VERSIONS = ("0.3.2", "0.3.3", "0.3.4")
DISTRIBUTION_VERSIONS = (*SIGNING_VERSIONS, "0.3.5", "0.3.6")


def require_team(team):
    require(re.fullmatch(r"[A-Z0-9]{10}", team), "expected a ten-character Apple team identifier")


def require_identity(identity, category, team):
    require_team(team)
    require(identity.startswith(f"Developer ID {category}: ") and identity.endswith(f" ({team})"),
            f"expected the full Developer ID {category} identity for the selected team")


def require_native_target(target):
    require(platform.system() == "Darwin" and platform.machine() == TARGETS[target],
            f"operation requires a native {TARGETS[target]} Mac")
    # An Intel process translated on Apple Silicon also reports x86_64.
    if target == "x86_64-apple-darwin":
        translated = subprocess.run(["/usr/sbin/sysctl", "-in", "sysctl.proc_translated"],
                                    capture_output=True, text=True, timeout=10)
        require(translated.returncode == 0 and translated.stdout.strip() in {"", "0"},
                "native Intel qualification requires an Intel Mac without Rosetta translation")


def checked_copy(source, expected, destination):
    require(SHA.fullmatch(expected), "expected a lowercase SHA-256")
    require(stat.S_ISREG(source.lstat().st_mode), f"expected a regular input file: {source}")
    shutil.copy2(source, destination)
    require(file_digest(destination) == expected, f"input SHA-256 differs from its reviewed digest: {source}")


def identity_of(path):
    return dict(sha256=file_digest(path), size=path.stat().st_size)


def combined_output(*command):
    reply = subprocess.run(command, env=INSTALLER_ENV, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=120)
    require(reply.returncode == 0, f"{command[0]} exited with status {reply.returncode}: {reply.stdout.strip()}")
    return reply.stdout


def verify_image(path, team, *, hardened):
    require_team(team)
    requirement = (
        '=anchor apple generic and certificate leaf[field.1.2.840.113635.100.6.1.13] exists'
        f' and certificate leaf[subject.OU] = "{team}"'
    )
    run("/usr/bin/codesign", "--verify", "--strict", "-R", requirement, path)
    metadata = combined_output("/usr/bin/codesign", "--display", "--verbose=4", path)
    require(re.search(r"(?m)^Timestamp=.+$", metadata) is not None,
            f"missing secure signing timestamp: {path.name}")
    if hardened:
        require(re.search(r"(?m)^CodeDirectory .*flags=[^\n]+\([^\n)]*\bruntime\b", metadata) is not None,
                f"missing hardened runtime: {path.name}")


def sign_image(path, identity, team, *, hardened, keychain=None):
    flags = ("--options", "runtime") if hardened else ()
    selection = ("--keychain", keychain) if keychain else ()
    run("/usr/bin/codesign", "--force", "--timestamp", "--sign", identity, *selection, *flags, path,
        env={**INSTALLER_ENV, "HOME": str(Path.home())}, timeout=180)
    verify_image(path, team, hardened=hardened)


def verify_installer(archive, team):
    require_team(team)
    report = run("/usr/sbin/pkgutil", "--check-signature", archive).decode()
    require("Status: signed by a developer certificate issued by Apple for distribution" in report
            and "Signed with a trusted timestamp on:" in report
            and re.search(rf"(?m)^\s*1\. Developer ID Installer: [^\n]+ \({team}\)\s*$", report),
            "package is missing a trusted, timestamped Developer ID Installer signature for the selected team")


def verify_gatekeeper(archive):
    require(run("/usr/sbin/spctl", "--status").strip() == b"assessments enabled",
            "Gatekeeper assessments must be enabled")
    report = combined_output("/usr/sbin/spctl", "--assess", "--type", "install", "--verbose=4", archive)
    require("source=Notarized Developer ID" in report.splitlines(),
            "Gatekeeper did not report Notarized Developer ID")


def component_metadata(component):
    metadata = ElementTree.parse(component / "PackageInfo").getroot()
    identifier, version, location = (metadata.get(key, "") for key in ("identifier", "version", "install-location"))
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9.-]+", identifier)
            and re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version),
            "expected a versioned package component identity")
    path = PurePosixPath(location)
    require(path.is_absolute() and path.anchor == "/" and len(path.parts) > 1
            and ".." not in path.parts and path.as_posix() == location,
            "expected a dedicated absolute installation prefix")
    return identifier, version, location


def checked_product(archive, target, minimum, team, expanded):
    verify_installer(archive, team)
    run("/usr/sbin/pkgutil", "--expand-full", archive, expanded)
    report = verify_expanded(expanded, target, minimum)
    component = expanded / report["component"]["name"]
    identifier, version, location = component_metadata(component)
    payload = readback(component, report["payload"], identifier, version, location)
    for name in (CLI, CHECKER):
        verify_image(payload / name, team, hardened=True)
    if GMP in report["payload"]:
        verify_image(payload / GMP, team, hardened=False)
    report["install_location"] = location
    return report, payload


def sign_prebuild_image(args):
    require_identity(args.application_identity, "Application", args.team)
    output = args.output.absolute()
    require(not os.path.lexists(output), f"signing output already exists: {output}")
    with tempfile.TemporaryDirectory(prefix=".qleisli-codesign-", dir=output.parent) as directory:
        image = Path(directory) / args.image.name
        checked_copy(args.image, args.sha256, image)
        kind = "DYLIB" if args.kind == "gmp" else "EXECUTE"
        deployment = inspect(image, args.target, kind)["deployment"]["minimum"]
        require(version_number(deployment) <= version_number(args.minimum_macos),
                f"image requires macOS {deployment}, above the selected floor")
        sign_image(image, args.application_identity, args.team, hardened=kind == "EXECUTE", keychain=args.keychain)
        os.link(image, output)
        return dict(input_sha256=args.sha256, target=args.target, minimum_macos=deployment,
                    team=args.team, image=identity_of(image))


def prepare(args, *, distribution_version=None):
    require_native_target(args.target)
    require_identity(args.application_identity, "Application", args.team)
    require_identity(args.installer_identity, "Installer", args.team)
    floor = version_number(args.minimum_macos)
    output = args.output.absolute()
    require(output.suffix == ".pkg" and not os.path.lexists(output), "choose a new signed .pkg output")
    with tempfile.TemporaryDirectory(prefix=".qleisli-signing-", dir=output.parent) as directory:
        root = Path(directory).resolve()
        component = root / "input.pkg"
        checked_copy(args.component, args.sha256, component)
        extracted = root / "input"
        run("/usr/sbin/pkgutil", "--expand-full", component, extracted)
        identifier, version, location = component_metadata(extracted)
        if distribution_version is None:
            require(version in SIGNING_VERSIONS, "unsupported signing product version")
        else:
            from macos_distribution import check_product
            require(version == distribution_version and version in DISTRIBUTION_VERSIONS,
                    "wrong distribution version")
            check_product(dict(component=dict(version=version, identifier=identifier), install_location=location,
                               minimum_macos=args.minimum_macos, target=args.target), args.target, version)
        original = inventory(extracted / "Payload")
        payload = readback(extracted, original, identifier, version, location)
        images = (CLI, CHECKER, GMP) if GMP in original else (CLI, CHECKER)
        for name in images:
            kind = "DYLIB" if name == GMP else "EXECUTE"
            minimum = inspect(payload / name, args.target, kind)["deployment"]["minimum"]
            require(version_number(minimum) <= floor,
                    f"{name} requires macOS {minimum}, above the selected floor")
        verify_image(payload / CHECKER, args.team, hardened=True)
        if GMP in original:
            verify_image(payload / GMP, args.team, hardened=False)
        sign_image(payload / CLI, args.application_identity, args.team, hardened=True, keychain=args.keychain)
        signed = inventory(payload)
        require({name: entry for name, entry in original.items() if name != CLI} ==
                {name: entry for name, entry in signed.items() if name != CLI},
                "signing the CLI changed another payload member")
        component = root / "qleisli-component.pkg"
        run("/usr/bin/pkgbuild", "--root", payload, "--identifier", identifier, "--version", version,
            "--install-location", location, "--ownership", "recommended", component)

        requirements = root / "product.plist"
        requirements.write_bytes(plistlib.dumps({"arch": [TARGETS[args.target]], "os": [args.minimum_macos]}))
        distribution = root / "Distribution.xml"
        run("/usr/bin/productbuild", "--synthesize", "--product", requirements, "--package", component, distribution)
        product = root / "signed.pkg"
        selection = ("--keychain", args.keychain) if args.keychain else ()
        run("/usr/bin/productbuild", "--distribution", distribution, "--package-path", root,
            "--sign", args.installer_identity, *selection, "--timestamp", product,
            env={**INSTALLER_ENV, "HOME": str(Path.home())}, timeout=180)
        report, readback_payload = checked_product(product, args.target, args.minimum_macos,
                                                  args.team, root / "signed")
        require(report["payload"] == signed and report["install_location"] == location,
                "signed product changed the staged payload or installation location")
        observations = first_use(readback_payload)
        wide = check_wide_phase(readback_payload, signed[CLI]["sha256"], signed[CHECKER]["sha256"],
                                version=version)
        require(inventory(readback_payload) == signed, "first use changed the signed payload")
        os.link(product, output)
        return dict(format="qleisli.signed-macos-product", version=1, input_sha256=args.sha256,
                    team=args.team, archive=identity_of(product), first_use=observations, wide_phase=wide, **report)


def add_route(parser):
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--minimum-macos", required=True)
    parser.add_argument("--team", required=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    checker = commands.add_parser("sign-image", help="sign the checker or bundled GMP before building the CLI")
    checker.add_argument("--image", required=True, type=Path)
    checker.add_argument("--kind", choices=("checker", "gmp"), default="checker")
    product = commands.add_parser("prepare", help="sign the paired CLI and build the signed product")
    product.add_argument("--component", required=True, type=Path)
    product.add_argument("--installer-identity", required=True)
    for command in (checker, product):
        add_route(command)
        command.add_argument("--application-identity", required=True)
        command.add_argument("--sha256", required=True)
        command.add_argument("--output", required=True, type=Path)
        command.add_argument("--keychain", type=Path)
    args = parser.parse_args()
    try:
        value = sign_prebuild_image(args) if args.command == "sign-image" else prepare(args)
    except (PacketError, OSError, ElementTree.ParseError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"macOS signing failed: {error}\n")
    print(json.dumps(value, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
