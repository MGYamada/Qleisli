#!/usr/bin/env python3
"""Submit a signed macOS product, resume notarization and verify a native install.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import plistlib
import socket
import subprocess
import sys
import tempfile
from uuid import UUID
from xml.etree import ElementTree

from check_paired_checker import smoke as check_checker_selection
from check_ratification_packet import PacketError, json_object
from check_release_ready import require
from check_v032_wide_package import check as check_wide_phase
from legacy_kernel import LegacyError, load_pins
from rehearse_macos_pkg import CHECKER, CLI, REHEARSAL_ROOT, first_use, inventory, rehearsal_component, run
from macos_distribution import PREFIX, check_product
from sign_macos_package import (
    DISTRIBUTION_VERSIONS, SIGNING_VERSIONS, add_route, checked_copy, checked_product, identity_of,
    require_native_target, verify_gatekeeper,
)

FORMAT = "qleisli.macos-notary-submission"
OFFLINE_PROFILE = "(version 1) (allow default) (deny network*)"
LOOPBACK_PROBE = """
import errno
import socket
import sys

try:
    with socket.create_connection(("127.0.0.1", int(sys.argv[1])), timeout=5):
        sys.exit("sandboxed TCP connection unexpectedly succeeded")
except OSError as error:
    if error.errno not in {errno.EACCES, errno.EPERM}:
        raise
    print("denied")
"""


def route(args):
    return dict(target=args.target, minimum_macos=args.minimum_macos, team=args.team)


def write_record(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def submission_id(value):
    require(isinstance(value, str) and str(UUID(value)) == value, "invalid Apple submission ID")
    return value


def load_submission(path, expected_route, archive):
    record = json_object(path.read_bytes(), "macOS notarization submission")
    require(record.get("format") == FORMAT and type(record.get("version")) is int and record["version"] == 1
            and record.get("route") == expected_route and record.get("archive") == archive,
            "notarization record identifies a different signed archive or route")
    require(record.get("status") == "submitted",
            "submission is unresolved; check Apple history before attempting another upload")
    return submission_id(record.get("id"))


def notary_identity_args(args):
    keychain = getattr(args, "keychain", None)
    selection = ("--keychain", keychain) if keychain else ()
    return ("--keychain-profile", args.notary_profile, *selection)


def submit(args):
    # Reserve the receipt before contacting Apple. A network failure can be
    # ambiguous, so an existing pending receipt never triggers another upload.
    record_path = args.submission.absolute()
    require(not os.path.lexists(record_path), f"submission receipt already exists: {record_path}")
    with tempfile.TemporaryDirectory(prefix=".qleisli-notary-", dir=record_path.parent) as directory:
        root = Path(directory).resolve()
        archive = root / args.archive.name
        checked_copy(args.archive, args.sha256, archive)
        checked_product(archive, args.target, args.minimum_macos, args.team, root / "expanded")
        record = dict(format=FORMAT, version=1, route=route(args), archive=identity_of(archive), status="pending")
        write_record(record_path, record)
        reply = json_object(run("/usr/bin/xcrun", "notarytool", "submit", archive,
                                *notary_identity_args(args), "--no-wait",
                                "--output-format", "json", timeout=900), "Apple submission")
        record.update(status="submitted", id=submission_id(reply.get("id")))
        result = root / "submission.json"
        write_record(result, record)
        result.replace(record_path)
        return record


def accepted_submission(id_, args):
    reply = json_object(run("/usr/bin/xcrun", "notarytool", "wait", id_, *notary_identity_args(args),
                            "--timeout", f"{args.wait_seconds}s", "--output-format", "json",
                            timeout=args.wait_seconds + 30), "Apple notarization result")
    require(reply.get("id") == id_ and reply.get("status") == "Accepted",
            f"Apple did not accept submission {id_}: {reply.get('status', 'missing status')}")
    return reply


def finish(args):
    require(1 <= args.wait_seconds <= 3600, "wait duration must be between 1 and 3600 seconds")
    output = args.output.absolute()
    require(output.suffix == ".pkg" and not os.path.lexists(output), "choose a new stapled .pkg output")
    with tempfile.TemporaryDirectory(prefix=".qleisli-staple-", dir=output.parent) as directory:
        root = Path(directory).resolve()
        archive = root / output.name
        checked_copy(args.archive, args.sha256, archive)
        submitted = identity_of(archive)
        id_ = load_submission(args.submission, route(args), submitted)
        accepted_submission(id_, args)
        run("/usr/bin/xcrun", "stapler", "staple", archive)
        run("/usr/bin/xcrun", "stapler", "validate", archive)
        verify_gatekeeper(archive)
        product, _ = checked_product(archive, args.target, args.minimum_macos, args.team, root / "final")
        os.link(archive, output)
        return dict(format="qleisli.stapled-macos-product", version=1, route=route(args),
                    submission_id=id_, submitted=submitted, archive=identity_of(archive), **product)


def isolated_process(command, **options):
    return subprocess.run(("/usr/bin/sandbox-exec", "-p", OFFLINE_PROFILE, *command), **options)


def verify_network_isolation():
    with socket.create_server(("127.0.0.1", 0)) as listener:
        address = listener.getsockname()
        with socket.create_connection(address, timeout=5), listener.accept()[0]:
            pass
        denied = isolated_process((sys.executable, "-I", "-S", "-c", LOOPBACK_PROBE, str(address[1])),
                                  capture_output=True, timeout=15)
    require(denied.returncode == 0 and denied.stdout == b"denied\n",
            "macOS sandbox did not verify denial against a live loopback endpoint: "
            + (denied.stderr or denied.stdout).decode(errors="replace").strip())
    return dict(policy=OFFLINE_PROFILE, control_connection="loopback-tcp", control_denied=True)


def verify_offline_first_use(payload, expected, *, version, legacy=None):
    isolation = verify_network_isolation()
    observations = first_use(payload, runner=isolated_process)
    wide = check_wide_phase(payload, expected[CLI]["sha256"], expected[CHECKER]["sha256"],
                            version=version, runner=isolated_process)
    selection = check_checker_selection(payload / CLI, payload / CHECKER, legacy=legacy, runner=isolated_process)
    return dict(isolation=isolation, first_use=observations, wide_phase=wide, checker_selection=selection)


def verify_installation(args):
    require_native_target(args.target)
    with tempfile.TemporaryDirectory(prefix="qleisli-native-macos-install-") as directory:
        root = Path(directory).resolve()
        archive = root / args.archive.name
        checked_copy(args.archive, args.sha256, archive)
        legacy = None
        if args.legacy_kernel is not None:
            digest = load_pins()["targets"][args.target]["checker_sha256"]
            control = root / "legacy-checker"
            checked_copy(args.legacy_kernel, digest, control)
            legacy = (control, digest)
        run("/usr/bin/xcrun", "stapler", "validate", archive)
        verify_gatekeeper(archive)
        product, _ = checked_product(archive, args.target, args.minimum_macos, args.team, root / "expanded")
        identifier = product["component"]["identifier"]
        version = product["component"]["version"]
        distribution = getattr(args, "install_distribution", False)
        require(version in (DISTRIBUTION_VERSIONS if distribution else SIGNING_VERSIONS),
                "unreviewed wide-phase product version")
        location = product["install_location"]
        installed = Path(location)
        if distribution:
            require(not args.install_rehearsal and args.offline_first_use and legacy is not None
                    and args.minimum_macos == "15.0", "distribution verification needs offline and legacy checks")
            check_product(product, args.target, getattr(args, "distribution_version", "0.3.2"))
            require(PREFIX.resolve() == PREFIX, "redirected distribution root")
        elif args.install_rehearsal:
            expected = rehearsal_component(args.target, product["component"]["version"])
            require((identifier, location) == expected and REHEARSAL_ROOT.resolve() == REHEARSAL_ROOT,
                    "automatic installation requires the isolated rehearsal package for the selected target")
        if distribution or args.install_rehearsal:
            require(not os.path.lexists(installed), "the installation prefix already exists")
            receipts = run("/usr/sbin/pkgutil", "--pkgs").decode().splitlines()
            require(identifier not in receipts, "the package receipt already exists")
            run("/usr/bin/sudo", "-n", "/usr/sbin/installer", "-pkg", archive, "-target", "/", timeout=300)
        registered = plistlib.loads(run("/usr/sbin/pkgutil", "--pkg-info-plist", identifier))
        require(registered.get("pkg-version") == product["component"]["version"]
                and registered.get("volume") == "/"
                and registered.get("install-location", "").strip("/") == location.lstrip("/"),
                "the selected product is not registered at its installation prefix")
        require(installed.resolve(strict=True) == installed and inventory(installed) == product["payload"],
                "installed package bytes or modes differ from the verified product")
        observations = first_use(installed)
        payload = product["payload"]
        wide = check_wide_phase(installed, payload[CLI]["sha256"], payload[CHECKER]["sha256"], version=version)
        selection = check_checker_selection(installed / CLI, installed / CHECKER, legacy=legacy)
        offline = ({"offline_first_use": verify_offline_first_use(installed, payload, version=version, legacy=legacy)}
                   if args.offline_first_use else {})
        require(inventory(installed) == payload, "installed package changed during first use")
        return dict(format="qleisli.native-macos-installation", version=1, route=route(args),
                    archive=identity_of(archive), macos=run("/usr/bin/sw_vers", "-productVersion").decode().strip(),
                    first_use=observations, wide_phase=wide, checker_selection=selection, **offline, **product)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    upload = commands.add_parser("submit", help="submit one reviewed signed archive and retain its Apple ID")
    staple = commands.add_parser("finish", help="wait on the retained Apple ID and staple a separate copy")
    verify = commands.add_parser("verify-installed", help="verify the package registered on this native Mac")
    install = verify.add_mutually_exclusive_group()
    install.add_argument("--install-distribution", action="store_true",
                         help="install only the selected distribution on a clean native qualification runner")
    verify.add_argument("--distribution-version", choices=DISTRIBUTION_VERSIONS,
                        help="expected distribution version from the authenticated source selection")
    install.add_argument("--install-rehearsal", action="store_true",
                        help="install the validated native rehearsal into a clean prefix before verifying first use")
    verify.add_argument("--offline-first-use", action="store_true",
                        help="also exercise the installed executables in a network-denied process sandbox")
    verify.add_argument("--legacy-kernel", type=Path,
                        help="also require refusal of the pinned v0.3.1 checker for the selected Mac architecture")
    for command in (upload, staple, verify):
        add_route(command)
        command.add_argument("--archive", required=True, type=Path)
        command.add_argument("--sha256", required=True)
    for command in (upload, staple):
        command.add_argument("--notary-profile", required=True)
        command.add_argument("--keychain", type=Path)
        command.add_argument("--submission", required=True, type=Path)
    staple.add_argument("--output", required=True, type=Path)
    staple.add_argument("--wait-seconds", type=int, default=300)
    args = parser.parse_args()
    if args.command == "verify-installed":
        if args.distribution_version is not None and not args.install_distribution:
            verify.error("--distribution-version requires --install-distribution")
        if args.install_distribution and args.distribution_version is None:
            args.distribution_version = "0.3.2"
    try:
        value = {"submit": submit, "finish": finish, "verify-installed": verify_installation}[args.command](args)
    except (PacketError, OSError, ElementTree.ParseError, ValueError, LegacyError, subprocess.SubprocessError) as error:
        parser.exit(1, f"macOS notarization or installation check failed: {error}\n")
    print(json.dumps(value, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
