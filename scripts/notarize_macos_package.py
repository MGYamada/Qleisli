#!/usr/bin/env python3
"""Submit a signed macOS product, resume notarization and verify a native install.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import plistlib
import subprocess
import tempfile
from uuid import UUID
from xml.etree import ElementTree

from check_ratification_packet import PacketError, json_object
from check_release_ready import require
from check_v032_wide_package import check as check_wide_phase
from rehearse_macos_pkg import CHECKER, CLI, first_use, inventory, run
from sign_macos_package import (
    add_route, checked_copy, checked_product, identity_of, require_native_target, verify_gatekeeper,
)

FORMAT = "qleisli.macos-notary-submission"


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


def verify_installation(args):
    require_native_target(args.target)
    if args.install_rehearsal:
        require(args.target == "x86_64-apple-darwin", "automatic rehearsal installation requires native Intel macOS")
    with tempfile.TemporaryDirectory(prefix="qleisli-native-macos-install-") as directory:
        root = Path(directory).resolve()
        archive = root / args.archive.name
        checked_copy(args.archive, args.sha256, archive)
        run("/usr/bin/xcrun", "stapler", "validate", archive)
        verify_gatekeeper(archive)
        product, _ = checked_product(archive, args.target, args.minimum_macos, args.team, root / "expanded")
        identifier = product["component"]["identifier"]
        location = product["install_location"]
        installed = Path(location)
        if args.install_rehearsal:
            rehearsal_root = Path("/Library/Qleisli-Rehearsal")
            require(identifier == "io.github.mgyamada.qleisli.rehearsal.x86-64"
                    and installed == rehearsal_root / product["component"]["version"]
                    and rehearsal_root.resolve() == rehearsal_root,
                    "automatic installation requires the isolated Intel rehearsal package")
            require(not os.path.lexists(installed), "the rehearsal installation prefix already exists")
            receipts = run("/usr/sbin/pkgutil", "--pkgs").decode().splitlines()
            require(identifier not in receipts, "the rehearsal package receipt already exists")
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
        wide = check_wide_phase(installed, payload[CLI]["sha256"], payload[CHECKER]["sha256"])
        require(inventory(installed) == payload, "installed package changed during first use")
        return dict(format="qleisli.native-macos-installation", version=1, route=route(args),
                    archive=identity_of(archive), macos=run("/usr/bin/sw_vers", "-productVersion").decode().strip(),
                    first_use=observations, wide_phase=wide, **product)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    upload = commands.add_parser("submit", help="submit one reviewed signed archive and retain its Apple ID")
    staple = commands.add_parser("finish", help="wait on the retained Apple ID and staple a separate copy")
    verify = commands.add_parser("verify-installed", help="verify the package registered on this native Mac")
    verify.add_argument("--install-rehearsal", action="store_true",
                        help="install the validated Intel rehearsal into a clean prefix before verifying first use")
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
    try:
        value = {"submit": submit, "finish": finish, "verify-installed": verify_installation}[args.command](args)
    except (PacketError, OSError, ElementTree.ParseError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"macOS notarization or installation check failed: {error}\n")
    print(json.dumps(value, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
