#!/usr/bin/env python3
"""Separate authenticated acquisition from first installation on a fresh native host.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import plistlib
import socket
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_distribution import extract_checked, read_archive
from check_paired_checker import smoke
from check_ratification_packet import json_object
from check_release_ready import require
from check_sparse_matrix_cutover import check as verify_matrices
from check_v032_wide_package import check as wide
from gmp_relink_probe import check_isolation, isolation_command
from macos_distribution import PREFIX, check_product, component
from notarize_macos_package import OFFLINE_PROFILE, verify_network_isolation
from rehearse_macos_pkg import CHECKER, CLI, inventory, run
from sign_macos_package import checked_product, require_native_target, verify_gatekeeper
from v034_companion import GNU, VERSION, encode, identity, pin
from v034_transfer import digest, put, read
import v034_trial as trial
import v034_tool_images

SYSTEM = "/usr/bin:/bin:/usr/sbin:/sbin"


def trial_version(report, snapshot=None):
    """Keep source trials, published pairs and installed operations separate."""
    import v035_pair
    import v036_pair
    for profile in (v035_pair, v036_pair):
        if report.get("format") == profile.FORMAT:
            require(snapshot is not None, "missing published pair snapshot")
            profile.check_report(report, snapshot)
            return profile.VERSION
    acquired = report.get("acquisition", {})
    profiles = {"qleisli.v035-candidate-observation": ("0.3.5", "candidate", ("initial", "replay")),
                "qleisli.v035-public-observation": ("0.3.5", "public", ("public_initial", "public_replay")),
                "qleisli.v036-candidate-observation": ("0.3.6", "candidate", ("initial", "replay")),
                "qleisli.v036-public-observation": ("0.3.6", "public", ("public_initial", "public_replay"))}
    if report.get("format") in profiles:
        version, stage, phases = profiles[report["format"]]
        require(acquired["product_version"] == version and acquired["stage"] == stage
                and acquired["route"] == "candidate" and report["phase"] in phases
                and ("public" in report) == (stage == "public") and report["release_authority"] is False,
                f"unexpected v{version} installation scope")
        if version == "0.3.6":
            replay = report["phase"] in ("replay", "public_replay")
            require(report.get("mode") in (("replay",) if replay else ("online", "fresh_offline"))
                    and ("replay_sha256" in acquired) == replay
                    and acquired["target"] == acquired["companion_target"] == report["target"],
                    "wrong v0.3.6 trial pass or target")
            if snapshot is not None:
                require(all(snapshot[k] == acquired[k] for k in ("product_version", "route", "target", "companion_target"))
                        and snapshot["test_scope"]["stage"] == stage, "different v0.3.6 trial snapshot")
        return acquired["product_version"]
    require(acquired.get("product_version", VERSION) == VERSION, "wrong installation profile")
    return VERSION


def snapshot_file(work, report):
    raw = read(work / "acquisition/snapshot.json")
    require(pin(raw) == report["acquisition"]["snapshot_sha256"], "changed snapshot")
    snapshot = json_object(raw, "acquired snapshot")
    require(identity(read(work / report["package"], 256 << 20)) == snapshot["upstream_asset"],
            "changed package after acquisition")
    return snapshot


def pair(prefix, snapshot):
    for name, rel in (("qleisli", CLI), ("kernel", CHECKER)):
        file = prefix / rel
        require(file.resolve(strict=True) == file and identity(read(file, 256 << 20)) == snapshot["executables"][name],
                "wrong installed " + name)


def mac_preflight(work, report, snapshot):
    version = trial_version(report, snapshot)
    target, archive = report["target"], work / report["package"]
    require_native_target(target)
    run("/usr/bin/xcrun", "stapler", "validate", archive)
    verify_gatekeeper(archive)
    product, payload = checked_product(archive, target, "15.0", report["apple_team"], work / "expansion")
    check_product(product, target, version)
    pair(payload, snapshot)
    identifier, location = component(target, version)
    require(PREFIX.resolve() == PREFIX and not os.path.lexists(location)
            and identifier not in run("/usr/sbin/pkgutil", "--pkgs").decode().splitlines(),
            "macOS installation or receipt already present")
    return product


def mac_install(work, report, snapshot, disconnected):
    product = mac_preflight(work, report, snapshot)
    # stapler may contact Apple during acquisition. No product has run.
    if disconnected:
        verify_network_isolation()
    profile = ["/usr/bin/sandbox-exec", "-p", OFFLINE_PROFILE] if disconnected else []
    require(snapshot_file(work, report) == snapshot, "package changed after inspection")
    trial.unexpired(report["acquisition"], int(time.time()))
    before = int(time.time())
    subprocess.run(["/usr/bin/sudo", "-n", *profile, "/usr/sbin/installer", "-pkg",
                    work / report["package"], "-target", "/"], check=True, capture_output=True, timeout=300,
                   env=dict(PATH=SYSTEM, LC_ALL="C"))
    return dict(product=product, before_install=before, installer_client_profile=OFFLINE_PROFILE if disconnected else None,
                isolation_scope="installer client and test process trees. System installer services are outside this scope.")


def mac_verify(report, snapshot, disconnected):
    version = trial_version(report, snapshot)
    identifier, location = component(report["target"], version)
    install = report["macos"]
    require(install["installer_client_profile"] == (OFFLINE_PROFILE if disconnected else None),
            "unexpected installer isolation")
    product = install["product"]
    check_product(product, report["target"], version)
    receipt = plistlib.loads(run("/usr/sbin/pkgutil", "--pkg-info-plist", identifier))
    require(receipt.get("pkg-version") == version and receipt.get("volume") == "/"
            and receipt.get("install-location", "").strip("/") == location.lstrip("/"), "incorrect receipt")
    prefix = Path(location)
    require(prefix.resolve(strict=True) == prefix and inventory(prefix) == product["payload"],
            "installed inventory differs from the verified pkg")
    pair(prefix, snapshot)
    from v034_macos import audit_first_use
    tests = audit_first_use(prefix, report["target"])
    tests.update(registered=identifier)
    return prefix, tests


def linux_install(work, report, snapshot, disconnected):
    version = trial_version(report, snapshot)
    from audit_linux_runtime import network_snapshot
    from rehearse_linux_package import REQUEST, audit_extracted_package
    previous = report["original_namespace"] if disconnected else None
    network = network_snapshot(previous)
    package = work / report["package"]
    source, destination = work / "product", work / "installed"
    baseline = read(work / "baseline.json")
    require(pin(baseline) == report["platform"]["baseline"], "changed Linux platform")
    extract_checked(read_archive(package, f"qleisli-{version}-{GNU}"), destination)
    pair(destination, snapshot)
    area = work / "linux-check"
    area.mkdir(mode=0o700)
    tests = audit_extracted_package(destination, area, version, read(source / REQUEST), baseline,
                                    digest(baseline), previous, source=source, wide_phase=True)
    require(network_snapshot(previous) == network, "network changed during installation")
    tests["network"] = network
    return destination, tests


def check_network(port, mac, disconnected):
    if disconnected:
        check_isolation(port, mac)
        return "denied"
    with socket.create_connection(("127.0.0.1", port), timeout=5):
        return "connected"


def child(work, expected, port, disconnected):
    trial.private(work)
    raw = read(work / "selection.json")
    require(pin(raw) == expected and os.getuid() != 0, "wrong pass control or privilege")
    report = json_object(raw, "native pass")
    require(report["mode"] in ("online", "fresh_offline", "replay")
            and disconnected == (report["mode"] != "online"), "incorrect isolation request")
    snapshot = snapshot_file(work, report)
    version = trial_version(report, snapshot)
    mac = report["target"] != GNU
    network = check_network(port, mac, disconnected)
    trial.unexpired(report["acquisition"], int(time.time()))
    old = work / "old-checker"
    require(digest(read(old, 256 << 20)) == report["legacy_sha256"], "wrong refusal control")
    if mac:
        prefix, tests = mac_verify(report, snapshot, disconnected)
    else:
        prefix, tests = linux_install(work, report, snapshot, disconnected)
    old_image = (old, report["legacy_sha256"])
    cli = (prefix / CLI, snapshot["executables"]["qleisli"]["sha256"].removeprefix("sha256:"))
    checker = (prefix / CHECKER, snapshot["executables"]["kernel"]["sha256"].removeprefix("sha256:"))
    tests["wide_compatibility"] = wide(prefix, cli[1], checker[1], version=version, legacy=old_image)
    tests["matrices"] = verify_matrices(cli, old_image, checker)
    tests["checker_selection"] = smoke(cli[0], checker[0], legacy=old_image, require_bound_identity=True)
    if report["acquisition"]["stage"] in ("pair", "installed"):
        import v034_pair_use as released
        retained = released.run(work, report, snapshot, prefix)
        tools = released.tools_path(work, report["acquisition"]["route"])
    else:
        retained = trial.run(work, report, snapshot, prefix)
        tools = work / "source-tools/bin"
    if version in ("0.3.5", "0.3.6") or report["acquisition"]["stage"] == "installed":
        from check_packaged_qft import check as qft
        tests["book_qft"] = qft(prefix, {"qleisli": cli[1], "qleisli-kernel": checker[1]}, work / "book-qft")
    tests["companion_native"] = v034_tool_images.audit(work, report, tests, tools=tools)
    require(snapshot_file(work, report) == snapshot and check_network(port, mac, disconnected) == network,
            "changed acquisition or network")
    if mac:
        require(inventory(prefix) == report["macos"]["product"]["payload"], "macOS installation changed")
    else:
        from audit_linux_native import inventory as linux_inventory
        require(linux_inventory(prefix)[0] == tests["native"]["files"], "Linux installation changed")
    trial.unexpired(report["acquisition"], int(time.time()))
    put(work / "pass.json", encode(dict(network=network, selection=expected, tests=tests, **retained)))


def launch(work, report, snapshot):
    trial.private(work)
    version = trial_version(report, snapshot)
    if version in ("0.3.5", "0.3.6") and report["acquisition"]["stage"] in ("pair", "installed"):
        require(snapshot_file(work, report) == snapshot, "different published pair snapshot")
    disconnected = report["mode"] != "online"
    mac = report["target"] != GNU
    if mac:
        report["macos"] = mac_install(work, report, snapshot, disconnected)
    else:
        report["original_namespace"] = os.readlink("/proc/self/ns/net")
    selection = encode(report)
    put(work / "selection.json", selection)
    script = Path(__file__).resolve()
    args = [str(work), pin(selection)]
    home = work / "home"
    home.mkdir(mode=0o700)
    env = dict(PATH=SYSTEM, HOME=str(home), LC_ALL="C", TMPDIR=str(work))
    with socket.create_server(("127.0.0.1", 0)) as listener:
        address = listener.getsockname()
        with socket.create_connection(address, timeout=5), listener.accept()[0]:
            pass
        if disconnected:
            command = isolation_command(script, args, address[1], mac, sys.executable)
        else:
            command = [sys.executable, "-I", "-B", script, *args, "--online-control", str(address[1])]
        subprocess.run(command, check=True, env=env, cwd=work, timeout=1500)
    result = json_object(read(work / "pass.json", 16 << 20), "unprivileged trial")
    require(result["selection"] == pin(selection) and result["network"] == ("denied" if disconnected else "connected")
            and read(work / "selection.json") == selection and snapshot_file(work, report) == snapshot,
            "unbound first use")
    return result


if __name__ == "__main__":
    os.umask(0o077)
    _, folder, selection, control, port = sys.argv
    require(control in ("--online-control", "--offline-control"), "expected isolation mode")
    child(Path(folder), selection, int(port), control == "--offline-control")
