#!/usr/bin/env python3
"""Measure a candidate companion or run one owner-selected, unactivated trial.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import json_object
from check_release_ready import require
from legacy_kernel import load_pins
import v034_clock as clock
from v034_companion import ARCHIVE, GNU, SUPPORT, VERSION, build, encode, native_host, pin
from v034_inputs import CONTROLLER, PUBLIC, inputs, positive
from v034_transfer import SECRET, digest, put, read
from verify_v034_acquisition import verify



def upstream(target):
    return "qleisli-0.3.4-" + target + (".tar.gz" if target == GNU else ".pkg")


def platform_record(work, target):
    details = native_host(target)
    if target == GNU:
        script = work / "product/packaging/linux/ubuntu_rehearsal_baseline.py"
        raw = subprocess.check_output([sys.executable, "-I", "-B", script])
        put(work / "baseline.json", raw)
        details.update(baseline=pin(raw), libraries=json_object(raw, "Ubuntu baseline")["os_libraries"])
    else:
        details.update(xcode=subprocess.check_output(["/usr/bin/xcodebuild", "-version"], text=True).strip())
    return details


def record_inputs(work, host, replay):
    names = PUBLIC | ({"issued.json"} if replay else set())
    documents = host["documents"]
    require(type(documents) is dict and set(documents) == names, "unexpected public acquisition files")
    folder = work / "acquisition"
    folder.mkdir(mode=0o700)
    for name in sorted(names):
        raw = base64.b64decode(documents[name], validate=True)
        require(0 < len(raw) < 65536, "unsupported document size")
        put(folder / name, raw)
    require(pin(read(folder / "authority.pub")) == host["authority_sha256"], "unexpected acquisition key")
    return folder


def bind_acquisition(receipt, report, target, mode, host):
    require(receipt["source_commit"] == report["source"]
            and receipt["requirements_sha256"] == "sha256:" + report["requirements_sha256"]
            and receipt["product_version"] == VERSION and receipt["target"] == receipt["companion_target"] == target
            and receipt["stage"] == receipt["route"] == "candidate" and receipt["os_abi"] == host["os_abi"]
            and receipt["clock"] == "system_utc" and receipt["key_sha256"] == host["authority_sha256"]
            and receipt["policy_sha256"] == host["policy_sha256"]
            and (mode == "replay") == ("replay_sha256" in receipt), "wrong acquisition scope")


def select(work, report, host):
    target, mode = report["target"], report["mode"]
    require(mode in {"online", "fresh_offline", "replay"}, "unknown trial pass")
    require(pin(encode(report["build"])) == host["build_sha256"]
            and pin(encode(report["platform"])) == host["platform_sha256"], "changed measured build or host")
    folder = record_inputs(work, host, mode == "replay")
    args = SimpleNamespace(policy=folder / "policy.json", policy_sha256=host["policy_sha256"],
                           key=folder / "authority.pub", signature=folder / "policy.sig", records=folder,
                           upstream=work / upstream(target), companion=work / ARCHIVE, support=work / SUPPORT)
    reference = clock.reference()
    acquisition = verify(args)
    acquired = clock.sample()
    bind_acquisition(acquisition, report, target, mode, host)
    clock.check(reference, acquisition, acquired)
    report.update(clock_reference=reference, clock_acquired=acquired)
    snapshot = json_object(read(folder / "snapshot.json"), "trial inputs")
    require(snapshot["companion_asset"] == report["build"]["companion_asset"]
            and snapshot["support_crate"] == report["build"]["support_crate"]
            and all(snapshot["executables"][k] == v for k, v in report["build"]["executables"].items()),
            "the signed inventory differs from the measured build")
    scope = json_object(read(work / "scope.json"), "release scope")
    require(snapshot["std_content_id"] == scope["source_audit"]["std_content_id"], "wrong standard library")
    old = Path(os.environ["LEGACY_KERNEL"])
    expected = load_pins()["targets"][target]["checker_sha256"]
    contents = read(old, 256 << 20)
    require(digest(contents) == expected, "wrong legacy control")
    control = work / "old-checker"
    put(control, contents)
    control.chmod(0o755)
    report.update(acquisition=acquisition, legacy_sha256=expected, package=upstream(target))
    if target != GNU:
        team = host["apple_team"]
        require(re.fullmatch("[A-Z0-9]{10}", team), "expected a reviewed team identifier")
        report["apple_team"] = team
    return snapshot


def run():
    os.umask(0o077)
    require(not any(os.environ.get(k) for k in (SECRET, "GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL")),
            "unexpected credential or checker override")
    plan, rows = inputs()
    target, mode = os.environ["TARGET"], os.environ["MODE"]
    require(any(r["target"] == target and r["mode"] == mode for r in rows), "wrong pass")
    work = Path(os.environ["MEASURE"])
    require(work == work.resolve(strict=True) and work.stat().st_uid == os.getuid() != 0
            and work.stat().st_mode & 0o077 == 0, "unprotected host directory")
    report = {key: plan[key] for key in ("controller", "source", "tree", "requirements_sha256", "approval",
                                         "challenge", "phase")}
    report.update(format="qleisli.v034-native-observation", version=1, release_authority=False,
                  plan_sha256=os.environ["PLAN_SHA256"], run_id=positive(int(os.environ["GITHUB_RUN_ID"])),
                  attempt=1, target=target, mode=mode, started=int(time.time()), platform=platform_record(work, target))
    report["build"] = build(work, work / "product", CONTROLLER / "companion", Path(os.environ["RUST_BIN"]),
                            dict(plan, target=target))
    if plan["phase"] != "measure":
        from v034_install import launch
        snapshot = select(work, report, plan["hosts"][target])
        report["trial"] = launch(work, report, snapshot)
        report["clock_finished"] = clock.sample()
        clock.check(report["clock_reference"], report["acquisition"], report["clock_acquired"],
                    report["clock_finished"])
    report["completed"] = int(time.time())
    require(report["completed"] >= report["started"], "clock moved backwards")
    put(work / "observation.json", encode(report))
    print("Retained observation", target, mode, pin(encode(report["build"])), pin(encode(report["platform"])))


if __name__ == "__main__":
    run()
