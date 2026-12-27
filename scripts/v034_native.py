#!/usr/bin/env python3
"""Measure a candidate companion or run one owner-selected, unactivated trial.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import json_object
from check_release_ready import require
from legacy_kernel import MAX_ARCHIVE_BYTES, choose_route, load_pins
import v034_clock as clock
import v034_public as public
from v034_companion import ARCHIVE, GNU, SUPPORT, VERSION, build, encode, native_host, pin
from v034_inputs import CONTROLLER, PUBLIC, inputs, positive
from v034_transfer import SECRET, digest, put, read
from verify_v034_acquisition import verify



def upstream(target, *, version=VERSION):
    return f"qleisli-{version}-" + target + (".tar.gz" if target == GNU else ".pkg")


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


def record_inputs(work, host, replay, *, published=False):
    names = PUBLIC | ({"issued.json"} if replay else set())
    if published:
        names.add("previous-replay.json")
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


def bind_acquisition(receipt, report, target, mode, host, *, version=VERSION):
    expected_stage = "public" if report["phase"] in public.PHASES else "candidate"
    require(receipt["source_commit"] == report["source"]
            and receipt["requirements_sha256"] == "sha256:" + report["requirements_sha256"]
            and receipt["product_version"] == version and receipt["target"] == receipt["companion_target"] == target
            and receipt["stage"] == expected_stage and receipt["route"] == "candidate" and receipt["os_abi"] == host["os_abi"]
            and receipt["clock"] == "system_utc" and receipt["key_sha256"] == host["authority_sha256"]
            and receipt["policy_sha256"] == host["policy_sha256"]
            and (mode == "replay") == ("replay_sha256" in receipt), "wrong acquisition scope")


def legacy_identity(target, receipt, checker, action_digest):
    """Bind the legacy action's output to its checked archive or tag build."""
    pins = load_pins()
    entry = pins["targets"][target]
    route = choose_route(target, entry)
    expected = receipt["checker_sha256"]
    require(receipt["format"] == "qleisli.legacy-kernel"
            and type(receipt["version"]) is int and receipt["version"] == 1
            and receipt["product_version"] == pins["source"]["version"] == "0.3.1"
            and receipt["target"] == target and receipt["route"] == route
            and receipt["checker"] == str(checker) and checker.is_absolute()
            and re.fullmatch("[0-9a-f]{64}", expected)
            and expected == action_digest, "wrong legacy action receipt")
    if route == "release":
        require(receipt["archive"] == dict(filename=entry["archive"], sha256=entry["archive_sha256"]),
                "wrong legacy release archive")
    else:
        require(all(receipt["source"][k] == pins["source"][k] for k in ("tag", "commit", "toolchain")),
                "wrong legacy tag build")
    if "checker_sha256" in entry:
        require(expected == entry["checker_sha256"], "wrong pinned legacy checker")
    return expected


def legacy_control(work, target):
    old = work / "legacy/bin/qleisli-kernel"
    require(str(old) == os.environ["LEGACY_KERNEL"] and old.resolve(strict=True) == old,
            "wrong legacy checker path")
    receipt = json_object(read(work / "legacy.json", 65536), "legacy checker receipt")
    expected = legacy_identity(target, receipt, old, os.environ["LEGACY_KERNEL_SHA256"])
    contents = read(old, 256 << 20)
    require(digest(contents) == expected, "wrong legacy control")
    if receipt["route"] == "release":
        archive = receipt["archive"]
        data = read(work / "legacy" / archive["filename"], MAX_ARCHIVE_BYTES)
        require(digest(data) == archive["sha256"], "changed legacy archive")
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as bundle:
            checkers = [m for m in bundle if Path(m.name).name == old.name]
            require(len(checkers) == 1 and checkers[0].isreg() and checkers[0].mode & 0o111
                    and checkers[0].size == len(contents)
                    and bundle.extractfile(checkers[0]).read() == contents, "different archived legacy checker")
    control = work / "old-checker"
    put(control, contents)
    control.chmod(0o755)
    return receipt


def select(work, report, host):
    return select_trial(work, report, host, VERSION, SUPPORT, verify)


def select_trial(work, report, host, version, support, verifier):
    """Check the release-specific acquisition against the measured pair before installing."""
    target, mode = report["target"], report["mode"]
    require(mode in {"online", "fresh_offline", "replay"}, "unknown trial pass")
    require(pin(encode(report["build"])) == host["build_sha256"]
            and pin(encode(report["platform"])) == host["platform_sha256"], "changed measured build or host")
    published = report["phase"] in public.PHASES
    folder = record_inputs(work, host, mode == "replay", published=published)
    args = SimpleNamespace(policy=folder / "policy.json", policy_sha256=host["policy_sha256"],
                           key=folder / "authority.pub", signature=folder / "policy.sig", records=folder,
                           upstream=work / upstream(target, version=version), companion=work / ARCHIVE, support=work / support)
    reference = clock.reference("public" if published else "candidate")
    acquisition = verifier(args)
    acquired = clock.sample()
    bind_acquisition(acquisition, report, target, mode, host, version=version)
    clock.check(reference, acquisition, acquired)
    report.update(clock_reference=reference, clock_acquired=acquired)
    snapshot = json_object(read(folder / "snapshot.json"), "trial inputs")
    if published:
        expected = report["public"]["package"]
        require(snapshot["upstream_asset"] == {k: expected[k] for k in ("bytes", "sha256")},
                "published archive differs from the authenticated selection")
    require(snapshot["companion_asset"] == report["build"]["companion_asset"]
            and snapshot["support_crate"] == report["build"]["support_crate"]
            and all(snapshot["executables"][k] == v for k, v in report["build"]["executables"].items()),
            "the signed inventory differs from the measured build")
    scope = json_object(read(work / "scope.json"), "release scope")
    require(snapshot["std_content_id"] == scope["source_audit"]["std_content_id"], "wrong standard library")
    receipt = legacy_control(work, target)
    report.update(acquisition=acquisition, legacy_sha256=receipt["checker_sha256"], package=upstream(target, version=version),
                  legacy_receipt=receipt)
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
        if plan["phase"] in public.PHASES:
            report["public"] = public.observation(plan["release"], target, work)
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
