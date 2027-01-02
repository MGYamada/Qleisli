#!/usr/bin/env python3
"""Check authenticated observations offline and prepare the matching qlirgo review inputs.

The independent reviewer authenticates the run, ZIPs, selections and time.
This script neither invokes the reviewed executables nor issues a record.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import base64
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_qleisli_sources import PIN
from check_qlirgo_support import support_pin
from check_ratification_packet import json_object
from check_release_ready import require
import v034_clock as clock
import v034_inputs as hosted
import v034_native as native
import v034_trial as trial
from v034_transfer import digest, put, read
import v035_candidate as candidate
from native_companion import GNU, TARGETS, encode, pin
import v035_inputs as inputs


def observe(raw, expected, plan, snapshot, locks, files, *, profile=inputs.V035):
    report = json_object(raw, "native observation")
    target, mode = expected["target"], expected["mode"]
    host = plan["hosts"][target]
    require(encode({k: report[k] for k in expected}) == encode(expected), "wrong observation context")
    if "previous-replay.json" in files:
        download = profile.publication.receipt(plan, target, expected["plan_sha256"], expected["run_id"])
        require(encode(report.get("public")) == encode(download), "wrong public package or download record")
    else:
        require("public" not in report, "unexpected public download")
    result, end, finished = (report.pop(k) for k in ("trial", "completed", "clock_finished"))
    require(result["selection"] == pin(encode(report))
            and result["network"] == ("connected" if mode == "online" else "denied")
            and result["project"] == trial.FIRST
            and result["rejected"] == dict(doctor="pair_qualification", check="pair_qualification"),
            "wrong selected pass, isolation, project or refusal")
    tests = result["tests"]
    require(all(tests[name] for name in ("wide_compatibility", "matrices", "checker_selection", "companion_native"))
            and tests["book_qft"]["product_version"] == profile.version
            and report["package"] == native.upstream(target, version=profile.version), "incomplete installation evidence")
    if target != GNU:
        require(report["apple_team"] == host["apple_team"], "wrong installation team")
    candidate.check_build(plan, report, locks, profile=profile)
    legacy = report["legacy_receipt"]
    native.legacy_identity(target, legacy, Path(legacy["checker"]), report["legacy_sha256"])
    acquired = report["acquisition"]
    native.bind_acquisition(acquired, report, target, mode, host, version=profile.version)
    policy = json_object(base64.b64decode(host["documents"]["policy.json"], validate=True), "signed policy")
    revoked = json_object(files["revocations.json"], "revocations")
    actual = dict(format=f"qleisli.{profile.label}-acquisition-input", version=1, product_version=profile.version,
                  acquired_at=acquired["acquired_at"], policy_sha256=host["policy_sha256"],
                  expires_at=min(revoked["expires_at"], snapshot["expires_at"]),
                  revocations_as_of=revoked["issued_at"], **policy)
    require(encode(actual) == encode(acquired) and type(end) is int and type(report["started"]) is int
            and 0 < report["started"] <= acquired["acquired_at"] <= finished["utc_ns"] // clock.SECOND <= end
            and max(snapshot["issued_at"], revoked["issued_at"]) <= acquired["acquired_at"],
            "wrong signed policy or acquisition time")
    clock.check(report["clock_reference"], acquired, report["clock_acquired"], finished)
    control = result["control"]
    require(encode(control) == encode(trial.trial_control(report, control["upstream_prefix"],
                                                        control["companion_bin"], control["manifest"])),
            "different trial control or host identity")
    installed = result["installed"]
    require(sorted(installed.values()) == sorted(row["sha256"] for row in snapshot["executables"].values()),
            "wrong installed executable inventory")
    observed = trial.validate(result["result"], control, snapshot, acquired, installed, finished["utc_ns"] // clock.SECOND)
    for name in ("receipt", "doctor", "check"):
        files[f"{mode.replace('_', '-')}-{name}.json"] = observed[name].encode()
    receipt = json_object(observed["receipt"].encode(), "trial receipt")
    if "previous-replay.json" in files:
        prior = json_object(files["previous-replay.json"], "candidate replay")
        require(receipt["qrate_input_id"] == prior["qrate_input_id"]
                and receipt["environment_id"] != prior["environment_id"], "changed project or reused candidate host")
    return dict(environment_id=receipt["environment_id"], acquired_at=receipt["acquired_at"],
                verified_at=receipt["verified_at"], receipt_sha256=observed["receipt_sha256"])


def request(files, observed, issued_at):
    if "issued.json" in files:
        require(issued_at is None and set(observed) == {"replay"}, "expected only the third pass")
        issued = json_object(files["issued.json"], "issued trial")
        current = json_object(files["replay-receipt.json"], "replay")
        require(current["acquired_at"] >= issued["issued_at"]
                and all(current["environment_id"] != issued[k]["environment_id"]
                        and current["qrate_input_id"] == issued[k]["qrate_input_id"] for k in ("online", "offline")),
                "reused host, changed project or premature replay")
        return dict(kind="replay", issued_sha256=pin(files["issued.json"]), **observed)
    online = json_object(files["online-receipt.json"], "online")
    offline = json_object(files["fresh-offline-receipt.json"], "fresh offline")
    require(type(issued_at) is int and max(online["verified_at"], offline["verified_at"]) <= issued_at <= int(time.time())
            and online["environment_id"] != offline["environment_id"]
            and online["qrate_input_id"] == offline["qrate_input_id"], "wrong draft time, project or hosts")
    return dict(kind="draft", issued_at=issued_at, **observed)


def prepare(args, *, published=False, profile=inputs.V035):
    stage = profile.stage(published)
    plan, _ = inputs.dispatch(read(args.plan, 48000), args.plan_sha256, args.controller, published=published, profile=profile)
    target = args.target
    host = plan["hosts"][target]
    require(host["authority_sha256"] == args.authority_sha256, "unexpected authority key")
    snapshot = inputs.documents(plan, target, published=published, profile=profile)
    if published:
        raw = read(args.downloads, 16384)
        require(digest(raw) == args.downloads_sha256
                and raw == encode(profile.publication.audit_record(plan, args.plan_sha256, args.run_id)),
                "different seven-file download record")
        profile.publication.tag(plan["release"], plan["source"], remote=False)
    pair = support_pin(hosted.git("show", f"{plan['source']}:{PIN}"), profile.version)
    require(pair["commit"] == plan["companion"], "wrong source pair")
    files = {name: base64.b64decode(data, validate=True) for name, data in host["documents"].items()
             if name in ("snapshot.json", "compatibility.json", "revocations.json", "previous-replay.json", "issued.json")}
    observed = {}
    for mode, path, sha in args.observation:
        require(mode in host["modes"] and mode not in observed, "unexpected or repeated pass")
        raw = read(Path(path), 32 << 20)
        require(digest(raw) == sha, "changed observation")
        expected = candidate.context(plan, args.plan_sha256, target, mode, hosted.positive(args.run_id),
                                     published=published, profile=profile)
        observed[mode] = observe(raw, expected, plan, snapshot, pair["locks"], files, profile=profile)
    require(set(observed) == set(host["modes"]), f"incomplete {stage} observations")
    review = request(files, observed, args.issued_at)
    fields = {k: snapshot[k] for k in ("product_version", "route", "target", "companion_target", "os_abi")}
    control = dict(schema=1, stage=stage, **fields, snapshot_sha256=pin(files["snapshot.json"]),
                   revocations_sha256=pin(files["revocations.json"]),
                   max_offline_seconds=snapshot["test_scope"]["max_offline_seconds"], review=review)
    files["review.json"] = encode(control)
    return files


def main(*, published=False, profile=inputs.V035):
    parser = argparse.ArgumentParser(description=__doc__)
    if published:
        parser.add_argument("--downloads", type=Path, required=True)
        parser.add_argument("--downloads-sha256", required=True)
    parser.add_argument("--plan", type=Path, required=True)
    for name in ("plan-sha256", "controller", "authority-sha256"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--target", choices=TARGETS, required=True)
    parser.add_argument("--observation", nargs=3, action="append", required=True, metavar=("MODE", "FILE", "SHA256"))
    parser.add_argument("--issued-at", type=int, help="Proposed time for the initial review only")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    files = prepare(args, published=published, profile=profile)
    args.output.mkdir(mode=0o700)
    for name, raw in files.items():
        put(args.output / name, raw)
    print("Proposed review for independent authentication", pin(files["review.json"]))


if __name__ == "__main__":
    main()
