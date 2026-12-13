"""Authenticate the previously measured companion and installed Qleisli candidate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from datetime import timezone
from email.utils import parsedate_to_datetime
import base64
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from types import SimpleNamespace
import urllib.request

import check_v032_draft as draft
import verify_v032_acquisition as auth
from check_distribution import require
from measure_v032_candidate import identity

ISSUER = "sha256:0692b761ffc16d4839ff98ee43bd1845c010b00503fa3ad6ccc1dc88f79dc6b4"
BUILDER = "278de363e15d6e822258855df4db2568e516dd0c"


def check_clock():
    # Check the runner clock independently of package, snapshot and qrate.
    request = urllib.request.Request("https://api.github.com/rate_limit", headers={
        "User-Agent": "Qleisli-qualification", "Cache-Control": "no-cache"})
    start = time.time()
    with urllib.request.urlopen(request, timeout=10) as r:
        require(r.status == 200 and r.url == request.full_url, "no trusted clock observation")
        value = parsedate_to_datetime(r.headers["Date"])
        require(value.tzinfo == timezone.utc and int(r.headers.get("Age", 0)) <= 1, "stale clock observation")
    end = time.time()
    require(0 <= end - start <= 10 and start - 5 <= value.timestamp() <= end + 5, "unconfirmed system UTC")
    return dict(start=start, end=end, reference=int(value.timestamp()), source=request.full_url)


def stage_records(work, target):
    # Read the manual event directly. Do not put the signed records in the step log or the shell environment.
    require("GH_TOKEN" not in os.environ and "GITHUB_TOKEN" not in os.environ, "unexpected credential")
    event = auth.json_object(auth.bounded(Path(os.environ["GITHUB_EVENT_PATH"])), "dispatch")
    values = event["inputs"]
    require(os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch"
            and values["source_commit"] == os.environ["GITHUB_SHA"] == os.environ["GITHUB_WORKFLOW_SHA"],
            "unreviewed controller")
    key = base64.b64decode(values["public"], validate=True)
    authority = base64.b64decode(values["handoff"], validate=True)
    require(auth.digest(key) == ISSUER and auth.digest(authority) == values["handoff_sha256"],
            "issuer or independent trust digest mismatch")
    trust = auth.json_object(authority, "trust")
    require(trust["key_sha256"] == ISSUER and trust["source"] == auth.SOURCE
            and trust["approved_criteria"] == "sha256:" + auth.CRITERIA_SHA256
            and trust["clock"] == "system_utc" and trust["max_offline_seconds"] == 604800
            and set(trust["targets"]) == set(auth.TARGETS), "unexpected handoff")
    selected = trust["targets"][target]
    envelope = auth.json_object(base64.b64decode(values["signed"], validate=True), "envelope")
    require(set(envelope) == set(auth.TARGETS), "incomplete candidate envelope")
    bundle = envelope[target]
    parts = {name: bundle[name].encode("ascii") for name in
             ("policy", "snapshot", "revocations", "compatibility", "lineage", "signature")}
    for name in ("policy", "snapshot", "revocations"):
        require(auth.digest(parts[name]) == selected[name + "_sha256"], "unexpected signed input")
    auth.authenticate(key, parts["signature"], auth.statement(parts["snapshot"], parts["revocations"]))
    snap = auth.json_object(parts["snapshot"], "snapshot")
    rev = auth.json_object(parts["revocations"], "revocations")
    require(auth.digest(parts["lineage"]) == snap["candidate_id"]
            and auth.digest(parts["compatibility"]) == snap["compatibility_id"]
            and snap["candidate_id"] not in rev["revoked"], "wrong or revoked candidate")
    for doc in (snap, rev):
        require(doc["route"] == "candidate" and doc["target"] == doc["companion_target"] == target
                and doc["expires_at"] - doc["issued_at"] == 2592000
                and doc["issued_at"] <= int(time.time()) < doc["expires_at"], "stale or mismatched candidate")
    records = work / "records"
    records.mkdir(mode=0o700)
    for name, blob in parts.items():
        filename = "statement.sig" if name == "signature" else name + ".json"
        with (records / filename).open("xb") as out:
            out.write(blob)
    with (work / "issuer.pub").open("xb") as out:
        out.write(key)
    with (work / "handoff.json").open("xb") as out:
        out.write(authority)


def validate(work, target):
    require("GH_TOKEN" not in os.environ and "GITHUB_TOKEN" not in os.environ, "unexpected credential")
    trust = auth.bounded(work / "handoff.json")
    require(auth.digest(trust) == os.environ["HANDOFF_SHA256"], "independent issuer digest mismatch")
    selected = auth.json_object(trust, "handoff")
    require(selected["key_sha256"] == ISSUER and selected["source"] == auth.SOURCE, "wrong authority")
    approved = selected["targets"][target]
    records = work / "records"
    sig = records / "statement.sig"
    package = work / draft.PACKAGES[target][1]
    args = SimpleNamespace(policy=records / "policy.json", policy_sha256=approved["policy_sha256"],
                           key=work / "issuer.pub", records=records, signature=sig, upstream=package,
                           companion=work / "candidate.tar", support=work / "qleisli-tooling-0.3.2.crate")
    clock = check_clock()
    verified = auth.verify(args)
    require(verified["key_sha256"] == ISSUER and verified["route"] == "candidate"
            and verified["target"] == target and verified["max_offline_seconds"] == 604800
            and verified["snapshot_sha256"] == approved["snapshot_sha256"]
            and verified["revocations_sha256"] == approved["revocations_sha256"], "wrong verified records")
    snapshot = json.loads(auth.bounded(records / "snapshot.json"))
    rev = json.loads(auth.bounded(records / "revocations.json"))
    meta = auth.bounded(records / "lineage.json")
    lineage = json.loads(meta)
    require(auth.digest(meta) == snapshot["candidate_id"] and lineage["target"] == target
            and lineage["producer"]["controller"] == BUILDER and lineage["source"] == draft.SOURCE
            and lineage["companion"] == draft.PAIR and lineage["key_sha256"] == ISSUER
            and lineage["criteria"] == "sha256:" + auth.CRITERIA_SHA256
            and lineage["assets"][package.name] == snapshot["upstream_asset"], "wrong provenance")
    require(all(r["expires_at"] - r["issued_at"] == 2592000 for r in (snapshot, rev)), "wrong validity")
    measured = json.loads(auth.bounded(work / "measured.json"))
    for field in ("companion_asset", "support_crate"):
        require(measured[field] == snapshot[field], "rebuilt archive changed")
    require(measured["stock"] == lineage["stock_tools"] and measured["driver"] == lineage["candidate_driver"]
            and measured["executables"] == lineage["candidate_tools"], "compiler output changed")
    for name in draft.TOOLS:
        require(identity(work / "candidate-bin" / name) == snapshot["executables"][name], "rebuild mismatch")
    draft.save(work / "verified.json", verified)
    draft.save(work / "clock.json", clock)
    run_api(work, "assets", [package, args.companion, args.support], work)


def run_api(work, action, params, cwd):
    verified = json.loads(auth.bounded(work / "verified.json"))
    fields = ("target", "os_abi", "snapshot_sha256", "revocations_sha256", "acquired_at")
    raw = "".join(str(verified[k]) + "\n" for k in fields).encode("ascii")
    tools = work / "candidate-bin"
    home = work / ("home-" + action)
    home.mkdir(mode=0o700)
    env = dict(HOME=str(home), TMPDIR=str(home), PATH="/usr/bin:/bin", LC_ALL="C")
    return subprocess.check_output([tools / "qlirgo", action, work / "records", *params],
                                   cwd=cwd, input=raw, timeout=300, env=env)


def check_installed(work, target, prefix):
    verified = json.loads(auth.bounded(work / "verified.json"))
    meta = json.loads(auth.bounded(work / "records/lineage.json"))
    files = {p.relative_to(prefix).as_posix(): identity(p) for p in prefix.rglob("*") if p.is_file()}
    require(files == meta["native_files"], "installed inventory changed")
    records = work / "records"
    snapshot = json.loads(auth.bounded(records / "snapshot.json"))
    rev = json.loads(auth.bounded(records / "revocations.json"))
    require(verified["target"] == target and verified["snapshot_sha256"] == auth.digest(auth.bounded(records / "snapshot.json"))
            and verified["revocations_sha256"] == auth.digest(auth.bounded(records / "revocations.json"))
            and snapshot["candidate_id"] == auth.digest(auth.bounded(records / "lineage.json")), "records changed")
    expected = {name: entry["sha256"] for name, entry in snapshot["executables"].items()}
    expected["qleisli-kernel"] = expected.pop("kernel")
    observations = {}
    for action in ("doctor", "check"):
        where = work if action == "doctor" else work / "example"
        report = json.loads(run_api(work, action, [prefix], where))
        require(report["outcome"] == "ok" and not report["diagnostics"], "qualified command failed")
        item = report["result"]
        q = item["qualification"]
        require(q["route"] == "candidate" and q["checker_path"] == str(prefix / "bin/qleisli-kernel")
                and q["snapshot_sha256"] == verified["snapshot_sha256"]
                and q["revocations_sha256"] == verified["revocations_sha256"]
                and q["native_requests"] == (2 if action == "doctor" else 15), "wrong qualified pair")
        components = {Path(e["path"]).name: e["sha256"] for e in q["components"]}
        require(len(q["components"]) == 6 and components == expected
                and q["checker_sha256"] == expected["qleisli-kernel"]
                and q["compatibility_sha256"] == snapshot["compatibility_id"]
                and q["upstream_target"] == q["companion_target"] == target
                and q["declared_rinfty_write_profile"] == "wide_gmp"
                and q["revocations_as_of"] == rev["issued_at"]
                and 0 <= q["verification_time"] - verified["acquired_at"] <= 604800
                and q["verification_time"] < min(snapshot["expires_at"], rev["expires_at"]),
                "wrong components, profile or offline observation time")
        obs = dict(requests=q["native_requests"], components=components,
                   compatibility_sha256=q["compatibility_sha256"], verification_time=q["verification_time"],
                   revocations_as_of=q["revocations_as_of"], profile=q["declared_rinfty_write_profile"])
        if action == "doctor":
            require(len(item["checks"]) == 4 and all(c["status"] == "ready" for c in item["checks"]),
                    "qualified doctor was not ready")
        if action == "check":
            decisions = item["native_decisions"]
            require(item["source_count"] == 12 and item["qleisli_check"]["status"] == "passed"
                    and decisions["complete"] and decisions["count"] == 275 and decisions["requests_checked"] == 15
                    and item["input_id"] == "sha256:94f1dcdf4685e9bcf41b4e8b18567c6505e149d6b32a10bbbfbae416c474cba0"
                    and decisions["checker_paths"] == [q["checker_path"]], "incomplete native result")
            obs["input_id"] = item["input_id"]
            obs["decisions"] = decisions["count"]
        observations[action] = obs
    draft.save(work / "qualified.json", dict(commands=observations, target=target, source=draft.SOURCE,
               acquisition=verified, clock=json.loads(auth.bounded(work / "clock.json"))))


if __name__ == "__main__":
    _, action, root, arch = sys.argv
    path = Path(root).resolve(strict=True)
    require(arch in draft.PACKAGES, "wrong target")
    if action == "records":
        stage_records(path, arch)
    elif action == "verify":
        validate(path, arch)
    else:
        raise ValueError("unrecognized action")
