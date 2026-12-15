#!/usr/bin/env python3
"""Authenticate acquisition inputs before the qlirgo installer checks the pair.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import time

from check_ratification_packet import json_object
from check_release_ready import require
from v032_distribution import CRITERIA_SHA256, SOURCE

NAMESPACE = "qleisli-v032-acquisition"
LIMIT = 1024 * 1024
MAX_OFFLINE_SECONDS = 7 * 24 * 60 * 60
TARGETS = ("aarch64-apple-darwin", "x86_64-apple-darwin", "x86_64-unknown-linux-gnu")
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def bounded(path):
    require(stat.S_ISREG(path.lstat().st_mode), f"expected regular file at {path}")
    with path.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    require(0 < len(data) <= LIMIT, "empty or oversized acquisition record")
    return data


def statement(snapshot, revocations):
    """Both the signer and verifier use these exact bytes. No JSON reserialization."""
    return (f"{NAMESPACE}\n{SOURCE}\nsha256:{CRITERIA_SHA256}\n"
            f"{digest(snapshot)}\n{digest(revocations)}\n").encode("ascii")


def authenticate(key, signature, message):
    verify_statement(NAMESPACE, key, signature, message)


def verify_statement(namespace, key, signature, message):
    # Only one literal public key, with no signer-file options or extra principals.
    fields = key.split()
    require(len(key.splitlines()) == 1 and len(fields) >= 2 and fields[0] == b"ssh-ed25519"
            and re.fullmatch(rb"[A-Za-z0-9+/]+={0,2}", fields[1]), "expected one Ed25519 public key")
    with tempfile.TemporaryDirectory() as tmp:
        allowed, detached = Path(tmp) / "allowed", Path(tmp) / "sig"
        allowed.write_bytes(b"qleisli ssh-ed25519 " + fields[1] + b"\n")
        detached.write_bytes(signature)
        result = subprocess.run(["/usr/bin/ssh-keygen", "-Y", "verify", "-f", allowed, "-I", "qleisli",
                                 "-n", namespace, "-s", detached], input=message, capture_output=True, timeout=15)
        require(result.returncode == 0, "acquisition signature verification failed")


def check_asset(expected, path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and type(expected["bytes"]) is int
            and 0 < info.st_size == expected["bytes"], "acquired archive size or type differs")
    with path.open("rb") as stream:
        actual = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
    require(actual == expected["sha256"], "acquired archive digest differs")


def verify(args):
    """Policy is selected independently by the trusted installer, never by a qrate."""
    raw_policy = bounded(args.policy)
    require(digest(raw_policy) == args.policy_sha256, "untrusted acquisition policy")
    policy = json_object(raw_policy, "policy")
    require(policy.keys() == {"route", "target", "os_abi", "key_sha256", "revocations_sha256",
                              "clock", "max_offline_seconds"} and policy["route"] in ("candidate", "crates_io")
            and policy["target"] in TARGETS and type(policy["os_abi"]) is str and policy["os_abi"].strip()
            and policy["clock"] == "system_utc" and type(policy["max_offline_seconds"]) is int
            and 0 < policy["max_offline_seconds"] <= MAX_OFFLINE_SECONDS, "invalid acquisition policy")
    key = bounded(args.key)
    require(digest(key) == policy["key_sha256"], "unexpected authority key")
    snapshot = bounded(args.records / "snapshot.json")
    revocations = bounded(args.records / "revocations.json")
    require(digest(revocations) == policy["revocations_sha256"], "required revocation list missing")
    authenticate(key, bounded(args.signature), statement(snapshot, revocations))
    snap = json_object(snapshot, "snapshot")
    rev = json_object(revocations, "revocations")
    compatibility = bounded(args.records / "compatibility.json")
    require(digest(compatibility) == snap["compatibility_id"], "compatibility record mismatch")
    require(snap["product_version"] == "0.3.2" and snap["os_abi"] == policy["os_abi"],
            "unexpected release or ABI")
    ids = [snap["candidate_id"]]
    if policy["route"] == "candidate":
        require(snap.get("public_id") is None and snap.get("pair_id") is None, "unexpected public lineage")
    else:
        ids.extend([snap["public_id"], snap["pair_id"]])
    require(type(rev["revoked"]) is list and len(set(ids)) == len(ids)
            and all(DIGEST.fullmatch(item) for item in ids + rev["revoked"])
            and not set(ids).intersection(rev["revoked"]), "invalid or revoked qualification")
    for name, path in (("upstream_asset", args.upstream), ("companion_asset", args.companion),
                       ("support_crate", args.support)):
        check_asset(snap[name], path)
    now = int(time.time())
    for record in (snap, rev):
        require(type(record["schema"]) is int and record["schema"] == 1 and record["route"] == policy["route"]
                and record["target"] == record["companion_target"] == policy["target"],
                "acquisition route or architecture mismatch")
        start, end = record["issued_at"], record["expires_at"]
        require(type(start) is int and type(end) is int and 0 < start <= now < end < 2**64,
                "cannot establish acquisition freshness")
    return dict(format="qleisli.authenticated-pair-input", version=1, candidate=SOURCE,
                policy_sha256=args.policy_sha256, snapshot_sha256=digest(snapshot), acquired_at=now,
                companion_target=policy["target"], **policy)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("policy", "key", "records", "signature", "upstream", "companion", "support"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--policy-sha256", required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(verify(args), sort_keys=True))
    except (ValueError, OSError, KeyError, TypeError, OverflowError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Acquisition rejected: {error}\n")


if __name__ == "__main__":
    main()
