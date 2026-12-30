#!/usr/bin/env python3
"""Authenticate pinned v0.3.3 trial and installation inputs at acquisition.

The caller supplies independently trusted policy bytes and a synchronized
clock. qlirgo separately checks the actual trial, lineage and installed files.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import subprocess
import time

from check_ratification_packet import exact_keys, json_object
from check_release_ready import COMMIT, require
from verify_v032_acquisition import DIGEST, TARGETS, bounded, check_asset, digest, verify_statement

VERSION = "0.3.3"
NAMESPACE = "qleisli-v033-acquisition"
GNU = "x86_64-unknown-linux-gnu"
MUSL = "x86_64-unknown-linux-musl"
ROUTE = {"route", "target", "companion_target"}
WINDOW = {"schema", "issued_at", "expires_at"}
IDENTITIES = ("candidate_id", "public_id", "pair_id")
BUILDS = {"trust_root_id", "time_source_id", "upstream_build_id", "companion_build_id"}
EXECUTABLES = {"qleisli", "kernel", "qlirgo", "qlilint", "qlifmt", "qlidoc"}
ARCHIVES = {"upstream_asset": "upstream", "companion_asset": "companion", "support_crate": "support"}
PARENTS = {"candidate": 0, "public": 1, "pair": 2, "installed": 3}


def namespace(version):
    require(version in ("0.3.3", "0.3.4", "0.3.5", "0.3.6"), "unreviewed acquisition release")
    return "qleisli-v" + version.replace(".", "") + "-acquisition"


def statement(policy, snapshot, revocations, *, version=VERSION):
    """Capture exact bytes in a namespace distinct from the historical release."""
    return (f"{namespace(version)}\n{digest(policy)}\n{digest(snapshot)}\n{digest(revocations)}\n").encode("ascii")


def pin(value):
    require(type(value) is str and DIGEST.fullmatch(value), "invalid SHA-256 identity")
    return value


def natural(value):
    return type(value) is int and 0 < value < 2**64


def check_pair(policy, phase, route, target):
    """Require an independently selected published pair operation, route and native host."""
    require(phase in ("pair_initial", "pair_replay", "installed") and route in ("crates_io", "prebuilt")
            and target in TARGETS, "unsupported published pair selection")
    companion = MUSL if target == GNU and route == "prebuilt" else target
    require(policy["stage"] == ("installed" if phase == "installed" else "pair")
            and ("replay_sha256" in policy) == (phase == "pair_replay")
            and policy["route"] == route and policy["target"] == target
            and policy["companion_target"] == companion, "wrong published pair operation, route or target")


def check_policy(policy, version, *, published=False, pair=None):
    fields = {"source_commit", "requirements_sha256", "os_abi", "stage", "clock", "max_offline_seconds",
              "key_sha256", "snapshot_sha256", "revocations_sha256"}
    stage = policy["stage"]
    require(type(stage) is str and stage in PARENTS, "unknown acquisition stage")
    if stage != "installed":
        fields.update(BUILDS)
        if "replay_sha256" in policy:
            fields.add("replay_sha256")
    exact_keys(policy, fields | ROUTE, f"v{version} acquisition policy")
    require(type(policy["source_commit"]) is str and COMMIT.fullmatch(policy["source_commit"])
            and policy["clock"] == "system_utc" and natural(policy["max_offline_seconds"])
            and type(policy["os_abi"]) is str and policy["os_abi"].strip(), "invalid candidate, ABI or clock policy")
    for name in ("key_sha256", "snapshot_sha256", "revocations_sha256", "requirements_sha256"):
        pin(policy[name])
    route = policy["route"]
    routes = ("candidate",) if stage in ("candidate", "public") else ("crates_io", "prebuilt")
    require(route in routes, "route does not match acquisition stage")
    target, companion = policy["target"], policy["companion_target"]
    if pair is not None:
        require(version in ("0.3.5", "0.3.6") and published is False, "ambiguous acquisition profile")
        check_pair(policy, *pair)
    elif version in ("0.3.5", "0.3.6"):
        expected = "public" if published else "candidate"
        require(stage == expected and target == companion, f"only native v{version} {expected} trials are supported")
    if version == "0.3.6":
        require(policy["max_offline_seconds"] == 86_400,
                "wrong offline lifetime for the selected stage")
    require(target in TARGETS and ((target == GNU and companion == MUSL)
            or (target == companion and (target != GNU or route != "prebuilt"))),
            "unsupported package and companion targets")


def check_window(record, schema, policy, now):
    require(type(record["schema"]) is int and record["schema"] == schema
            and all(record[k] == policy[k] for k in ROUTE), "unexpected record schema, route or target")
    start, end = record["issued_at"], record["expires_at"]
    require(natural(start) and natural(end) and start <= now < end, "invalid acquisition time or expired record")


def trial_subject(snapshot, *, version=VERSION):
    """Match Subject::capture in the pinned qlirgo trial implementation."""
    scope, tools = snapshot["test_scope"], snapshot["executables"]

    def identity(*values):
        encoded = json.dumps(values, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        return digest(encoded.encode("utf-8"))

    upstream = identity("qlirgo.trial.upstream.v1", version, snapshot["target"], snapshot["os_abi"],
                        scope["upstream_build_id"], snapshot["upstream_asset"], tools["qleisli"], tools["kernel"],
                        None, snapshot["std_content_id"], "finite-v0", "2026", 2)
    companion = identity("qlirgo.trial.companion.v1", snapshot["route"], snapshot["companion_target"],
                         scope["companion_build_id"], snapshot["companion_asset"], snapshot["support_crate"],
                         snapshot["compatibility_id"], tools["qlirgo"], tools["qlilint"], tools["qlifmt"], tools["qlidoc"])
    return upstream, companion


def check_receipt(receipt, run, latest):
    exact_keys(receipt, {"schema", "subject", "run", "environment_id", "revocations_sha256", "revocations_as_of",
                         "acquired_at", "verified_at", "qrate_input_id", "doctor_sha256", "check_sha256"}, "trial receipt")
    subject = receipt["subject"]
    # qlirgo's Option fields may be absent in a raw receipt. Its issued
    # record serializer makes the same absent parents explicit as null.
    require(type(subject) is dict, "invalid trial subject")
    subject = {"candidate_id": None, "public_id": None, **subject}
    exact_keys(subject, {"stage", "input_id", "upstream_id", "companion_id", "candidate_id", "public_id"}, "subject")
    require(type(receipt["schema"]) is int and receipt["schema"] == 1 and receipt["run"] == run,
            "wrong trial receipt schema or pass")
    times = [receipt[k] for k in ("revocations_as_of", "acquired_at", "verified_at")]
    require(all(map(natural, times)) and times[0] <= times[1] <= times[2] <= latest, "invalid trial receipt time")
    for name in ("environment_id", "revocations_sha256", "qrate_input_id", "doctor_sha256", "check_sha256"):
        pin(receipt[name])
    for name in ("input_id", "upstream_id", "companion_id"):
        pin(subject[name])
    return subject


def check_replay(policy, snapshot, revocations, root, now, version):
    """Bind a separately issued record, never a field in its own test input."""
    raw = bounded(root / "issued.json")
    require(digest(raw) == pin(policy["replay_sha256"]), "different issued stage record")
    record = json_object(raw, "issued record")
    exact_keys(record, {"schema", "issued_at", "online", "offline"}, "issued record")
    issued = record["issued_at"]
    require(type(record["schema"]) is int and record["schema"] == 1 and natural(issued) and issued <= now,
            "invalid issued record schema or time")
    upstream, companion = trial_subject(snapshot, version=version)
    expected = dict(stage=policy["stage"], input_id=policy["snapshot_sha256"], upstream_id=upstream,
                    companion_id=companion, candidate_id=snapshot.get("candidate_id"), public_id=snapshot.get("public_id"))
    online, offline = record["online"], record["offline"]
    for receipt, run in ((online, "online"), (offline, "fresh_offline")):
        require(check_receipt(receipt, run, issued) == expected and snapshot["issued_at"] <= receipt["acquired_at"]
                and receipt["verified_at"] - receipt["acquired_at"] <= policy["max_offline_seconds"],
                "issued record does not cover this trial")
    require(online["environment_id"] != offline["environment_id"]
            and all(online[k] == offline[k] for k in ("qrate_input_id", "revocations_sha256", "revocations_as_of"))
            and (revocations["issued_at"] > online["revocations_as_of"]
                 or (revocations["issued_at"] == online["revocations_as_of"]
                     and policy["revocations_sha256"] == online["revocations_sha256"])),
            "inconsistent trial evidence or stale revocation data")


def lineage(policy, snapshot, root, version):
    stage = policy["stage"]
    count = PARENTS[stage]
    ids = [pin(snapshot[name]) for name in IDENTITIES[:count]]
    require(len(set(ids)) == count and all(snapshot.get(name) is None for name in IDENTITIES[count:]),
            "wrong prerequisites or self-issued qualification")
    if stage == "installed":
        require("test_scope" not in snapshot, "trial cannot provision an installed pair")
        return ids
    scope = snapshot["test_scope"]
    fields = BUILDS | {"stage", "max_offline_seconds"}
    exact_keys(scope, fields | ({"previous_replay_id"} if count else set()), "trial scope")
    require(scope["stage"] == stage and natural(scope["max_offline_seconds"])
            and all(scope[k] == policy[k] for k in fields), "unreviewed trial scope")
    ids.extend(pin(scope[k]) for k in BUILDS)
    if count:
        previous = pin(scope["previous_replay_id"])
        raw = bounded(root / "previous-replay.json")
        require(digest(raw) == previous, "wrong prior replay")
        prior = check_receipt(json_object(raw, "prior replay"), {"replay": ids[count - 1]}, snapshot["issued_at"])
        upstream, companion = trial_subject(snapshot, version=version)
        require(prior["stage"] == ("candidate" if count == 1 else "public")
                and prior["candidate_id"] == (None if count == 1 else ids[0])
                and prior["public_id"] is None and prior["upstream_id"] == upstream
                and (count == 2 or prior["companion_id"] == companion), "wrong replay lineage or inventory")
        ids.append(previous)
    require(len(set(ids + [policy["snapshot_sha256"]])) == len(ids) + 1, "reused trial identity")
    return ids


def file_id(item):
    exact_keys(item, {"sha256", "bytes"}, "acquired file")
    require(natural(item["bytes"]) and item["bytes"] <= 256 << 20, "unsupported acquired file size")
    return pin(item["sha256"])


def check_compatibility(raw, snapshot, version):
    require(digest(raw) == pin(snapshot["compatibility_id"]), "compatibility declaration changed")
    declaration = json_object(raw, "compatibility")
    expected = dict(format="qlirgo.pair-compatibility", schema=2, qleisli_version=version, qlirgo_version=version,
                    profile="finite-v0", edition="2026", qrate_schema=2, std_content_id=pin(snapshot["std_content_id"]),
                    support_crate_sha256=file_id(snapshot["support_crate"]),
                    native=dict(request="QLR1", response="qleisli.native-result 4"),
                    rinfty=dict(format="rinfty-sparse-v1", read=["word_u64", "wide_gmp"], write="wide_gmp",
                                max_wire_bytes=262144, max_terms=4096, max_exponent=1000000),
                    runtime=dict(finite_matrix=dict(format="qleisli.finite-matrix", domain="rinfty-dyadic",
                                                    read=[2], write=2, max_dimension=256),
                                 gmp="static", tooling_requires_gmp=False))
    # Numeric equality alone accepts booleans or floating point limits.
    require(json.dumps(declaration, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"unsupported v{version} pair declaration")


def signed_inputs(args, *, version, published=False, pair=None):
    """Authenticate the selected stage before allowing access to installation inputs."""
    expected_namespace = namespace(version)
    raw_policy = bounded(args.policy)
    require(digest(raw_policy) == pin(args.policy_sha256), "untrusted acquisition policy")
    policy = json_object(raw_policy, "acquisition policy")
    check_policy(policy, version, published=published, pair=pair)
    public_key = bounded(args.key)
    raw = bounded(args.records / "snapshot.json")
    revoked = bounded(args.records / "revocations.json")
    require(digest(public_key) == policy["key_sha256"] and digest(raw) == policy["snapshot_sha256"]
            and digest(revoked) == policy["revocations_sha256"], "untrusted authority, snapshot or revocations")
    verify_statement(expected_namespace, public_key, bounded(args.signature),
                     statement(raw_policy, raw, revoked, version=version))
    snapshot = json_object(raw, "snapshot")
    revocations = json_object(revoked, "revocations")
    exact_keys(revocations, ROUTE | WINDOW | {"revoked"}, "revocations")
    required = ROUTE | WINDOW | ARCHIVES.keys() | {"executables", "product_version", "std_content_id",
               "profile", "edition", "qrate_schema", "os_abi", "compatibility_id"}
    optional = set(IDENTITIES) | {"upstream_gmp", "test_scope"}
    exact_keys(snapshot, required | (optional & snapshot.keys()), "acquisition snapshot")
    require(snapshot["product_version"] == version and snapshot["os_abi"] == policy["os_abi"]
            and snapshot["profile"] == "finite-v0" and snapshot["edition"] == "2026"
            and type(snapshot["qrate_schema"]) is int and snapshot["qrate_schema"] == 2
            and snapshot.get("upstream_gmp") is None, f"wrong v{version} static package, profile or ABI")
    now = int(time.time())
    check_window(snapshot, 1 if policy["stage"] == "installed" else 2, policy, now)
    check_window(revocations, 1, policy, now)
    if version == "0.3.6":
        require(all(r["expires_at"] - r["issued_at"] <= 86_400 for r in (snapshot, revocations)),
                "record validity exceeds the rehearsal limit")
    check_compatibility(bounded(args.records / "compatibility.json"), snapshot, version)
    exact_keys(snapshot["executables"], EXECUTABLES, "pair executables")
    ids = [file_id(v) for v in snapshot["executables"].values()]
    ids.extend(file_id(snapshot[k]) for k in ARCHIVES)
    ids.extend(lineage(policy, snapshot, args.records, version))
    if "replay_sha256" in policy:
        check_replay(policy, snapshot, revocations, args.records, now, version)
        ids.append(policy["replay_sha256"])
    ids.extend([policy["snapshot_sha256"], policy["requirements_sha256"], policy["key_sha256"],
                snapshot["compatibility_id"], snapshot["std_content_id"]])
    require(type(revocations["revoked"]) is list and not set(ids).intersection(
        {pin(value) for value in revocations["revoked"]}), "revoked acquisition input")
    return policy, snapshot, revocations, now


def verify(args, *, version=VERSION, published=False, pair=None):
    policy, snapshot, revocations, now = signed_inputs(args, version=version, published=published, pair=pair)
    for name, path in ARCHIVES.items():
        check_asset(snapshot[name], getattr(args, path))
    completed = int(time.time())
    expires = min(snapshot["expires_at"], revocations["expires_at"])
    require(now <= completed < expires, "clock moved backwards or records expired during acquisition")
    # The Qleisli verifier authenticates acquisition inputs only. qlirgo checks
    # the installed files and actual native decisions under its own pinned API.
    profile = "v" + version.replace(".", "")
    return dict(format=f"qleisli.{profile}-acquisition-input", version=1, product_version=version,
                acquired_at=completed, policy_sha256=args.policy_sha256, expires_at=expires,
                revocations_as_of=revocations["issued_at"], **policy)


def main(version=VERSION):
    parser = argparse.ArgumentParser(description=f"Verify Qleisli v{version} acquisition inputs.")
    for name in ("policy", "key", "records", "signature", "upstream", "companion", "support"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--policy-sha256", required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(verify(args, version=version), sort_keys=True))
    except (OSError, KeyError, ValueError, TypeError, RecursionError, subprocess.SubprocessError) as error:
        parser.exit(1, f"v{version} acquisition failed: {error}\n")


if __name__ == "__main__":
    main()
