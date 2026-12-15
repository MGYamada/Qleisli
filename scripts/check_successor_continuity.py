#!/usr/bin/env python3
"""Replay the current QLV1 Raw/basis evidence with an independent review record.

Both the typed checks and the constitutional verifier must agree with the
current ledger and source closure before and after replay.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import json
from pathlib import Path
import re
import sys

import check_constitution as constitution
import check_guarantee_continuity as continuity
import check_initial_guarantees as initial
import check_schema_registry as registry
from check_ratification_packet import ROOT, PacketError, checked_file, exact_keys, json_object, read_file

FORMAT = "qleisli.current-qlv1-continuity-review"
REVIEW = continuity.TRANSPORT_REVIEW
REVIEW_SHA256 = continuity.TRANSPORT_REVIEW_SHA256
SUCCESSOR = continuity.TRANSPORT_SOURCE
REVIEW_ARGV = continuity.TRANSPORT_ARGV
DENOTATION = "lean/Qleisli/HistoricalDenotation.lean"
DENOTATION_REVIEW = continuity.DENOTATION_REVIEW
DENOTATION_REVIEW_SHA256 = continuity.DENOTATION_REVIEW_SHA256
DENOTATION_ARGV = continuity.DENOTATION_ARGV


def reference(path, data):
    return {"path": path, "sha256": continuity.digest(data)}


def resolve_base_commit(root, base_ref):
    commit = constitution.git(root, "rev-parse", "--verify", "--end-of-options",
                              base_ref + "^{commit}").decode("ascii").strip()
    continuity.require(re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit) is not None,
                       "trusted base did not resolve to one commit")
    return commit


def snapshot(root, base):
    ledger_bytes = read_file(root, constitution.LEDGER_PATH)
    ledger = json_object(ledger_bytes, "current guarantee ledger")
    current_bytes = read_file(root, initial.CURRENT_PATH)
    current = json_object(current_bytes, "active guarantee evidence")
    active = reference(initial.CURRENT_PATH, current_bytes)
    scopes = sorted(initial.ENTRIES)
    continuity.require(any(row["guarantee_ids"] == scopes and row["evidence"] == active
                           for row in ledger["current_bindings"]),
                       "active evidence does not bind both scoped QLV1 guarantees")
    continuity.require(current["continuity"]["format"] == continuity.LEAN435_FORMAT,
                       "successor review requires the active Lean 4.35 Raw/basis profile")
    revision = current["validation"]["source_revision"]
    source = reference(SUCCESSOR, read_file(root, SUCCESSOR))
    continuity.require(revision["files"].get(SUCCESSOR) == source["sha256"],
                       "successor source is absent from the active closure or stale")
    reviewed = checked_file(root, REVIEW, REVIEW_SHA256)
    denotation = reference(DENOTATION, read_file(root, DENOTATION))
    continuity.require(revision["files"].get(DENOTATION) == denotation["sha256"],
                       "denotation source is absent from the active closure or stale")
    independent = checked_file(root, DENOTATION_REVIEW, DENOTATION_REVIEW_SHA256)
    axioms = checked_file(root, continuity.TRANSPORT_STDOUT, continuity.TRANSPORT_STDOUT_SHA256)
    return {
        "format": FORMAT,
        "version": 3,
        "trusted_base": base,
        "guarantee_ids": scopes,
        "ledger": reference(constitution.LEDGER_PATH, ledger_bytes),
        "active_evidence": active,
        "source_revision_sha256": revision["sha256"],
        "successor": source,
        "typed_review": reference(REVIEW, reviewed),
        "axioms": reference(continuity.TRANSPORT_STDOUT, axioms),
        "denotation": denotation,
        "denotation_review": reference(DENOTATION_REVIEW, independent),
    }


def match_record(record, expected):
    exact_keys(record, set(expected), "successor review record")
    if type(record["version"]) is not int or record["format"] != FORMAT or record["version"] != 3:
        raise PacketError("unsupported successor review record")
    for name, value in expected.items():
        continuity.require(record[name] == value, f"stale or mismatched successor review field: {name}")


def qualify(root, *, base_ref, record=None):
    root = Path(root)
    base = resolve_base_commit(root, base_ref)
    before = snapshot(root, base)
    if record is not None:
        match_record(record, before)

    identities = constitution.check_constitution(root, base_ref=base)
    continuity.require(identities["ledger_sha256"] == before["ledger"]["sha256"],
                       "ledger changed before successor replay")
    lean = root / "lean"
    version = registry.run(["lake", "env", "lean", "--version"], lean, []).decode("utf-8")
    continuity.require("version 4.35.0," in version and f"commit {continuity.LEAN435_COMMIT}," in version,
                       "successor replay requires the approved Lean revision")
    rebuilt = registry.check(root)
    continuity.require(rebuilt["source_revision"] == before["source_revision_sha256"],
                       "source changed during successor proof build")
    continuity.require(registry.run(REVIEW_ARGV, lean, []) == checked_file(
        root, continuity.TRANSPORT_STDOUT, continuity.TRANSPORT_STDOUT_SHA256),
        "successor type/axiom output differs")
    continuity.require(registry.run(DENOTATION_ARGV, lean, []) == b"",
                       "denotation review output differs")
    verified = constitution.check_constitution(root, base_ref=base, verify_lean=True)
    continuity.require(verified["ledger_sha256"] == before["ledger"]["sha256"]
                       and snapshot(root, base) == before,
                       "successor review inputs changed during replay")
    return before


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--base-ref", required=True, help="previous independently reviewed Git commit or ref")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--emit-record", action="store_true", help="write the reviewed successor record to stdout")
    mode.add_argument("--record", type=Path, help="validate and replay this successor record")
    args = parser.parse_args(argv)
    try:
        record = None
        if args.record is not None:
            data = read_file(args.record.parent.resolve(), args.record.name)
            record = json_object(data, "successor review record")
        result = qualify(args.root, base_ref=args.base_ref, record=record)
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        print(f"current QLV1 continuity review: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
