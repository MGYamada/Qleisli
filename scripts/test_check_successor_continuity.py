"""Prospective Raw/basis review record and replay tests. #833.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import call, patch

import check_successor_continuity as checker
from check_ratification_packet import PacketError


BASE = "a" * 40


class SuccessorEvidence(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.write(checker.REVIEW, (checker.ROOT / checker.REVIEW).read_bytes())
        self.write(checker.SUCCESSOR, b"historical Raw and basis proof\n")
        self.refresh_active_record()

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)

    def refresh_active_record(self):
        files = {checker.SUCCESSOR: checker.continuity.digest((self.root / checker.SUCCESSOR).read_bytes())}
        revision = {"files": files, "sha256": checker.continuity.digest(checker.registry.canonical(files))}
        active = checker.registry.canonical({
            "validation": {"source_revision": revision},
            "continuity": {"format": checker.continuity.LEAN435_FORMAT},
        })
        self.write(checker.initial.CURRENT_PATH, active)
        self.write(checker.constitution.LEDGER_PATH, checker.registry.canonical({
            "current_bindings": [{
                "guarantee_ids": sorted(checker.initial.ENTRIES),
                "evidence": checker.reference(checker.initial.CURRENT_PATH, active),
            }],
        }))

    def test_missing_record_and_required_fields_refuse(self):
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors):
            status = checker.main(["--base-ref", BASE, "--record", str(self.root / "missing.json")])
        self.assertEqual(status, 1)
        self.assertIn("missing.json", errors.getvalue())
        expected = checker.snapshot(self.root, BASE)
        record = dict(expected)
        del record["typed_review"]
        with self.assertRaisesRegex(PacketError, "expected exactly"):
            checker.match_record(record, expected)

    def test_stale_record_and_source_refuse_before_replay(self):
        record = checker.snapshot(self.root, BASE)
        self.write(checker.SUCCESSOR, b"new proof\n")
        with self.assertRaisesRegex(PacketError, "active closure or stale"):
            checker.snapshot(self.root, BASE)
        self.refresh_active_record()
        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution") as legacy:
            with self.assertRaisesRegex(PacketError, "stale or mismatched"):
                checker.qualify(self.root, base_ref=BASE, record=record)
            legacy.assert_not_called()

    def test_rehashed_substitute_cannot_replace_the_fixed_typed_review(self):
        record = checker.snapshot(self.root, BASE)
        weak_review = b"example : True := trivial\n"
        self.write(checker.REVIEW, weak_review)
        record["typed_review"] = checker.reference(checker.REVIEW, weak_review)
        with patch.object(checker, "resolve_base_commit", return_value=BASE):
            with self.assertRaisesRegex(PacketError, "SuccessorReview.lean: SHA-256 mismatch"):
                checker.qualify(self.root, base_ref=BASE, record=record)

    def test_record_matching_requires_both_live_proofs(self):
        record = checker.snapshot(self.root, BASE)
        version_line = f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)".encode()
        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution",
                          return_value={"ledger_sha256": record["ledger"]["sha256"]}) as legacy, \
             patch.object(checker.registry, "check",
                          return_value={"source_revision": record["source_revision_sha256"]}) as build, \
             patch.object(checker.registry, "run", side_effect=[version_line, b""]) as run:
            self.assertEqual(checker.qualify(self.root, base_ref=BASE, record=record), record)
            build.assert_called_once_with(self.root)
            self.assertEqual(run.call_args_list, [
                call(["lake", "env", "lean", "--version"], self.root / "lean", []),
                call(checker.REVIEW_ARGV, self.root / "lean", []),
            ])
            self.assertEqual(legacy.call_args_list, [
                call(self.root, base_ref=BASE),
                call(self.root, base_ref=BASE, verify_lean=True),
            ])

    def test_inputs_changed_during_typed_replay_refuse(self):
        record = checker.snapshot(self.root, BASE)

        def run(argv, _cwd, _commands):
            if argv == checker.REVIEW_ARGV:
                self.write(checker.SUCCESSOR, b"changed during review\n")
                self.refresh_active_record()
                return b""
            return f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)".encode()

        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution",
                          return_value={"ledger_sha256": record["ledger"]["sha256"]}), \
             patch.object(checker.registry, "check",
                          return_value={"source_revision": record["source_revision_sha256"]}), \
             patch.object(checker.registry, "run", side_effect=run):
            with self.assertRaisesRegex(PacketError, "inputs changed during replay"):
                checker.qualify(self.root, base_ref=BASE, record=record)

    def test_missing_scoped_ledger_binding_refuses(self):
        self.write(checker.constitution.LEDGER_PATH, b'{"current_bindings":[]}')
        with self.assertRaisesRegex(PacketError, "does not bind both"):
            checker.snapshot(self.root, BASE)


if __name__ == "__main__":
    unittest.main()
