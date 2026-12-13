"""Regressions for the Pages-only source transition and paired audits.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_distribution import File
from check_qlirgo_support import TOOLS, WORKSPACES
from check_ratification_packet import PacketError
from check_release_ready import digest
from replay_v032_pages import assemble_replay, checked_inputs
from v032_pages_evidence import (
    CANDIDATE, COMPANION, EVIDENCE, PLAN, RECORD, STAGED, compare_audits, source_record, verify_pair, verify_record,
)


class PagesReplay(unittest.TestCase):
    def test_assembly_checks_selection_before_using_build_inputs(self):
        with tempfile.TemporaryDirectory() as name, \
                patch("replay_v032_pages.candidate", return_value={"commit": CANDIDATE}):
            work = Path(name)
            receipt = work / "replayed-reference.json"
            receipt.write_bytes(b"{}")
            data = {"reference_sha256": digest(receipt.read_bytes()), "native": {}}
            (work / "pages-evidence.json").write_text(json.dumps(data), encoding="utf-8")
            receipt.write_bytes(b'{"changed":true}')
            with self.assertRaisesRegex(PacketError, "changed reviewed reference"):
                assemble_replay(work, work, work)

    def test_no_second_build_for_another_version_or_candidate(self):
        for version, commit in (("0.3.1", CANDIDATE), ("0.3.2", "e" * 40)):
            with self.subTest(version=version), self.assertRaisesRegex(PacketError, "restricted"):
                verify_pair(None, {}, dict(product_version=version, commit=commit), None, None, None, None, None)

    def test_replay_requires_separate_empty_work_directory(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            repo = root / "companion"
            with patch.dict("os.environ", {}, clear=True):
                for invalid in (root, repo / "out", root / "out"):
                    with self.subTest(path=invalid), self.assertRaisesRegex(PacketError, "outside"):
                        checked_inputs(root, repo, invalid)

    def test_immutable_transition_and_two_file_evidence_step(self):
        def check(parent=STAGED, changes=(PLAN, RECORD), extra=False):
            files = {PLAN: File(b"plan"), RECORD: File(b'{"value":1}')}
            if extra:
                files["extra"] = File(b"unreviewed")
            pin = digest(json.dumps({PLAN: digest(b"plan")}, sort_keys=True).encode())
            replies = [parent.encode(), COMPANION.encode(), "\n".join(changes).encode(), b"b" * 40]
            with patch("v032_pages_evidence.git", side_effect=replies), \
                    patch("v032_pages_evidence.tracked_files", return_value=files), \
                    patch("v032_pages_evidence.SOURCE_SHA256", pin):
                return source_record(None, "a" * 40)
        self.assertEqual(check()["record"], {"value": 1})
        for change in (dict(parent=COMPANION), dict(changes=(RECORD,)), dict(extra=True)):
            with self.subTest(change=change), self.assertRaises(PacketError):
                check(**change)

    def test_paired_receipts_keep_every_original_lock_and_run(self):
        entry = dict(original_manifest_sha256="m", linked_manifest_sha256="n",
                     original_lock_sha256="o", linked_lock_sha256="p")
        before = dict(context={"run_id": "21", "attempt": "1"}, candidate={"commit": CANDIDATE},
                      toolchains={"rust": "1.99.1"}, product_version="0.3.2", audit={"status": "passed"},
                      workspaces={name: dict(entry) for name in WORKSPACES},
                      native_runtime_report_sha256="q", kernel_sha256="r", support_package_sha256="s")
        original = dict(source_id="src", effective_std={"version": "0.3.2"}, public_declarations={},
                        signature_probes={}, qlidoc_index_sha256="h", tools={k: "1" for k in TOOLS},
                        html={EVIDENCE: "1", "index.html": "2"})
        current = deepcopy(original)
        current["tools"]["qlidoc"] = "3"
        current["html"][EVIDENCE] = "4"
        compare_audits(original, current, before, before)
        for name, key in ((name, key) for name in WORKSPACES for key in entry):
            altered = deepcopy(before)
            altered["workspaces"][name][key] += "!"
            with self.subTest(workspace=name, key=key), self.assertRaises(PacketError):
                compare_audits(original, current, before, altered)
        for key in before.keys() - {"workspaces"}:
            with self.subTest(input=key), self.assertRaises(PacketError):
                compare_audits(original, current, before, before | {key: None})
        for key, value in (("tools", current["tools"] | {"qlirgo": "changed"}),
                           ("tools", original["tools"]), ("html", original["html"]),
                           ("html", current["html"] | {"index.html": "changed"}),
                           ("html", current["html"] | {"extra": "unreviewed"}), ("source_id", "changed")):
            with self.subTest(input=key), self.assertRaises(PacketError):
                compare_audits(original, current | {key: value}, before, before)

    def test_record_is_bound_to_the_measured_tools_and_payload(self):
        driver = "qrates/qlidoc/src/evidence/Docproof.lean"
        inputs = {PLAN: "a" * 64, driver: "b" * 64}
        pin = digest(json.dumps(inputs, sort_keys=True).encode())
        proof = dict(driver_sha256="sha256:" + inputs[driver], qleisli_commit=CANDIDATE)
        tools = {"qleisli": "sha256:" + "1" * 64, "checker": "sha256:" + "2" * 64, "qlirgo": "sha256:" + "3" * 64}
        record = dict(format="qlidoc.stdlib-evidence", version=1, plan_sha256="sha256:" + inputs[PLAN],
                      proof=proof, qleisli_commit=CANDIDATE, std_source_id="src", std_manifest_sha256="manifest",
                      tools=tools)
        raw = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
        replay = dict(record=record, files=inputs | {RECORD: digest(raw)}, compiler_sha256="1" * 64)
        reference = dict(source_id="src", effective_std={"manifest_sha256": "manifest"},
                         kernel_sha256="2" * 64, tools={"qlirgo": "3" * 64})
        with patch("v032_pages_evidence.SOURCE_SHA256", pin):
            with self.assertRaisesRegex(PacketError, "record set"):
                verify_record(reference, replay, b"")
            with self.assertRaisesRegex(PacketError, "source and tools"):
                verify_record(reference, replay | {"compiler_sha256": "4" * 64}, b"")
            for change in (dict(record=record | {"tools": {}}), dict(files=replay["files"] | {driver: "e" * 64})):
                with self.subTest(change=change), self.assertRaisesRegex(PacketError, "measured record"):
                    verify_record(reference, replay | change, b"")


if __name__ == "__main__":
    unittest.main()
