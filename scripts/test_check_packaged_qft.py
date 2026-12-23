#!/usr/bin/env python3
"""Check the Book inputs, package identity and QFT observation boundaries.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_packaged_qft import STEPS, SWAP, VERSION, accepted, check, distribution, lesson, same_requests
from check_ratification_packet import PacketError


class BookQFT(unittest.TestCase):
    def test_control_changes_only_the_final_permutation(self):
        original, control = lesson(True), lesson(False)
        self.assertEqual(set(original), {"Qlirgo.toml", "main.qli", "turns.qli", "fourier.qli"})
        self.assertIn("pub unitary fn cphase[", original["turns.qli"])
        self.assertNotIn("fn main(", original["turns.qli"])
        self.assertIn("adjoint(qft[3])(forward3(reg))", original["main.qli"])
        self.assertIn(SWAP, original["fourier.qli"])
        original["fourier.qli"] = original["fourier.qli"].replace(SWAP, "qft_stages[3](q)")
        self.assertEqual(original, control)

    def test_both_distributions_and_readout_order(self):
        correct = [{"bits": [True, False, False], "probability": 1}]
        control = [{"bits": [b == "1" for b in word], "probability": p}
                   for word, p in (("001", 0.426776695296637), ("010", 0.213388347648319),
                                   ("011", 0.213388347648319), ("100", 0.021446609406726),
                                   ("101", 0.125))]
        self.assertEqual(distribution(correct, True), {"100": 1})
        self.assertEqual(len(distribution(control, False)), 5)
        for rows, reverse in ((correct, False), (control, True),
                              ([dict(bits=[False, False, True], probability=1)], True),
                              (correct + [dict(correct[0], probability=0)], True),
                              ([dict(bits=[1, 0, 0], probability=1)], True),
                              ([dict(correct[0], probability=True)], True), (control[:-1], False)):
            with self.subTest(rows=rows), self.assertRaises(PacketError):
                distribution(rows, reverse)

    def test_refuse_incomplete_or_mismatched_native_evidence(self):
        caller = dict(decision="accepted", diagnostic=None, scope="caller", edition=2026, request_sha256="a" * 64)
        other = dict(caller, scope="execution", request_sha256="b" * 64)
        trace = dict(format="qleisli.verification-trace", version=1, product=VERSION, route="run",
                     diagnostic=None, success=True, omitted=0, requests=[caller, other])
        self.assertEqual(accepted(trace, "run"), ["a" * 64, "b" * 64])
        for change in (dict(version=True), dict(success=False), dict(omitted=1), dict(requests=[]),
                       dict(requests=[caller]), dict(product="0.3.2"), dict(route="check"),
                       dict(requests=[caller, dict(other, decision="refused")]),
                       dict(requests=[caller, dict(other, request_sha256="")])):
            with self.subTest(change=change), self.assertRaises(PacketError):
                accepted(trace | change, "run")

    def test_execution_matches_the_entry_within_the_project(self):
        self.assertEqual([(command, options) for command, options, _ in STEPS.values()],
                         [("check", ()), ("check", ("--entry-only",)), ("run", ())])
        good = {"check": ["a", "a", "b", "c"], "entry-check": ["a", "a", "b"], "run": ["a", "a", "b"]}
        same_requests(good)
        same_requests(good | {"check": good["run"]})
        for change in ({"run": ["a", "b"]}, {"entry-check": good["check"]}, {"run": good["check"]},
                       {"check": ["a", "b", "c"]}, {"check": ["a", "a", "c"]}, {"check": []}):
            with self.subTest(change=change), self.assertRaises(PacketError):
                same_requests(good | change)

    @patch("check_packaged_qft.replay")
    def test_require_original_pair_before_execution_and_before_writing_report(self, replay):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            expected = {"qleisli": "a" * 64, "qleisli-kernel": "b" * 64}
            changed = expected | {"qleisli-kernel": "c" * 64}
            with patch("check_packaged_qft.executable_hashes", side_effect=[changed, expected, changed]):
                with self.assertRaises(PacketError):
                    check(root, expected, root / "before")
                replay.assert_not_called()
                with self.assertRaises(PacketError):
                    check(root, expected, root / "after")
                self.assertEqual(replay.call_count, 2)
                self.assertFalse((root / "after/report.json").exists())


if __name__ == "__main__":
    unittest.main()
