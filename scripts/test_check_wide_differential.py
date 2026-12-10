#!/usr/bin/env python3
"""Tests for the default/wide CLI differential (#823).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
from pathlib import Path
import subprocess
import unittest

from check_ratification_packet import PacketError
from check_wide_differential import CASES, compare, wide_key


def run_report(amplitudes, *, ok=True, checker="/checker"):
    result = dict(entry="main::undo", amplitudes=amplitudes, checker_path=checker) if ok else None
    return dict(format="qleisli.result", version=1, command="run", outcome="ok" if ok else "error",
                diagnostics=[] if ok else [dict(code="kernel", message="refused")], result=result)


def trace(checks):
    requests = [dict(obligation="--coefficient-check", scope="inspection")] * checks
    requests += [dict(obligation="--coefficient-check", scope="admission")]
    return dict(format="qleisli.verification-trace", version=1, requests=requests, omitted=0)


class FakeCLIs:
    """Both builds agree; `edit(build, case, report, checks)` may change one answer."""

    def __init__(self, edit=None):
        self.edit = edit

    def __call__(self, command, **options):
        build = "wide" if command[0].endswith("payload/bin/qleisli") else "default"
        source = Path(next(argument for argument in command if argument.startswith("--module=")).split("=", 2)[2])
        text = source.read_text()
        j, k = (int(value) for value in text.split("phase[", 1)[1].split("]", 1)[0].split(", "))
        inverse = "turn_back(ctrl q)" in text
        report = run_report([[0, 0], [1.0, float(k)]], checker=build)
        checks = int(build == "wide" and wide_key(j, k, inverse))
        if self.edit is not None:
            report, checks = self.edit(build, (j, k, inverse), report, checks)
        return subprocess.CompletedProcess(command, 0 if report["outcome"] == "ok" else 1,
                                           json.dumps(report).encode(), json.dumps(trace(checks)).encode())


class Differential(unittest.TestCase):
    def run_compare(self, edit=None):
        return compare(Path("/default/qleisli"), Path("/checker"), Path("/payload"), runner=FakeCLIs(edit))

    def test_the_boundary_matches_the_rust_rule(self):
        for j, k, inverse, wide in [(1, 66, True, True), (1, 65, True, False), (2, 66, True, False),
                                    (2, 67, True, True), (0, 1069, True, False), (3, 1069, False, False),
                                    (2**31, 96, True, False), (2**31, 97, True, True)]:
            self.assertEqual(wide_key(j, k, inverse), wide, (j, k, inverse))
        self.assertTrue(any(wide_key(*case) for case in CASES) and not all(wide_key(*case) for case in CASES))

    def test_equal_results_and_exact_escalation_pass(self):
        rows = self.run_compare()
        self.assertEqual([row["phase_checks"] for row in rows], [int(wide_key(*case)) for case in CASES])

    def test_refuses_divergence_refusal_or_wrong_escalation(self):
        def amplitude(build, case, report, checks):
            if build == "wide" and case == (1, 66, True):
                report["result"]["amplitudes"][1][1] = -1.0
            return report, checks

        def refusal(build, case, report, checks):
            return (run_report(None, ok=False) if build == "wide" and case == (2, 67, True) else report), checks

        def missing(build, case, report, checks):
            return report, 0 if build == "wide" else checks

        def extra(build, case, report, checks):
            return report, 1 if build == "wide" else checks

        def default_check(build, case, report, checks):
            return report, 1 if build == "default" and case == (5, 3, True) else checks

        def default_refusal(build, case, report, checks):
            return (run_report(None, ok=False) if build == "default" else report), checks

        for edit, message in ((amplitude, "result differs"), (refusal, "wide build refused"),
                              (missing, "sent 0 phase computations"), (extra, "sent 1 phase computations"),
                              (default_check, "default build sent a phase computation"),
                              (default_refusal, "default build refused")):
            with self.subTest(message=message), self.assertRaisesRegex(PacketError, message):
                self.run_compare(edit)


if __name__ == "__main__":
    unittest.main()
