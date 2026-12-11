#!/usr/bin/env python3
"""Tests for the source/paired CLI differential (#823).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
from pathlib import Path
import subprocess
import unittest

from check_ratification_packet import PacketError
from check_wide_differential import CASES, compare, expected_phase


def run_report(amplitudes, *, ok=True, checker="/checker"):
    result = dict(entry="main::undo", amplitudes=amplitudes, checker_path=checker) if ok else None
    return dict(format="qleisli.result", version=1, command="run", outcome="ok" if ok else "error",
                diagnostics=[] if ok else [dict(code="kernel", message="refused")], result=result)


def trace(digest):
    requests = [] if digest is None else [dict(obligation="--coefficient-check", scope="inspection",
                                               request_sha256=digest, decision="coefficient-checked", diagnostic=None)]
    requests += [dict(obligation="--coefficient-check", scope="admission")]
    return dict(format="qleisli.verification-trace", version=1, requests=requests, omitted=0, success=True)


class FakeCLIs:
    """Both builds agree; an editor may change the result or traced request."""

    def __init__(self, edit=None):
        self.edit = edit

    def __call__(self, command, **options):
        build = "paired" if command[0].endswith("payload/bin/qleisli") else "source"
        source = Path(next(argument for argument in command if argument.startswith("--module=")).split("=", 2)[2])
        text = source.read_text()
        j, k = (int(value) for value in text.split("phase[", 1)[1].split("]", 1)[0].split(", "))
        inverse = "turn_back(ctrl q)" in text
        report = run_report([[0, 0], [1.0, float(k)]], checker=build)
        digest = expected_phase(j, k, inverse)
        if self.edit is not None:
            report, digest = self.edit(build, (j, k, inverse), report, digest)
        return subprocess.CompletedProcess(command, 0 if report["outcome"] == "ok" else 1,
                                           json.dumps(report).encode(), json.dumps(trace(digest)).encode())


class Differential(unittest.TestCase):
    def run_compare(self, edit=None):
        return compare(Path("/default/qleisli"), Path("/checker"), Path("/payload"), runner=FakeCLIs(edit))

    def test_the_boundary_matches_the_rust_rule(self):
        for j, k, inverse, wide in [(1, 66, True, True), (1, 65, True, False), (2, 66, True, False),
                                    (2, 67, True, True), (0, 1069, True, False), (3, 1069, False, False),
                                    (2**31, 96, True, False), (2**31, 97, True, True)]:
            self.assertEqual(expected_phase(j, k, inverse) is not None, wide, (j, k, inverse))
        self.assertTrue(any(expected_phase(*case) for case in CASES)
                        and not all(expected_phase(*case) for case in CASES))

    def test_equal_results_and_exact_escalation_pass(self):
        rows = self.run_compare()
        counts = [int(expected_phase(*case) is not None) for case in CASES]
        self.assertEqual([row["phase_checks"] for row in rows], [dict(source=n, paired=n) for n in counts])

    def test_ordinary_ci_checks_the_same_cases_without_a_payload(self):
        def source_only(build, case, report, digest):
            self.assertEqual(build, "source")
            return report, digest

        rows = compare(Path("/default/qleisli"), Path("/checker"), runner=FakeCLIs(source_only))
        self.assertEqual([row["phase_checks"] for row in rows],
                         [dict(source=int(expected_phase(*case) is not None)) for case in CASES])

    def test_refuses_divergence_refusal_or_wrong_escalation(self):
        def amplitude(build, case, report, digest):
            if build == "paired" and case == (1, 66, True):
                report["result"]["amplitudes"][1][1] = -1.0
            return report, digest

        def refusal(build, case, report, digest):
            return (run_report(None, ok=False) if build == "paired" and case == (2, 67, True) else report), digest

        def missing(build, case, report, digest):
            return report, None if build == "source" else digest

        def extra(build, case, report, digest):
            return report, "f" * 64 if build == "paired" and digest is None else digest

        def substituted(build, case, report, digest):
            return report, "0" * 64 if build == "paired" and digest is not None else digest

        def source_refusal(build, case, report, digest):
            return (run_report(None, ok=False) if build == "source" else report), digest

        for edit, message in ((amplitude, "result differs"), (refusal, "paired build refused"),
                              (missing, "exact phase request"), (extra, "exact phase request"),
                              (substituted, "exact phase request"), (source_refusal, "source build refused")):
            with self.subTest(message=message), self.assertRaisesRegex(PacketError, message):
                self.run_compare(edit)


if __name__ == "__main__":
    unittest.main()
