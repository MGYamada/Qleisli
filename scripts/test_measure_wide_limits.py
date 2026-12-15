#!/usr/bin/env python3
"""Tests for the wide R∞ limit timings (D4, #823).

A fake payload plays the checker and the CLI: the checker refuses a frame over
the wire limit, and the CLI refuses to encode an adjoint past the cap.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import unittest

import measure_wide_limits as limits


def read_original(packet):
    _, product_size, mode_size = struct.unpack_from("<3I", packet, 4)
    body = packet[16 + product_size + mode_size:]
    return body[28:28 + struct.unpack_from("<6I", body, 4)[2]]


class FakePayload:
    def __init__(self, cli, kernel):
        self.cli, self.kernel = str(cli), str(kernel)
        self.calls = []
        self.flaky = None  # a workload name that changes its decision on the second call
        self.encode_past_cap = False
        self.edit_trace = None
        self.phase_digest = None
        self.during = None

    def reply(self, packet, lines, status):
        stdout = "\n".join(("qleisli.native-result 4", hashlib.sha256(packet).hexdigest(), *lines, "")).encode()
        return subprocess.CompletedProcess([], status, stdout, b"")

    def checker(self, packet):
        original = read_original(packet)
        if len(original) - (1 if original[0] == 1 else 10) > limits.MAX_WIRE_BYTES:
            return self.reply(packet, ("error", "limit"), 1)
        claim = "membership" if original[0] == 1 else "phase-computation"
        if claim == "phase-computation":
            self.phase_digest = hashlib.sha256(packet).hexdigest()
        if self.flaky == claim and sum(call[0] == self.kernel for call in self.calls) > 1:
            return self.reply(packet, ("error", "contract"), 1)
        return self.reply(packet, ("coefficient-checked", "2026", limits.VERSION, limits.COEFFICIENT_MODE,
                                   "inspection", "R_infty", claim), 0)

    def compiler(self, command, env):
        action = command[1]
        source = Path(next(arg for arg in command if arg.startswith("--module=main=")).split("=", 2)[2])
        exponent = int(re.search(r"phase\[1, (\d+)\]", source.read_text()).group(1))
        if action == "run" and exponent > limits.ADJOINT_CAP and not self.encode_past_cap:
            report = dict(command=action, outcome="error",
                          diagnostics=[dict(code="limit", message=limits.CAPACITY_MESSAGE)])
            return subprocess.CompletedProcess(command, 1, json.dumps(report).encode(), b"")
        report = dict(command=action, outcome="ok", diagnostics=[],
                      result=dict(coefficient_paradigm="R_infty", verification=dict(source_control_checked=True)))
        stderr = b""
        if "QLEISLI_VERIFICATION_TRACE" in env:
            requests = [dict(obligation=limits.COEFFICIENT_MODE, scope="inspection",
                             decision="coefficient-checked", request_sha256=self.phase_digest)]
            trace = dict(format="qleisli.verification-trace", version=1, product=limits.VERSION,
                         success=True, omitted=0, requests=requests)
            if self.edit_trace:
                self.edit_trace(trace)
            stderr = json.dumps(trace).encode()
        return subprocess.CompletedProcess(command, 0, json.dumps(report).encode(), stderr)

    def __call__(self, command, *, input, cwd, env, capture_output, timeout):
        command = [str(part) for part in command]
        self.calls.append(command)
        if self.during and len(self.calls) == 3:
            self.during()
        if command[0] == self.kernel:
            return self.checker(input)
        return self.compiler(command, env)


class WideLimitTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.payload = Path(temporary.name).resolve()
        (self.payload / "bin").mkdir()
        for name in ("qleisli", "qleisli-kernel"):
            path = self.payload / "bin" / name
            path.write_bytes(f"{name}\n".encode())
            path.chmod(0o755)
        self.host = FakePayload(self.payload / "bin/qleisli", self.payload / "bin/qleisli-kernel")

    def digests(self):
        return [hashlib.sha256((self.payload / "bin" / name).read_bytes()).hexdigest()
                for name in ("qleisli", "qleisli-kernel")]

    def measure(self, repetitions=2):
        return limits.check(self.payload, *self.digests(), repetitions=repetitions, runner=self.host)

    def test_the_limits_sit_at_the_wire_boundary(self):
        cap = limits.adjoint_cap()
        self.assertEqual(cap, limits.ADJOINT_CAP)
        self.assertEqual(len(limits.adjoint_wire(cap)), limits.MAX_WIRE_BYTES)
        self.assertEqual(len(limits.adjoint_wire(cap + 1)), limits.MAX_WIRE_BYTES + 1)
        self.assertEqual(len(limits.largest_wire()), limits.MAX_WIRE_BYTES)
        self.assertEqual(len(limits.largest_wire(1)), limits.MAX_WIRE_BYTES + 1)
        key = int(limits.largest_wire().split(b"\n")[2].split()[0])
        self.assertTrue(key % 2 == 1 and key < 1 << (limits.MAX_EXPONENT - 1))

    def test_a_consistent_payload_yields_the_full_report(self):
        report = self.measure()
        self.assertEqual((report["format"], report["version"]), ("qleisli.wide-limit-timings", 1))
        self.assertEqual(report["limits"]["adjoint_exponent_cap"], limits.ADJOINT_CAP)
        self.assertEqual(set(report["workloads"]), {name for name, *_ in limits.checker_workloads(limits.ADJOINT_CAP)}
                         | {name for name, *_ in limits.cli_workloads(limits.ADJOINT_CAP)})
        for workload in report["workloads"].values():
            self.assertEqual(len(workload["seconds"]), 2)
            self.assertGreaterEqual(workload["median_seconds"], 0)
        self.assertEqual(report["workloads"]["adjoint-run-past-cap"]["decision"]["diagnostic"]["code"], "limit")
        self.assertEqual(report["workloads"]["adjoint-run-at-cap"]["checked_phase_request_sha256"],
                         report["workloads"]["phase-computation-at-cap"]["request_sha256"])
        self.assertEqual(report["workloads"]["membership-one-byte-over"]["decision"]["payload"], ["limit"])
        # Every timed checker call reads the request on stdin; every CLI call names the payload's CLI.
        self.assertTrue(all(call[0] in (self.host.cli, self.host.kernel) for call in self.host.calls))

    def test_a_decision_must_not_change_between_repetitions(self):
        self.host.flaky = "membership"
        with self.assertRaisesRegex(ValueError, "membership-largest-wire: exit 1, error"):
            self.measure()

    def test_encoding_past_the_cap_is_refused(self):
        self.host.encode_past_cap = True
        with self.assertRaisesRegex(ValueError, "adjoint-run-past-cap: expected the limit refusal"):
            self.measure(repetitions=1)

    def test_the_run_at_the_cap_must_check_the_exact_adjoint(self):
        self.host.edit_trace = lambda trace: trace["requests"][0].update(request_sha256="ab" * 32)
        with self.assertRaisesRegex(ValueError, "adjoint-run-at-cap: the exact phase request"):
            self.measure(repetitions=1)

    def test_a_trace_with_omitted_requests_is_refused(self):
        self.host.edit_trace = lambda trace: trace.update(omitted=1)

        def execute(command, *, input, trace=False):
            env = {"QLEISLI_VERIFICATION_TRACE": "1"} if trace else {}
            return self.host.compiler(command, env)

        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(ValueError, "incomplete verification trace"):
            limits.measure_cli(self.host.cli, Path(work), "trace-test", "run", 66, "ok", 1, execute)

    def test_the_executables_are_bound_before_and_after(self):
        cli, kernel = self.digests()
        with self.assertRaisesRegex(ValueError, "differ from the expected bytes"):
            limits.check(self.payload, cli, "0" * 64, runner=self.host)
        with self.assertRaisesRegex(ValueError, "supply the externally recorded"):
            limits.check(self.payload, cli, "not a digest", runner=self.host)
        self.host.during = lambda: (self.payload / "bin/qleisli-kernel").write_bytes(b"replaced\n")
        with self.assertRaisesRegex(ValueError, "changed during the measurement"):
            limits.check(self.payload, cli, kernel, repetitions=1, runner=self.host)
        with self.assertRaisesRegex(ValueError, "at least once"):
            limits.check(self.payload, cli, kernel, repetitions=0, runner=self.host)


if __name__ == "__main__":
    unittest.main()
