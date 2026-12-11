#!/usr/bin/env python3
"""Tests for the exact Clifford+T gate replay against the legacy and candidate readers.

A fake host plays the compiler and both native readers. Each reader accepts a
gate contract exactly when it requests the gate's own matrix, so the tests can
make one reader drift and check that the replay refuses.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

import check_r3_gate_compatibility as gates
from check_legacy_r3_compatibility import PRODUCTS

UNIT = {"tag": "unit"}


def bits(matrix):
    return len(matrix).bit_length() - 1


def artifact(name):
    signature = UNIT
    for _ in range(bits(gates.matrices()[name])):
        signature = {"tag": "pair", "left": {"tag": "bit"}, "right": signature}
    port = {"token": 1, "wires": [2], "shape": {"bits": bits(gates.matrices()[name])}}
    return gates.encode({"gate": name, "root": 0, "root_interface": {"input": signature, "output": signature},
                         "programs": [{"quantum_inputs": [port], "quantum_outputs": [3],
                                       "declared_effect": "unitary"}]})


def read_request(packet):
    """(product, mode, original) of a QLR1 verification request."""
    _, product_size, mode_size = struct.unpack_from("<3I", packet, 4)
    product = packet[16:16 + product_size].decode()
    mode = packet[16 + product_size:16 + product_size + mode_size].decode()
    body = packet[16 + product_size + mode_size:]
    assert body[:4] == b"QLV3"
    original_size = struct.unpack_from("<6I", body, 4)[2]
    return product, mode, body[28:28 + original_size]


class FakeHost:
    """The compiler emits each gate; a reader accepts exactly the gate's own matrix."""

    def __init__(self, cli, readers):
        self.cli, self.readers = cli, readers
        self.drift = {}  # product -> function(name, variant matrix, exact) -> accepted
        self.zeta16 = {}  # product -> overridden (status, lines)
        self.stderr = b""
        self.emit_fails = False
        self.calls = []
        self.during = None

    def reply(self, packet, lines, code):
        digest = hashlib.sha256(packet).hexdigest()
        stdout = "\n".join(("qleisli.native-result 4", digest, *lines, "")).encode()
        return subprocess.CompletedProcess([], code, stdout, self.stderr)

    def __call__(self, command, *, input=None, **options):
        self.calls.append(command)
        if self.during:
            self.during()
            self.during = None
        if command[0] == self.cli:
            name = command[2].removeprefix("--entry=main::")
            output = Path(command[-1].removeprefix("--output="))
            output.write_bytes(artifact(name))
            outcome = "error" if self.emit_fails else "ok"
            report = dict(format="qleisli.result", version=1, command="emit-proposal", outcome=outcome)
            return subprocess.CompletedProcess(command, int(self.emit_fails), json.dumps(report).encode(), b"")
        product = {path: product for product, path in self.readers.items()}[command[0]]
        requested, mode, original = read_request(input)
        assert requested == product
        if mode == gates.COEFFICIENT_MODE:
            tag = original[0]
            status, lines = self.zeta16.get(product, {}).get(tag) or (
                (1, ("error", "coefficient_domain")) if tag == 0
                else (0, ("coefficient-checked", "2026", product, mode, "inspection", "R_infty", "membership")))
            return self.reply(input, lines, status)
        artifact_size, contract_size = struct.unpack_from("<2I", original, 4)
        proposal = json.loads(original[12:12 + artifact_size])
        requested_matrix = json.loads(original[12 + artifact_size:12 + artifact_size + contract_size])["matrix"]
        name = proposal["gate"]
        exact = json.loads(gates.contract(original[12:12 + artifact_size], gates.matrices()[name]))["matrix"]
        accepted = requested_matrix == exact
        if product in self.drift:
            accepted = self.drift[product](name, requested_matrix, exact)
        if accepted:
            return self.reply(input, ("accepted", "2026", product, mode, "inspection", "96", "1"), 0)
        return self.reply(input, ("error", "contract"), 1)


class GateReplayTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.paths = {}
        for name in ("qleisli", "legacy-kernel", "candidate-kernel"):
            path = root / name
            path.write_bytes(f"{name} bytes\n".encode())
            self.paths[name] = path
        cli = self.paths["qleisli"].resolve()
        self.host = FakeHost(cli, {PRODUCTS[0]: self.paths["legacy-kernel"].resolve(),
                                   PRODUCTS[1]: self.paths["candidate-kernel"].resolve()})

    def inputs(self):
        return [(self.paths[name], hashlib.sha256(self.paths[name].read_bytes()).hexdigest())
                for name in ("qleisli", "legacy-kernel", "candidate-kernel")]

    def run_check(self):
        return gates.check(*self.inputs(), runner=self.host)

    def test_matching_readers_yield_the_full_report(self):
        report = self.run_check()
        self.assertEqual((report["format"], report["version"]), ("qleisli.r3-gate-compatibility", 1))
        self.assertEqual(set(report["cases"]), set(gates.matrices()))
        self.assertEqual(report["source"]["path"], gates.SOURCE)
        for name, case in report["cases"].items():
            variants = {"exact", "negated-global-phase"}
            if name in ("cnot_gate", "controlled_scalar", "controlled_h_with_reference"):
                variants.add({"cnot_gate": "swapped-control", "controlled_scalar": "erased-relative-phase",
                              "controlled_h_with_reference": "acted-on-reference"}[name])
            self.assertEqual(set(case["decisions"]), variants, name)
            for variant, decision in case["decisions"].items():
                self.assertEqual(set(decision["modes"]), set(gates.MODES))
                for replies in decision["modes"].values():
                    payloads = {replies[product]["response"]["payload"] for product in PRODUCTS}
                    self.assertEqual(payloads, {("96", "1") if variant == "exact" else ("contract",)})
        outside = report["outside_r3"]["decisions"]
        self.assertEqual(outside["R_3"][PRODUCTS[1]]["response"]["payload"], ("coefficient_domain",))
        self.assertEqual(outside["R_infty"][PRODUCTS[0]]["response"]["payload"], ("R_infty", "membership"))
        # Every reader call ran in the replay's own work directory with a fixed environment.
        self.assertTrue(all(call[1] in ("--verify-request", "emit-proposal") for call in self.host.calls))

    def test_a_reader_that_accepts_a_changed_matrix_is_refused(self):
        changed = {
            "negated-global-phase": gates.negate(gates.matrices()["cnot_gate"]),
            "swapped-control": gates.permutation((0, 1, 3, 2)),
        }
        for variant, matrix in changed.items():
            with self.subTest(variant):
                drifted = json.loads(gates.contract(artifact("cnot_gate"), matrix))["matrix"]
                self.host.drift = {PRODUCTS[1]: lambda name, requested, exact: requested in (exact, drifted)}
                with self.assertRaisesRegex(ValueError, rf"cnot_gate {variant} 0\.3\.2 --qirf-contract: "
                                                        "unexpected native reply"):
                    self.run_check()

    def test_a_reader_that_refuses_an_exact_gate_is_refused(self):
        self.host.drift = {PRODUCTS[0]: lambda name, requested, exact: requested == exact and name != "t_gate"}
        with self.assertRaisesRegex(ValueError, r"t_gate exact 0\.3\.1 --qirf-contract: unexpected native reply"):
            self.run_check()

    def test_readers_must_report_the_same_work(self):
        original = self.host.reply

        def candidate_work(packet, lines, code):
            if lines[:1] == ("accepted",) and lines[2] == PRODUCTS[1]:
                lines = (*lines[:-2], "97", "1")
            return original(packet, lines, code)

        self.host.reply = candidate_work
        with self.assertRaisesRegex(ValueError, "legacy and candidate decisions differ"):
            self.run_check()

    def test_the_zeta16_scalar_keeps_its_domain_split(self):
        self.host.zeta16 = {PRODUCTS[0]: {0: (0, ("coefficient-checked", "2026", PRODUCTS[0], gates.COEFFICIENT_MODE,
                                                  "inspection", "R_3", "membership"))}}
        with self.assertRaisesRegex(ValueError, r"0\.3\.1 R_3 zeta16: unexpected native reply"):
            self.run_check()

    def test_executables_are_bound_before_and_after_the_replay(self):
        inputs = self.inputs()
        wrong = [inputs[0], (inputs[1][0], "0" * 64), inputs[2]]
        with self.assertRaisesRegex(ValueError, "differs from the expected bytes"):
            gates.check(*wrong, runner=self.host)
        with self.assertRaisesRegex(ValueError, "expected distinct compiler and native readers"):
            gates.check(inputs[0], inputs[1], inputs[1], runner=self.host)
        self.host.during = lambda: self.paths["candidate-kernel"].write_bytes(b"replaced\n")
        with self.assertRaisesRegex(ValueError, "gate replay executable changed"):
            gates.check(*inputs, runner=self.host)

    def test_emission_and_stderr_failures_are_refused(self):
        self.host.emit_fails = True
        with self.assertRaisesRegex(ValueError, "could not emit the original gate identity_gate"):
            self.run_check()
        self.host.emit_fails = False
        self.host.stderr = b"warning\n"
        with self.assertRaisesRegex(ValueError, "unexpected native reply"):
            self.run_check()

    def test_the_contract_keeps_the_gate_type_and_matrix_size(self):
        with self.assertRaisesRegex(ValueError, "matrix dimensions differ"):
            gates.contract(artifact("cnot_gate"), gates.matrices()["t_gate"])
        changed = json.loads(artifact("t_gate"))
        changed["programs"][0]["declared_effect"] = "instrument"
        with self.assertRaisesRegex(ValueError, "expected a unitary gate proposal"):
            gates.contract(gates.encode(changed), gates.matrices()["t_gate"])
        self.assertEqual(gates.negate(gates.negate(gates.matrices()["hadamard_gate"])),
                         gates.matrices()["hadamard_gate"])


if __name__ == "__main__":
    unittest.main()
