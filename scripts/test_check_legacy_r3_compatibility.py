"""Regression tests for exact request bindings in the legacy R3 wire replay.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import unittest

from check_legacy_r3_compatibility import FIXTURE, ROOT, cases, encode, replay
from check_r3_gate_compatibility import SOURCE, contract, controlled_h, matrices


class LegacyR3ReplayTests(unittest.TestCase):
    kernel = Path("/installed/bin/qleisli-kernel")
    product = "0.3.2"
    mode = "--qirf-contract+R_3"

    def setUp(self):
        self.fixture = (ROOT / FIXTURE).read_bytes()
        self.cases = {case.name: case for case in cases(self.fixture)}

    def response(self, command, packet, lines, *, code=0, identity=None):
        digest = identity or hashlib.sha256(packet).hexdigest()
        frame = "\n".join(("qleisli.native-result 4", digest, *lines, "")).encode("ascii")
        return subprocess.CompletedProcess(command, code, frame, b"")

    def test_gate_contracts_cover_the_retained_sources(self):
        fixture = (ROOT / SOURCE).read_text(encoding="utf-8")
        self.assertEqual(set(re.findall(r"(?m)^pub unitary fn ([a-z_]+)\(", fixture)), set(matrices()))

    def test_gate_wire_preserves_exact_phase_and_port_order(self):
        bit = {"tag": "bit"}
        unit = {"tag": "unit"}
        signature = {"tag": "pair", "left": bit, "right": unit}
        port = {"token": 1, "wires": [5], "shape": {"bits": 1}}
        artifact = encode({"root": 0, "root_interface": {"input": signature, "output": signature},
                           "programs": [{"quantum_inputs": [port], "quantum_outputs": [3],
                                         "declared_effect": "unitary"}]})
        result = json.loads(contract(artifact, matrices()["controlled_scalar"]))
        self.assertEqual(result["signature"], signature)
        self.assertEqual(result["input"], port)
        self.assertEqual(result["output"], port | {"token": 3})
        self.assertEqual(result["matrix"]["entries"][3],
                         [{"numerator": "0", "denominator_bits": 0}, {"numerator": "1", "denominator_bits": 1},
                          {"numerator": "0", "denominator_bits": 0}, {"numerator": "1", "denominator_bits": 1}])
        self.assertNotEqual(controlled_h(2), controlled_h(4))

    def test_pins_the_fixture_to_the_published_reader(self):
        with self.assertRaisesRegex(ValueError, "legacy finite fixture differs"):
            list(cases(self.fixture + b"\n"))

    def test_acceptance_binds_the_original_bytes_and_exact_work(self):
        case = self.cases["exact-work"]
        prefix = b"QLR1" + struct.pack("<3I", 122, len(self.product), len(self.mode))
        prefix += self.product.encode("ascii") + self.mode.encode("ascii")
        original = (b"QLV1" + struct.pack("<2I", len(case.artifact), len(case.request))
                    + case.artifact + case.request)

        def execute(command, *, input):
            self.assertEqual(command, [self.kernel, "--verify-request"])
            envelope = b"QLV3" + struct.pack("<6I", 2026, 0, len(original), 0, 0, 0) + original
            self.assertEqual(input, prefix + envelope)
            return self.response(command, input, ("accepted", "2026", self.product, self.mode,
                                                   "inspection", "122", "1"))

        result = replay(self.kernel, self.product, self.mode, case, execute)
        self.assertEqual(result["response"]["payload"], ("122", "1"))

    def test_typed_refusal_must_match_the_old_reader(self):
        def execute(command, *, input):
            return self.response(command, input, ("error", "invalid_ir"), code=1)

        with self.assertRaisesRegex(ValueError, r"one-less-work: expected .*limit.*invalid_ir"):
            replay(self.kernel, self.product, self.mode, self.cases["one-less-work"], execute)

    def test_refusal_with_the_wrong_request_digest_fails(self):
        def execute(command, *, input):
            return self.response(command, input, ("error", "limit"), code=1, identity="0" * 64)

        with self.assertRaisesRegex(ValueError, "response protocol or request identity"):
            replay(self.kernel, self.product, self.mode, self.cases["one-less-work"], execute)


if __name__ == "__main__":
    unittest.main()
