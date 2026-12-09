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

from check_legacy_r3_compatibility import FIXTURE, ROOT, WORK, cases, encode, replay
from check_r3_gate_compatibility import SOURCE, contract, controlled_h, matrices

BOUNDARY = ("numerator-i128-maximum", "numerator-i128-minimum",
            "denominator-profile-maximum", "sparse-capacity-witness")
COEFFICIENT_CASES = ("negative-zero", "unreduced-dyadic", "numerator-outside-i128",
                     "denominator-outside-profile", "different-exact-coefficient", *BOUNDARY)


def legacy_profile(coefficient):
    """Test-side reading of the zeta8-dyadic-v1 coefficient rules; never an authority."""
    text, bits = coefficient["numerator"], coefficient["denominator_bits"]
    digits = text.removeprefix("-")
    if not re.fullmatch(r"[0-9]+", digits) or (digits.startswith("0") and text != "0") or len(text) > 40:
        return False
    value = int(text)
    return (-(2 ** 127) <= value < 2 ** 127 and 0 <= bits <= 126
            and (bits == 0 if value == 0 else bits == 0 or value % 2 == 1))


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

    def changed_entries(self, name):
        pure = json.loads(self.cases["pure-leaf-rectangular-plus-all-rows"].request)["matrix"]["entries"]
        case = self.cases[name]
        self.assertEqual(case.artifact, self.cases["pure-leaf-rectangular-plus-all-rows"].artifact)
        entries = json.loads(case.request)["matrix"]["entries"]
        self.assertEqual(len(entries), len(pure))
        return [entry for entry, original in zip(entries, pure, strict=True) if entry != original]

    def test_coefficient_cases_split_at_the_legacy_profile(self):
        for name in COEFFICIENT_CASES:
            with self.subTest(name):
                [entry] = self.changed_entries(name)
                admitted = all(legacy_profile(coefficient) for coefficient in entry)
                self.assertEqual(self.cases[name].payload, ("contract",) if admitted else ("invalid_ir",))
                self.assertEqual(self.cases[name].budget, WORK)
        for name in BOUNDARY:
            self.assertEqual(self.cases[name].payload, ("contract",))

    def test_boundary_cases_pin_the_legacy_envelope(self):
        def first(name):
            [entry] = self.changed_entries(name)
            return entry[0]

        self.assertEqual(first("numerator-i128-maximum"), {"numerator": str(2 ** 127 - 1), "denominator_bits": 0})
        self.assertEqual(first("numerator-i128-minimum"), {"numerator": str(-(2 ** 127)), "denominator_bits": 0})
        self.assertEqual(len(first("numerator-i128-minimum")["numerator"]), 40)
        self.assertEqual(first("denominator-profile-maximum"), {"numerator": "1", "denominator_bits": 126})
        [witness] = self.changed_entries("sparse-capacity-witness")
        a, b, c, d = (int(coefficient["numerator"]) for coefficient in witness)
        self.assertEqual((a, b, c, d), (0, 2 ** 62, 0, 2 ** 62))
        self.assertTrue(all(coefficient["denominator_bits"] == 0 for coefficient in witness))
        # The canonical sparse basis coordinate b + d leaves signed 64-bit storage.
        self.assertGreater(b + d, 2 ** 63 - 1)

    def test_boundary_admission_must_reach_exact_comparison(self):
        for name in BOUNDARY:
            for refusal in ("invalid_ir", "limit"):
                with self.subTest(name=name, refusal=refusal):
                    def narrowed(command, *, input, refusal=refusal):
                        return self.response(command, input, ("error", refusal), code=1)

                    with self.assertRaisesRegex(ValueError, rf"{name}: expected .*contract.*{refusal}"):
                        replay(self.kernel, self.product, self.mode, self.cases[name], narrowed)

            def compared(command, *, input):
                return self.response(command, input, ("error", "contract"), code=1)

            result = replay(self.kernel, self.product, self.mode, self.cases[name], compared)
            self.assertEqual(result["response"]["payload"], ("contract",))

    def test_refusal_with_the_wrong_request_digest_fails(self):
        def execute(command, *, input):
            return self.response(command, input, ("error", "limit"), code=1, identity="0" * 64)

        with self.assertRaisesRegex(ValueError, "response protocol or request identity"):
            replay(self.kernel, self.product, self.mode, self.cases["one-less-work"], execute)


if __name__ == "__main__":
    unittest.main()
