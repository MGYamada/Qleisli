"""Regressions for native reply checks in the packaged wide-phase preflight.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import hashlib
from pathlib import Path
import struct
import subprocess
import unittest

from check_v032_wide_package import coefficient_probes, compatibility_reply, phase_request


class CoefficientProbeTests(unittest.TestCase):
    kernel = Path("/installed/bin/qleisli-kernel")

    def runner(self, *, word_reader=False, wrong_identity=False):
        def execute(command, *, input):
            self.assertEqual(command, [self.kernel, "--verify-request"])
            header = b"QLR1" + struct.pack("<3I", 20_000_000, 5, 19) + b"0.3.2--coefficient-check"
            self.assertTrue(input.startswith(header))
            packet = input[len(header):]
            self.assertEqual(packet[:4], b"QLV3")
            edition, scope, length, graph, caller, indices = struct.unpack_from("<6I", packet, 4)
            self.assertEqual((edition, scope, length, graph, caller, indices),
                             (2026, 0, len(packet) - 28, 0, 0, 0))
            tag, wire = packet[28:29], packet[29:]
            fields = wire.decode("ascii").splitlines()
            self.assertEqual(fields[:2], ["rinfty-sparse-v1", "1"])
            self.assertEqual(len(fields), 3)
            row = fields[2]
            identity = hashlib.sha256(input).hexdigest()
            if wrong_identity and row == "36893488147419103231 66 -1 0":
                identity = "0" * 64
            prefix = f"qleisli.native-result 4\n{identity}\n"
            error = {
                "01 66 1 0": "format",
                "1 1000001 1 0": "limit",
            }.get(row)
            if row == "1 66 1 0" and tag == b"\0":
                error = "coefficient_domain"
            if (word_reader or tag == b"\0") and int(row.split()[0]) >= 2**64:
                error = "limit"
            if error:
                return subprocess.CompletedProcess(command, 1, (prefix + f"error\n{error}\n").encode(), b"")
            self.assertIn(row, ("1 3 1 0", "1 66 1 0", "18446744073709551615 66 1 0",
                                "18446744073709551617 66 1 0", "36893488147419103231 66 -1 0",
                                "1361129467683753853853498429727072845825 136 -1 0"))
            domain = "R_infty" if tag == b"\1" else "R_3"
            answer = f"coefficient-checked\n2026\n0.3.2\n--coefficient-check\ninspection\n{domain}\nmembership\n"
            return subprocess.CompletedProcess(command, 0, (prefix + answer).encode(), b"")

        return execute

    def test_requires_the_exact_wide_admission_and_the_legacy_refusal(self):
        results = coefficient_probes(self.kernel, self.runner())
        self.assertEqual(len(results), 10)
        self.assertEqual(results["reflected-65-bit"]["response"]["payload"], ("R_infty", "membership"))
        self.assertEqual(results["word-outside-r3"]["response"]["payload"], ("coefficient_domain",))
        self.assertEqual(results["reflected-r3-word-limit"]["response"]["payload"], ("limit",))

    def test_word_reader_does_not_qualify_by_passing_the_controls(self):
        with self.assertRaisesRegex(ValueError, "reflected-65-bit: exit 1, error.*limit"):
            coefficient_probes(self.kernel, self.runner(word_reader=True))

    def test_wrong_request_identity_does_not_qualify(self):
        with self.assertRaisesRegex(ValueError, "reflected-65-bit: native response protocol or request identity"):
            coefficient_probes(self.kernel, self.runner(wrong_identity=True))


    def test_wrong_product_refusal_cannot_be_reported_as_a_capacity_limit(self):
        packet = phase_request(product="0.3.1")

        def run(command, *, input):
            self.assertEqual(command, [self.kernel, "--verify-request"])
            self.assertEqual(input, packet)
            header = b"qleisli.native-result 4\n" + hashlib.sha256(input).hexdigest().encode("ascii")
            return subprocess.CompletedProcess(command, 1, header + b"\nerror\nlimit\n", b"")

        with self.assertRaisesRegex(ValueError, "expected .*version.*limit"):
            compatibility_reply(self.kernel, packet, "0.3.1", ("version",), run)


if __name__ == "__main__":
    unittest.main()
