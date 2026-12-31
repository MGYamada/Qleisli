"""Regressions for native reply checks in the packaged wide-phase preflight.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check_v032_wide_package
from check_v032_wide_package import (
    LEGACY_VERSION, LEGACY_WIRES, REFLECTED, VERSION, coefficient_probes, compatibility_probes,
    compatibility_reply, membership_request, phase_request,
)


class CoefficientProbeTests(unittest.TestCase):
    kernel = Path("/installed/bin/qleisli-kernel")

    def runner(self, *, word_reader=False, wrong_identity=False, product=VERSION, reply=None):
        def execute(command, *, input):
            self.assertEqual(command, [self.kernel, "--verify-request"])
            header = b"QLR1" + struct.pack("<3I", 20_000_000, 5, 19) + product.encode() + b"--coefficient-check"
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
            answer = f"coefficient-checked\n2026\n{reply or product}\n--coefficient-check\ninspection\n{domain}\nmembership\n"
            return subprocess.CompletedProcess(command, 0, (prefix + answer).encode(), b"")

        return execute

    def test_requires_the_exact_wide_admission_and_the_legacy_refusal(self):
        results = coefficient_probes(self.kernel, self.runner())
        self.assertEqual(len(results), 10)
        self.assertEqual(results["reflected-65-bit"]["response"]["payload"], ("R_infty", "membership"))
        self.assertEqual(results["word-outside-r3"]["response"]["payload"], ("coefficient_domain",))
        self.assertEqual(results["reflected-r3-word-limit"]["response"]["payload"], ("limit",))

    def test_requests_and_replies_use_the_selected_release(self):
        for version in ("0.3.3", "0.3.4", "0.3.5", "0.3.6"):
            results = coefficient_probes(self.kernel, self.runner(product=version), version=version)
            packet = membership_request(REFLECTED, version)
            self.assertNotEqual(packet, membership_request(REFLECTED, "0.3.2"))
            self.assertEqual(results["reflected-65-bit"]["request_sha256"], hashlib.sha256(packet).hexdigest())
            with self.assertRaisesRegex(ValueError, "packaged coefficient probes failed"):
                coefficient_probes(self.kernel, self.runner(product=version, reply="0.3.2"), version=version)
        with self.assertRaisesRegex(ValueError, "unsupported packaged"):
            check_v032_wide_package.check(None, None, None, version="0.3.7")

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


ZETA16_R3 = b"rinfty-sparse-v1\n1\n1 4 1 0\n"
IDENTITY = "SHA-256 differs from the packaged checker"
REFUSAL = f"cannot use the bundled Lean checker ({IDENTITY}); reinstall the matching package"


def decode_request(packet):
    """Return the product, mode and original payload of a coefficient request."""
    budget, product_length, mode_length = struct.unpack_from("<3I", packet, 4)
    product = packet[16:16 + product_length].decode("ascii")
    mode = packet[16 + product_length:16 + product_length + mode_length].decode("ascii")
    body = packet[16 + product_length + mode_length:]
    edition, scope, length = struct.unpack_from("<3I", body, 4)
    if packet[:4] != b"QLR1" or body[:4] != b"QLV3" or (edition, scope, budget) != (2026, 0, 20_000_000):
        raise AssertionError("unexpected compatibility request framing")
    return product, mode, body[28:28 + length]


def reader_decision(reader_product, wide, product, original):
    """A word or wide reader of the canonical `rinfty-sparse-v1` scalar wire."""
    if product != reader_product:
        return ("version",)
    if original[0] == 3:
        return ("R_infty", "phase-computation")
    rows = [row.split() for row in original[1:].decode("ascii").splitlines()[2:]]
    if not wide and any(int(row[0]) >= 2**64 for row in rows):
        return ("limit",)
    if original[0] == 0:
        return ("coefficient_domain",) if any(int(row[1]) > 3 for row in rows) else ("R_3", "membership")
    return ("R_infty", "membership")


class CompatibilityMatrixTests(unittest.TestCase):
    """Fake 0.3.1 and 0.3.2 readers supply replies; check_v032_wide_package makes every decision."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name).resolve()
        self.payload, self.work = root / "payload", root / "work"
        (self.payload / "bin").mkdir(parents=True)
        (self.payload / "bin/qleisli").write_bytes(b"paired 0.3.2 cli\n")
        (self.payload / "bin/qleisli-kernel").write_bytes(b"paired 0.3.2 wide checker\n")
        self.kernel = self.payload / "bin/qleisli-kernel"
        self.legacy = root / "legacy/qleisli-kernel"
        self.legacy.parent.mkdir()
        self.legacy.write_bytes(b"published 0.3.1 word checker\n")
        (self.work / "project/src").mkdir(parents=True)
        (self.work / "project/src/main.qli").write_text("pub unitary fn undo(q: Q<Bit>) -> Q<Bit> { q }\n")
        self.readers = {self.legacy: (LEGACY_VERSION, False), self.kernel: (VERSION, True)}
        self.decisions = {}
        self.statuses = {}
        self.stderr = set()
        self.mixed = {}
        self.mixed_kernels = []

    def execute(self, command, *, trace=False, overrides=None, input=None):
        executable = command[0]
        if executable in self.readers:
            self.assertEqual((command[1:], trace, overrides), (["--verify-request"], False, None))
            product, mode, original = decode_request(input)
            self.assertEqual(mode, "--coefficient-check")
            decision = self.decisions.get((executable, input)) or reader_decision(
                *self.readers[executable], product, original)
            prefix = f"qleisli.native-result 4\n{hashlib.sha256(input).hexdigest()}\n"
            if len(decision) == 1:
                status, answer = 1, f"error\n{decision[0]}\n"
            else:
                status = 0
                answer = (f"coefficient-checked\n2026\n{product}\n--coefficient-check\ninspection\n"
                          + "".join(f"{field}\n" for field in decision))
            status = self.statuses.get((executable, input), status)
            stderr = b"warning\n" if (executable, input) in self.stderr else b""
            return subprocess.CompletedProcess(command, status, (prefix + answer).encode(), stderr)
        mixed = self.work / "mixed/bin"
        self.assertEqual(executable, mixed / "qleisli")
        action = command[1]
        self.assertIn(action, ("check", "run"))
        self.assertTrue(trace)
        self.assertEqual(overrides, {"PATH": str(self.payload / "bin"),
                                     "QLEISLI_KERNEL": str(self.payload / "bin/qleisli-kernel")})
        self.assertIn(f"--module=main={self.work / 'project/src/main.qli'}", command)
        self.mixed_kernels.append((mixed / "qleisli-kernel").read_bytes())
        change = self.mixed.get(action, {})
        diagnostic = dict(code="kernel", message=change.get("message", REFUSAL)) | change.get("diagnostic", {})
        report = dict(format="qleisli.result", version=1, command=action, outcome="error", result=None,
                      diagnostics=[diagnostic]) | change.get("report", {})
        for key in change.get("drop", ()):
            del report[key]
        trace_record = dict(format="qleisli.verification-trace", version=1, product=self.readers[self.kernel][0],
                            success=False, requests=[], omitted=0) | change.get("trace", {})
        return subprocess.CompletedProcess(command, change.get("returncode", 1), json.dumps(report).encode(),
                                           json.dumps(trace_record).encode())

    def probe(self):
        shutil.rmtree(self.work / "mixed", ignore_errors=True)  # Each run assembles its own mixed install.
        return compatibility_probes(self.payload, self.kernel, self.legacy, self.work, self.execute)

    def test_v033_uses_the_selected_reader_and_rejects_old_trace(self):
        self.check_selected_reader("0.3.3")

    def test_v034_uses_the_selected_reader_and_rejects_old_trace(self):
        self.check_selected_reader("0.3.4")

    def test_v035_uses_the_selected_reader_and_rejects_old_trace(self):
        self.check_selected_reader("0.3.5")

    def test_v036_uses_the_selected_reader_and_rejects_old_trace(self):
        self.check_selected_reader("0.3.6")

    def check_selected_reader(self, version):
        self.readers[self.kernel] = (version, True)
        report = compatibility_probes(self.payload, self.kernel, self.legacy, self.work, self.execute,
                                      version=version)
        self.assertEqual(report["observed_read_profiles"],
                         {"0.3.1": ["word_u64"], version: ["word_u64", "wide_gmp"]})
        shutil.rmtree(self.work / "mixed")
        self.mixed["run"] = dict(trace=dict(product=VERSION))
        with self.assertRaisesRegex(ValueError, "mixed checker run"):
            compatibility_probes(self.payload, self.kernel, self.legacy, self.work, self.execute,
                                 version=version)

    def test_reports_both_readers_and_the_refused_mixed_install(self):
        report = self.probe()
        wires = sorted(path.name for path in LEGACY_WIRES.glob("*.wire"))
        self.assertEqual(len(wires), 14)
        self.assertEqual(report["legacy_kernel_sha256"], hashlib.sha256(self.legacy.read_bytes()).hexdigest())
        self.assertEqual((report["native_protocol"], report["wire_profile"]),
                         ("qleisli.native-result 4", "rinfty-sparse-v1"))
        self.assertEqual(report["observed_read_profiles"],
                         {LEGACY_VERSION: ["word_u64"], VERSION: ["word_u64", "wide_gmp"]})
        self.assertEqual(set(report["readers"]), {LEGACY_VERSION, VERSION})
        for product, wide in ((LEGACY_VERSION, ("limit",)), (VERSION, ("R_infty", "membership"))):
            reader = report["readers"][product]
            with self.subTest(product=product):
                self.assertEqual(sorted(reader["retained"]), wires)
                for name, row in reader["retained"].items():
                    self.assertEqual(row["wire_sha256"],
                                     hashlib.sha256((LEGACY_WIRES / name).read_bytes()).hexdigest())
                    self.assertEqual(row["response"]["payload"], ("R_infty", "membership"))
                    self.assertEqual(row["response"]["context"]["product"], product)
                self.assertEqual(reader["r3_domain_refusal"]["response"]["payload"], ("coefficient_domain",))
                self.assertEqual(reader["wrong_product"]["response"]["payload"], ("version",))
                self.assertEqual(reader["reflected_phase"]["response"]["payload"], wide)
        self.assertEqual(set(report["mixed_checker"]), {"check", "run"})
        for action, refusal in report["mixed_checker"].items():
            self.assertEqual((refusal["code"], refusal["native_requests"]), ("kernel", 0))
            self.assertIn(IDENTITY, refusal["message"])
        # Both mixed runs saw the published checker beside an otherwise unchanged 0.3.2 payload.
        self.assertEqual(self.mixed_kernels, [self.legacy.read_bytes()] * 2)
        self.assertEqual((self.payload / "bin/qleisli-kernel").read_bytes(), b"paired 0.3.2 wide checker\n")

    def test_reader_decisions_that_break_the_matrix_reject(self):
        retained = (LEGACY_WIRES / "phase-negative.wire").read_bytes()
        cases = [
            ("0.3.1 accepts the 65-bit wire", self.legacy, membership_request(REFLECTED, LEGACY_VERSION),
             ("R_infty", "membership"), r"expected \('limit',\) for 0\.3\.1"),
            ("0.3.2 refuses the 65-bit wire", self.kernel, membership_request(REFLECTED, VERSION),
             ("limit",), r"expected \('R_infty', 'membership'\) for 0\.3\.2"),
        ]
        for reader, (product, _) in self.readers.items():
            other = VERSION if product == LEGACY_VERSION else LEGACY_VERSION
            escaped, other_escaped = product.replace(".", r"\."), other.replace(".", r"\.")
            for error in ("limit", "format"):
                cases.append((f"{product} refuses a retained wire with {error}", reader,
                              membership_request(retained, product), (error,),
                              rf"expected \('R_infty', 'membership'\) for {escaped}"))
                cases.append((f"{product} answers {error} for {other}", reader, phase_request(product=other),
                              (error,), rf"expected \('version',\) for {other_escaped}"))
            cases.append((f"{product} accepts zeta16 at level 3", reader,
                          membership_request(ZETA16_R3, product, tag=0), ("R_3", "membership"),
                          rf"expected \('coefficient_domain',\) for {escaped}"))
        for label, reader, packet, decision, message in cases:
            with self.subTest(label), self.assertRaisesRegex(ValueError, message):
                self.decisions = {(reader, packet): decision}
                self.probe()
        self.decisions = {}
        packet = membership_request(retained, LEGACY_VERSION)
        with self.subTest("stderr"), self.assertRaisesRegex(ValueError, r"expected \('R_infty', 'membership'\)"):
            self.stderr = {(self.legacy, packet)}
            self.probe()
        self.stderr = set()
        # The reply payload is right, but the exit status contradicts it.
        for label, reader, packet, status, message in (
            ("0.3.1 admits a retained wire with exit 1", self.legacy, membership_request(retained, LEGACY_VERSION),
             1, r"expected \('R_infty', 'membership'\) for 0\.3\.1, got exit 1"),
            ("0.3.2 admits the 65-bit wire with exit 2", self.kernel, membership_request(REFLECTED, VERSION),
             2, r"expected \('R_infty', 'membership'\) for 0\.3\.2, got exit 2"),
            ("0.3.1 refuses the 65-bit wire with exit 0", self.legacy, membership_request(REFLECTED, LEGACY_VERSION),
             0, r"expected \('limit',\) for 0\.3\.1, got exit 0"),
            ("0.3.2 refuses zeta16 at level 3 with exit 2", self.kernel,
             membership_request(ZETA16_R3, VERSION, tag=0), 2,
             r"expected \('coefficient_domain',\) for 0\.3\.2, got exit 2"),
        ):
            with self.subTest(label), self.assertRaisesRegex(ValueError, message):
                self.statuses = {(reader, packet): status}
                self.probe()

    def test_an_empty_retained_corpus_rejects(self):
        empty = self.work / "empty-corpus"
        empty.mkdir()
        with (patch.object(check_v032_wide_package, "LEGACY_WIRES", empty),
              self.assertRaisesRegex(ValueError, "historical scalar corpus is empty")):
            self.probe()

    def test_mixed_install_regressions_reject(self):
        identity = "did not report the packaged checker identity mismatch"
        native = "did not fail before native verification"
        for action in ("check", "run"):
            other = "run" if action == "check" else "check"
            refusal = f"did not return the expected {action} refusal"
            for label, change, message in (
                ("native request", dict(trace=dict(requests=[dict(request_sha256="0" * 64)])), native),
                ("successful trace", dict(trace=dict(success=True)), native),
                ("legacy trace product", dict(trace=dict(product=LEGACY_VERSION)), native),
                ("omitted requests", dict(trace=dict(omitted=1)), native),
                ("boolean trace version", dict(trace=dict(version=True)), native),
                ("no identity mismatch", dict(message="cannot use the bundled Lean checker (unreadable); "
                                                      "reinstall the matching package"), identity),
                ("other packaged checker failure",
                 dict(message="cannot use the bundled Lean checker (the packaged checker is not executable); "
                              "reinstall the matching package"), identity),
                ("no repair", dict(message=f"cannot use the bundled Lean checker ({IDENTITY})"), identity),
                ("other diagnostic code", dict(diagnostic=dict(code="internal")), identity),
                ("exit 0", dict(returncode=0), refusal),
                ("exit 2", dict(returncode=2), refusal),
                ("success outcome", dict(report=dict(outcome="success")), refusal),
                ("non-null result", dict(report=dict(result=dict(accepted=True))), refusal),
                ("missing result", dict(drop=("result",)), refusal),
                ("other command", dict(report=dict(command=other)), refusal),
                ("boolean report version", dict(report=dict(version=True)), refusal),
                ("two diagnostics", dict(report=dict(diagnostics=[dict(code="kernel", message=REFUSAL)] * 2)),
                 refusal),
                ("no diagnostics", dict(report=dict(diagnostics=[])), refusal),
            ):
                with self.subTest(action=action, change=label), self.assertRaisesRegex(ValueError, message):
                    self.mixed = {action: change}
                    self.probe()


if __name__ == "__main__":
    unittest.main()
