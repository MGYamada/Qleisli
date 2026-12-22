"""End-to-end checks use original source, a fresh emitter and the real SDK."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock

from cases import CLI, EXAMPLES, ROOT, emit, ghz
from lower import lower, read_artifact
from qualify import check_ghz
from simulate import capacity, collect, select, simulate

HERE = Path(__file__).resolve().parent


class Boundary(unittest.TestCase):
    def test_no_fallback(self):
        sdk = Mock()
        sdk.has_target.return_value = False
        with self.assertRaisesRegex(ValueError, "unavailable"):
            select(sdk, "nvidia")
        sdk.set_target.assert_not_called()
        sdk.has_target.return_value = True
        actual = sdk.get_target.return_value
        actual.name, actual.simulator = "qpp-cpu", "qpp"
        with self.assertRaisesRegex(ValueError, "got qpp-cpu"):
            select(sdk, "stim")
        sdk.set_target.assert_called_once_with("stim")
        sdk.run.assert_not_called()
        sdk.sample.assert_not_called()

    def test_result_order(self):
        rows = [[True, False], [False, True], [True, False]]
        counts, samples = collect(rows, 2, 3, True)
        self.assertEqual(samples, ["10", "01", "10"])
        self.assertEqual(counts, Counter(samples))
        for width, shots in [(1, 3), (2, 4)]:
            with self.assertRaises(ValueError):
                collect(rows, width, shots, True)
        with self.assertRaisesRegex(ValueError, "non-binary"):
            collect([[2]], 1, 1, True)

    def test_impossible_dense_state(self):
        for target in ("qpp-cpu", "nvidia"):
            with self.assertRaisesRegex(ValueError, "memory"):
                capacity(target, 10000)
        capacity("stim", 10000)

    def test_copied_shots_do_not_pass(self):
        bad = dict(qubits=200, shots=2048, counts={"0"*200: 1024, "1"*200: 1024})
        with self.assertRaisesRegex(ValueError, "correlated"):
            check_ghz(bad, 100, 2, 2048)


class Integration(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.targets = ["qpp-cpu", "stim"]
        if os.getenv("QLEISLI_TEST_NVIDIA") == "1":
            self.targets.append("nvidia")

    def run_cli(self, path, *args):
        return subprocess.run([sys.executable, HERE / "simulate.py", path, *args],
                              capture_output=True, text=True, timeout=120)

    def check_case(self, name, expected, source=None, *, shots=4096, tolerance=.06,
                   clifford=True):
        path = emit(self.folder, name, source)
        doc = read_artifact(path)
        root = ROOT / "examples" / name if name in EXAMPLES else self.folder / name
        reference = subprocess.run([CLI, "run", root, "--format=json"], capture_output=True,
                                   check=True, text=True)
        rows = json.loads(reference.stdout)["result"]["distribution"]
        reference = {"".join(str(int(x)) for x in row["bits"]): row["probability"]
                     for row in rows if row["probability"] > 1e-12}
        self.assertEqual(reference.keys(), expected.keys())
        for key, probability in expected.items():
            self.assertAlmostEqual(reference[key], probability)
        for target in self.targets:
            with self.subTest(name=name, target=target):
                if not clifford and target == "stim":
                    with self.assertRaisesRegex(ValueError, "stim cannot"):
                        lower(doc, target)
                    continue
                tape = lower(doc, target)
                result = simulate(tape, 1, shots, False)
                self.assertNotIn("samples", result)
                self.assertEqual(set(result["counts"]), set(expected))
                self.assertEqual(sum(result["counts"].values()), shots)
                for key, probability in expected.items():
                    self.assertLess(abs(result["counts"][key] / shots - probability), tolerance)
                sample = simulate(tape, 1, 16, True)
                self.assertEqual(Counter(sample["samples"]), sample["counts"])
                self.assertTrue(set(sample["samples"]) <= set(expected))
                if os.getenv("QLEISLI_CUDAQ_RECORD"):
                    print(json.dumps(dict(case=name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                                          **result)), flush=True)

    def test_measurement(self):
        self.check_case("bell", {"00": .5, "11": .5})
        self.check_case("feedback", {"00": .5, "10": .5})
        self.check_case("reset", {"00": .5, "11": .5})
        self.check_case("conditional_reset", dict.fromkeys(["000", "011", "100", "110"], .25))
        self.check_case("logic", dict.fromkeys(["00100", "01100", "10001", "11011"], .25))
        self.check_case("discard", {"0": .5, "1": .5})
        self.check_case("reverse", {"010": 1}, shots=32)
        # Both qubits are live until measurement, exercising the fixed
        # projection on Stim as well as the per-shot path.
        self.check_case("projection", {"010": 1}, """use std::gate::x;
observe fn main() -> (Bit, Bit, Bit) {
    let a = x(init0());
    let b = init0();
    let u = measure_z(a);
    let v = measure_z(b);
    (v, u, v)
}""", shots=32)

    def test_general(self):
        p = (2 + math.sqrt(2)) / 4
        self.check_case("hth", {"0": p, "1": 1 - p}, shots=8192, tolerance=.04, clifford=False)
        self.check_case("inverse", {"0": 1}, shots=32, clifford=False)
        self.check_case("toffoli", {"111": 1}, shots=32, clifford=False)

    def test_repository_examples(self):
        self.check_case("protocols", dict.fromkeys(["001", "011", "101", "111"], .25))
        for name, expected in [
            ("bit_flip_code", "11000"), ("bernstein_vazirani", "10"),
            ("grover", "11"), ("phase_oracle", "1"), ("function_contracts", "101"),
            ("semantic_contracts", "101"),
        ]:
            self.check_case(name, {expected: 1}, shots=32)
        for name in ("phase_estimation", "iterative_phase_estimation", "operation_algorithms"):
            self.check_case(name, {"1001": 1}, shots=32, clifford=False)
        self.check_case("operation_contracts", {"11": 1}, shots=32, clifford=False)

    def test_unsupported_arm_is_checked_before_execution(self):
        source = """use std::gate::t;
observe fn main() -> Bit {
    let q = init0();
    let b = measure_z(init0());
    let r = if b { t(q) } else { q };
    measure_z(r)
}"""
        path = emit(self.folder, "guarded", source)
        result = self.run_cli(path, "--target", "stim")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("stim cannot execute t", result.stderr)
        self.assertIn("operations[", result.stderr)
        self.assertFalse(result.stdout)

    def test_basis_and_control_direction(self):
        for a in (0, 1):
            for b in (0, 1):
                for direction in ("none", "forward", "reverse"):
                    a_expr, b_expr = ("x(init0())" if i else "init0()" for i in (a, b))
                    aa, bb = a, b
                    ops = ""
                    if direction == "forward":
                        ops = "let (a, b) = cnot(a, b);"
                        bb ^= aa
                    if direction == "reverse":
                        ops = "let (b, a) = cnot(b, a);"
                        aa ^= bb
                    source = f"""use std::gate::x;
use std::gate::cnot;
observe fn main() -> (Bit, Bit) {{
    let a = {a_expr};
    let b = {b_expr};
    {ops}
    (measure_z(a), measure_z(b))
}}"""
                    self.check_case(f"basis{a}{b}{direction}", {f"{aa}{bb}": 1}, source, shots=32)

    def test_public_cli(self):
        path = emit(self.folder, "feedback")
        result = self.run_cli(path, "--target", "qpp-cpu", "--shots", "128", "--include-shots")
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertIs(output["trusted"], False)
        self.assertIs(output["experimental"], True)
        self.assertEqual(output["target"], "qpp-cpu")
        self.assertEqual(Counter(output["samples"]), output["counts"])
        self.assertEqual(len(output["samples"]), 128)
        self.assertEqual(set(output["counts"]), {"00", "10"})

    def test_invalid_inputs(self):
        bad = self.folder / "invalid"
        valid = emit(self.folder, "feedback")
        original = valid.read_bytes()
        for content in (b"OPENQASM 3;", b"{}", b"{", b"observe fn main() -> Unit { () }",
                        original.replace(b"finite-meaning-v1", b"unknown"),
                        original.replace(b'"evidence":0', b'"evidence":99')):
            self.assertNotEqual(content, original)
            bad.write_bytes(content)
            with self.assertRaises(ValueError):
                read_artifact(bad)
        hth = emit(self.folder, "hth")
        for args in ([], ["--target", "auto"], ["--target", "stim"],
                     ["--target", "qpp-cpu", "--copies", "0"],
                     ["--target", "stim", "--shots", "-1"]):
            result = self.run_cli(hth, *args)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)
            self.assertTrue(result.stderr)

    def test_multiple_copies(self):
        path = emit(self.folder, "ghz", ghz(100))
        tape = lower(read_artifact(path), "stim")
        check_ghz(simulate(tape, 2, 2048, False), 100, 2, 2048)
        result = simulate(tape, 2, 5, True)
        self.assertEqual(Counter(result["samples"]), result["counts"])
        for key in result["samples"]:
            self.assertEqual(len(key), 200)
            for group in (key[:100], key[100:]):
                self.assertEqual(len(set(group)), 1)


if __name__ == "__main__":
    unittest.main()
