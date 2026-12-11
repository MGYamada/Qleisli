#!/usr/bin/env python3
"""Tests for the wide phase cross check's exact expectations and tool handling.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

from fractions import Fraction
from pathlib import Path
import stat
import sys
import tempfile
import unittest

import check_wide_phase_cross as cross

REFLECTED = b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"


class Expectations(unittest.TestCase):
    def test_gate_expectations_match_the_preflight_and_reduce_exactly(self):
        self.assertEqual(cross.rotation_wire(1, 66, 1), REFLECTED)
        self.assertEqual(cross.rotation_wire(1, 66, 0), b"rinfty-sparse-v1\n1\n1 66 1 0\n")
        self.assertEqual(cross.rotation_wire(6, 3, 0), b"rinfty-sparse-v1\n1\n1 2 -1 0\n")
        self.assertEqual(cross.rotation_wire(0, 9, 1), b"rinfty-sparse-v1\n1\n0 0 1 0\n")
        # 3/4 is a quarter past the half turn; -3/4 is a quarter turn.
        self.assertEqual(cross.exact_phase(3, 2), (Fraction(1, 4), Fraction(-1)))
        self.assertEqual(cross.exact_phase(-3, 2), (Fraction(1, 4), Fraction(1)))

    def test_a_gate_wire_beyond_the_limit_is_a_capacity_refusal(self):
        self.assertEqual(cross.rotation_wire(1, 1_000_000, 1), cross.CAPACITY)
        self.assertNotEqual(cross.rotation_wire(1, 1_000_000, 0), cross.CAPACITY)

    def test_sparse_expectations(self):
        quarter = cross.mono(1, 3)
        self.assertEqual(cross.product_wire(quarter, quarter), b"rinfty-sparse-v1\n1\n1 2 1 0\n")
        self.assertEqual(cross.merge_wire(quarter, quarter, -1), b"rinfty-sparse-v1\n0\n")
        self.assertEqual(cross.merge_wire(quarter, cross.mono(0, 0, -1), 1),
                         b"rinfty-sparse-v1\n2\n0 0 -1 0\n1 3 1 0\n")
        self.assertEqual(cross.conjugate_wire(quarter), b"rinfty-sparse-v1\n1\n3 3 -1 0\n")

    def test_the_committed_goldens_are_the_exact_answers(self):
        self.assertEqual(cross.check_goldens()["cases"], 106)
        lines = (cross.ROOT / cross.GOLDENS).read_text().splitlines()
        self.assertIn("rotation 1 66 1", lines)
        self.assertEqual(lines[lines.index("rotation 1 66 1") + 1], "ok " + REFLECTED.hex())
        self.assertNotIn("rotation 1 1000000 1", lines)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / cross.GOLDENS).parent.mkdir(parents=True)
            (root / cross.GOLDENS).write_text(cross.goldens_text().replace("rotation 1 66 1", "rotation 1 66 0", 1))
            with self.assertRaisesRegex(cross.CrossError, "differs from the exact answers"):
                cross.check_goldens(root)

    def test_seeded_cases_are_reproducible(self):
        self.assertEqual(cross.rotation_cases(5), cross.rotation_cases(5))
        self.assertEqual(cross.operation_cases(5), cross.operation_cases(5))


class Tool(unittest.TestCase):
    def fake_tool(self, body):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / "tool"
        path.write_text(f"#!{sys.executable} -I\nimport sys\n{body}\n")
        path.chmod(path.stat().st_mode | stat.S_IXUSR)
        return path

    def test_answers_are_decoded_and_counted(self):
        tool = self.fake_tool("for line in sys.stdin:\n"
                              "    print('error capacity' if line.startswith('x') else 'ok 3031')")
        self.assertEqual(cross.run_tool(tool, [("a",), ("x",), ("b", b"\x01")]), [b"01", cross.CAPACITY, b"01"])

    def test_a_short_or_failing_tool_is_refused(self):
        with self.assertRaisesRegex(cross.CrossError, "different number"):
            cross.run_tool(self.fake_tool("sys.stdin.read()\nprint('ok 30')"), [("a",), ("b",)])
        with self.assertRaisesRegex(cross.CrossError, "wire tool failed"):
            cross.run_tool(self.fake_tool("sys.exit(3)"), [("a",)])


if __name__ == "__main__":
    unittest.main()
