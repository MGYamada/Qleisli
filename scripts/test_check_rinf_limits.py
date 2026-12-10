#!/usr/bin/env python3
"""Tests for the R∞ limit agreement check.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

from pathlib import Path
import shutil
import tempfile
import unittest

import check_rinf_limits as limits

ROOT = Path(__file__).resolve().parents[1]


class Limits(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for path in {path for sites in limits.LIMITS.values() for path, _ in sites}:
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / path, self.root / path)

    def edit(self, path, old, new):
        text = (self.root / path).read_text()
        self.assertEqual(text.count(old), 1, old)
        (self.root / path).write_text(text.replace(old, new))

    def test_the_tree_agrees(self):
        self.assertEqual(limits.check(ROOT), [])

    def test_drift_in_any_site_fails(self):
        self.edit(limits.SPARSE, "const MAX_TERMS: usize = 4096;", "const MAX_TERMS: usize = 4_097;")
        self.edit(limits.LEAN, "def maxExponent : Nat := 1000000", "def maxExponent : Nat := 10 ^ 6 + 1")
        problems = "\n".join(limits.check(self.root))
        self.assertIn("the terms limit differs", problems)
        self.assertIn("RInfScalar.lean:maxExponent = 1000001", problems)

    def test_a_derived_limit_follows_its_inputs(self):
        self.edit(limits.WIDE, "pub const MAX_WIRE_BYTES: usize = 256 * 1024;",
                  "pub const MAX_WIRE_BYTES: usize = 512 * 1024;")
        problems = "\n".join(limits.check(self.root))
        self.assertIn("the wire bytes limit differs", problems)
        self.assertIn("the wide work bits limit differs", problems)

    def test_a_missing_or_unreadable_definition_fails(self):
        self.edit(limits.LEAN_WIDE, "def maxWideWorkBits :=", "def maxWideWorkBitz :=")
        self.edit(limits.WORD, "const MAX_TERMS: usize = 4096;", "const MAX_TERMS: usize = four();")
        problems = "\n".join(limits.check(self.root))
        self.assertIn("expected one definition of maxWideWorkBits, found 0", problems)
        self.assertIn("unsupported limit expression", problems)


if __name__ == "__main__":
    unittest.main()
