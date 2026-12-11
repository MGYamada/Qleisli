#!/usr/bin/env python3
"""Tests for the wide R∞ evidence ledger check.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import tempfile
import unittest

import check_rinf_ledger as ledger

WORKFLOW = """name: CI
on: push
jobs:
  check-lean-kernel:
    name: lean-kernel
    runs-on: ubuntu-24.04
    steps:
      - name: not a job
        run: true
  paired-package-rehearsal:
    name: Rehearse unsigned package (${{ matrix.target }})
    runs-on: macos-15
"""
LEAN = """namespace Wide
theorem verify_ok : True := trivial
section Proofs
namespace Inner
private def checkedPhase : Nat := 0
end Inner
end Proofs
private def checkedPhase : Nat := 1
private def _root_.Separate.checkedPhase : Nat := 2
/- Comments do not declare names.
   /- An inner comment. -/
   end Wide
   def commented : Nat := 3
-/
end Wide
"""
RUST = "#[test]\nfn word_path_never_calls_gmp() {}\n"


def row(number, definition="`Wide.checkedPhase`", evidence="K `Wide.verify_ok`; T `scripts/check.py` in `job:lean-kernel`"):
    return f"| E{number} | obligation {number} | {definition} | {evidence} |"


class LedgerTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        for path, text in ((".github/workflows/ci.yml", WORKFLOW),
                           ("lean-kernel/QleisliKernel/Wide.lean", LEAN),
                           ("rinf-gmp/src/lib.rs", RUST), ("scripts/check.py", "def main():\n    pass\n")):
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.rows = [row(number) for number in range(1, 17)]

    def problems(self, rows=None, after="## Next section\n"):
        text = "# Scalars\n\n" + ledger.HEADING + "\n\nIntro.\n\n| # | Obligation | Executed definition | Evidence |\n"
        text += "| --- | --- | --- | --- |\n" + "\n".join(self.rows if rows is None else rows) + "\n\n" + after
        path = self.root / ledger.LEDGER
        path.write_text(text)
        return ledger.check(self.root)[0]

    def test_the_repository_ledger_resolves(self):
        problems, count = ledger.check()
        self.assertEqual(problems, [])
        self.assertGreater(count, 16)

    def test_a_resolving_ledger_passes(self):
        self.assertEqual(self.problems(), [])
        self.rows[0] = row(1, evidence="K `Wide.verify_ok`; T `rinf-gmp/src/lib.rs::word_path_never_calls_gmp` "
                                       "in `job:Rehearse unsigned package`")
        self.assertEqual(self.problems(), [])

    def test_rows_are_e1_to_e16_in_order(self):
        self.assertIn("expected E1 to E16 in order", self.problems(self.rows[:15])[0])
        swapped = [self.rows[1], self.rows[0], *self.rows[2:]]
        self.assertIn("expected E1 to E16 in order", self.problems(swapped)[0])
        # Rows of a later section are not the ledger's.
        self.assertIn("expected E1 to E16 in order",
                      self.problems(self.rows[:15], after="## Next section\n\n" + row(16) + "\n")[0])

    def test_every_kind_of_missing_reference_is_reported(self):
        cases = (
            ("K `verify_missing`", "E1: no Lean declaration verify_missing"),
            ("T `scripts/missing.py`", "E1: no path scripts/missing.py"),
            ("T `rinf-gmp/src/lib.rs::other_test`", "E1: rinf-gmp/src/lib.rs defines no other_test"),
            ("T `rinf-gmp/src/missing.rs::word_path_never_calls_gmp`", "E1: no file rinf-gmp/src/missing.rs"),
            ("T `scripts/check.py` in `job:not a job`", "E1: no CI job 'not a job'"),
            ("T `scripts/check.py` in `job:wide-linux`", "E1: no CI job 'wide-linux'"),
        )
        for evidence, message in cases:
            with self.subTest(evidence):
                self.rows[0] = row(1, evidence=evidence)
                self.assertEqual(self.problems(), [message])

    def test_definitions_are_resolved_too(self):
        self.rows[2] = row(3, definition="`Wide.checkedProduct`")
        self.assertEqual(self.problems(), ["E3: no Lean declaration Wide.checkedProduct"])

    def test_lean_declarations_require_the_exact_namespace(self):
        self.rows[0] = row(1, definition="`Wide.Inner.checkedPhase`, `Separate.checkedPhase`")
        self.assertEqual(self.problems(), [])
        for name in ("Wrong.checkedPhase", "Wide.Proofs.Inner.checkedPhase", "checkedPhase", "Wide.commented"):
            with self.subTest(name=name):
                self.rows[0] = row(1, definition=f"`{name}`")
                self.assertEqual(self.problems(), [f"E1: no Lean declaration {name}"])

    def test_a_lean_file_reference_checks_the_same_full_name(self):
        path = "lean-kernel/QleisliKernel/Wide.lean"
        self.rows[0] = row(1, definition=f"`{path}::Wide.Inner.checkedPhase`")
        self.assertEqual(self.problems(), [])
        self.rows[0] = row(1, definition=f"`{path}::Wrong.checkedPhase`")
        self.assertEqual(self.problems(), [f"E1: {path} defines no Wrong.checkedPhase"])

    def test_evidence_needs_a_class_and_a_reference(self):
        self.rows[3] = row(4, evidence="reviewed `scripts/check.py`")
        self.assertEqual(self.problems(), ["E4: the evidence names no class (K, QPTL, V, X, T, A)"])
        self.rows[3] = row(4, evidence="A GMP")
        self.assertEqual(self.problems(), ["E4: the evidence has no reference"])

    def test_a_missing_section_or_malformed_row_is_an_error(self):
        (self.root / ledger.LEDGER).write_text("# Scalars\n")
        with self.assertRaisesRegex(ValueError, "no '## Wide R∞ evidence ledger' section"):
            ledger.check(self.root)
        with self.assertRaisesRegex(ValueError, "ledger row has 3 cells"):
            self.problems(["| E1 | a | b |"])


if __name__ == "__main__":
    unittest.main()
