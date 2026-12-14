#!/usr/bin/env python3
"""Tests for the GMP FFI boundary check.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

from contextlib import redirect_stderr
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import check_gmp_boundary as boundary

ROOT = Path(__file__).resolve().parents[1]


class Boundary(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        shutil.copy2(ROOT / "Cargo.toml", self.root / "Cargo.toml")
        shutil.copytree(ROOT / boundary.CRATES, self.root / boundary.CRATES,
                        ignore=shutil.ignore_patterns("target"))

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text()
        self.assertEqual(text.count(old), 1, old)
        path.write_text(text.replace(old, new))

    def problems(self):
        return "\n".join(boundary.check(self.root))

    def test_the_tree_passes(self):
        self.assertEqual(boundary.check(ROOT), [])
        self.assertEqual(boundary.check(self.root), [])

    def test_a_planted_unsafe_block_outside_ffi_fails(self):
        self.edit(f"{boundary.ARITHMETIC}/src/lib.rs", "fn canonical_signed(digits: &str) -> bool {\n",
                  "fn canonical_signed(digits: &str) -> bool {\n    let _ = unsafe { 0 };\n")
        self.assertIn("arithmetic/src/lib.rs uses unsafe, extern or #[link]", self.problems())

    def test_the_word_unsafe_in_a_comment_or_string_is_not_code(self):
        self.edit(f"{boundary.ARITHMETIC}/src/lib.rs", "fn canonical_signed(digits: &str) -> bool {\n",
                  "// unsafe extern \"C\" { fn planted(); }\nfn canonical_signed(digits: &str) -> bool {\n"
                  "    let _ = \"unsafe\";\n")
        self.assertEqual(self.problems(), "")

    def test_a_second_allow_site_fails(self):
        self.edit(boundary.LIB, "pub use ffi::{CanonicalDigits", "#[allow(unsafe_code)]\nmod extra {}\npub use ffi::{CanonicalDigits")
        self.assertIn("expected exactly one allow(unsafe_code)", self.problems())

    def test_an_unreviewed_extern_fails_by_list_and_digest(self):
        self.edit(boundary.FFI, "    fn ql_gmp_free(integer: *mut RawMpz);\n",
                  "    fn ql_gmp_free(integer: *mut RawMpz);\n    fn ql_gmp_planted();\n")
        problems = self.problems()
        self.assertIn("externs differ from the reviewed list: ['ql_gmp_planted']", problems)
        self.assertIn("ffi.rs changed since its review record", problems)

    def test_an_unreviewed_shim_export_fails(self):
        self.edit(boundary.SHIM, "int ql_gmp_linked_version(void) {",
                  "int ql_gmp_planted(void) {\n    return 0;\n}\n\nint ql_gmp_linked_version(void) {")
        self.assertIn("exports differ from the reviewed list: ['ql_gmp_planted']", self.problems())

    def test_a_weakened_lint_level_fails(self):
        self.edit(f"{boundary.ARITHMETIC}/Cargo.toml", 'unsafe_code = "forbid"', 'unsafe_code = "deny"')
        self.edit(f"{boundary.BACKEND}/Cargo.toml", 'undocumented_unsafe_blocks = "deny"',
                  'undocumented_unsafe_blocks = "warn"')
        problems = self.problems()
        self.assertIn("arithmetic/Cargo.toml must forbid unsafe_code", problems)
        self.assertIn("undocumented_unsafe_blocks", problems)

    def test_rewriting_digests_reopens_an_approved_review(self):
        path = self.root / boundary.REVIEW
        review = json.loads(path.read_text())
        review.update(status="approved", reviewer="A. Reviewer")
        path.write_text(json.dumps(review))
        self.assertEqual(self.problems(), "")
        boundary.write(self.root)
        self.assertEqual(json.loads(path.read_text())["status"], "approved")
        self.edit(boundary.SHIM, "return strcmp(gmp_version", "return 0 == 0 && strcmp(gmp_version")
        with redirect_stderr(io.StringIO()) as error, self.assertRaises(SystemExit) as failure:
            boundary.main(["--write-digests"], root=self.root)
        self.assertEqual(failure.exception.code, 1)
        self.assertIn("must be approved with a named reviewer", error.getvalue())
        review = json.loads(path.read_text())
        self.assertEqual((review["status"], review["reviewer"]), ("pending", None))
        self.assertEqual(review["files"][boundary.SHIM], boundary.digest(self.root / boundary.SHIM))
        self.assertIn("must be approved with a named reviewer", self.problems())
        self.assertNotIn("changed since its review record", self.problems())

    def test_an_approval_needs_a_named_reviewer(self):
        path = self.root / boundary.REVIEW
        review = json.loads(path.read_text())
        for status, reviewer in (("approved", None), ("approved", ""), ("approved", " \t"),
                                 ("approved", True), ("pending", None), ("pending", "A. Reviewer")):
            with self.subTest(status=status, reviewer=reviewer):
                review.update(status=status, reviewer=reviewer)
                path.write_text(json.dumps(review))
                self.assertIn("approved with a named reviewer", self.problems())


if __name__ == "__main__":
    unittest.main()
