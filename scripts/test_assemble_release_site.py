"""Regressions for composing an immutable release site with the moving main Book.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from assemble_release_site import (
    API_CHAPTER, QPTL_ENTRY, RECEIPT, STDLIB_ENTRY, build_book, check_release_payload, compose,
    check_stdlib_qualification, file_digest, inventory, read_qptl, rehearse, write_json,
)
from check_ratification_packet import PacketError


class VersionedSite(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.identity = dict(product_version="0.3.1", commit="a" * 40, tree="b" * 40)
        self.witness = dict(page="QPTL/Example.html", theorem="QPTL.example", asset="search/index.js")
        self.first_book = self.root / "book"
        self.write(self.first_book, "index.html", "<h1>Main at A</h1>")
        self.write(self.first_book, "404.html", '<base href="/Qleisli/"><h1>Not found</h1>')
        self.release = self.root / "v0.3.1"
        self.write(self.release, "index.html", "<h1>v0.3.1 Book</h1>")
        self.write(self.release, "print.html", "<h1>v0.3.1 Book in print</h1>")
        self.write(self.release, "404.html", '<base href="/Qleisli/v0.3.1/"><h1>Not found</h1>')
        self.write(self.release, API_CHAPTER,
                   '<a href="../api/stdlib/index.html">Stdlib</a>'
                   '<a href="/Qleisli/v0.3.1/api/qptl/">QPTL</a>')
        self.write(self.release, STDLIB_ENTRY, "<h1>Generated std API</h1>")
        self.write(self.release, QPTL_ENTRY,
                   '<a href="QPTL/Example.html#QPTL.example">Example theorem</a>'
                   '<script src="search/index.js"></script>')
        self.write(self.release, "api/qptl/search/index.js", "const searchIndex = [];")
        self.write(self.release, "api/qptl/QPTL/Example.html",
                   self.theorem(self.identity["commit"], self.witness["theorem"]))
        self.record_release(self.identity)

    @staticmethod
    def write(root, name, content):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    @staticmethod
    def theorem(commit, name):
        return (f'<div class="decl" id="{name}"><div class="theorem"><div class="gh_link">'
                f'<a href="https://github.com/MGYamada/Qleisli/blob/{commit}/qptl/QPTL/Example.lean#L3-L4">'
                "source</a></div></div></div>")

    def record_release(self, identity):
        record = self.release / RECEIPT
        record.unlink(missing_ok=True)
        write_json(record, dict(format="qleisli.release-site", version=1, candidate=identity,
                                inputs={"stdlib-markdown": "1" * 64, "qptl-html": "2" * 64},
                                witness=self.witness, files=inventory(self.release)))

    def promote(self, book, retained, output):
        compose(book, retained, self.release, output,
                release_manifest_sha256=file_digest(self.release / RECEIPT))

    def test_main_changes_retain_the_checked_release_bytes(self):
        old_site = self.root / "old-site"
        self.promote(self.first_book, None, old_site)
        next_book = self.root / "next-book"
        self.write(next_book, "index.html", "<h1>Main at B</h1>")
        self.write(next_book, "404.html", '<base href="/Qleisli/"><h1>Not found</h1>')
        result = self.root / "next-site"
        compose(next_book, old_site, None, result)
        self.assertEqual((result / "index.html").read_text(), "<h1>Main at B</h1>")
        self.assertEqual(inventory(result / "v0.3.1"), inventory(self.release))

    def test_qptl_receipt_rejects_wrong_candidate_toolchain_and_bytes(self):
        directory = self.root / "qptl"
        self.write(directory, "index.html", "<h1>QPTL</h1>")
        record = self.root / "qptl.json"
        toolchain = {"lean": "pinned"}
        report = dict(format="qleisli.release-qptl-input", version=1, candidate=self.identity,
                      context=None, toolchain=toolchain, files=inventory(directory))
        write_json(record, report)
        with patch("assemble_release_site.qptl_toolchain", return_value=toolchain):
            self.assertEqual(read_qptl(self.root, directory, record, self.identity, None)[0], report["files"])
            with self.assertRaisesRegex(PacketError, "different candidate or run"):
                read_qptl(self.root, directory, record, self.identity, {"attempt": "2"})
            self.write(directory, "index.html", "<h1>Wrong API</h1>")
            with self.assertRaisesRegex(PacketError, "differs from its input receipt"):
                read_qptl(self.root, directory, record, self.identity, None)
        with patch("assemble_release_site.qptl_toolchain", return_value={"lean": "wrong"}):
            with self.assertRaisesRegex(PacketError, "different toolchain"):
                read_qptl(self.root, directory, record, self.identity, None)

    def test_other_theorems_correct_source_does_not_cover_the_witness(self):
        name = self.witness["theorem"]
        self.write(self.release, "api/qptl/QPTL/Example.html",
                   self.theorem("c" * 40, name) + self.theorem(self.identity["commit"], "QPTL.other"))
        with self.assertRaisesRegex(PacketError, "source does not identify"):
            check_release_payload(self.release, self.identity, self.witness)

    def test_stdlib_qualification_must_bind_the_receipt_candidate_and_inventory(self):
        directory = self.root / "stage"
        self.write(directory, "index.md", "# API")
        files = inventory(directory)
        qualification = self.root / "qualification.json"
        report = dict(format="qleisli.stdlib-api-reference", version=1, status="passed",
                      qualification="non-registry", product_version="0.3.1",
                      candidate=dict(commit=self.identity["commit"], tree=self.identity["tree"], clean=True),
                      context={"run_id": "421", "attempt": "1"}, package_report_sha256="e" * 64,
                      markdown=files)
        write_json(qualification, report)
        check_stdlib_qualification(qualification, file_digest(qualification), files,
                                   self.identity, report["context"])
        with self.assertRaisesRegex(PacketError, "producer digest"):
            check_stdlib_qualification(qualification, "b" * 64, files, self.identity, report["context"])
        for field, value, error in (
            ("candidate", report["candidate"] | {"commit": "c" * 40}, "different candidate or run"),
            ("context", {"run_id": "421", "attempt": "2"}, "different candidate or run"),
            ("product_version", "0.3.0", "different candidate or run"),
            ("package_report_sha256", None, "checked package report"),
            ("markdown", {}, "different document inventory"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(PacketError, error):
                invalid = self.root / f"qualification-{field}.json"
                write_json(invalid, report | {field: value})
                check_stdlib_qualification(invalid, file_digest(invalid), files, self.identity, report["context"])

    def test_rehearsal_does_not_change_source_site_or_book(self):
        book = inventory(self.first_book)
        release = inventory(self.release)
        rehearsal_sha = file_digest(self.release / RECEIPT)
        with patch("assemble_release_site.check_release_mount") as served:
            rehearse(self.first_book, self.release, rehearsal_sha)
        self.assertEqual(served.call_args.args[0].parent.name, "refreshed")
        self.assertEqual(served.call_args.args[1:3], (self.identity, self.witness))
        self.assertEqual(inventory(self.first_book), book)
        self.assertEqual(inventory(self.release), release)

    def test_promotion_without_the_manifest_digest_is_refused(self):
        output = self.root / "result"
        for digest in (None, "b" * 64):
            with self.subTest(digest=digest), self.assertRaisesRegex(PacketError, "manifest"):
                compose(self.first_book, None, self.release, output, release_manifest_sha256=digest)
        self.assertFalse(output.exists())

    def test_missing_search_asset_blocks_promotion(self):
        (self.release / "api/qptl/search/index.js").unlink()
        result = self.root / "result"
        with self.assertRaises(PacketError):
            self.promote(self.first_book, None, result)
        self.assertFalse(result.exists())

    def test_valid_different_commit_cannot_replace_retained_release(self):
        published = self.root / "published"
        self.promote(self.first_book, None, published)
        new_identity = dict(self.identity, commit="c" * 40)
        self.write(self.release, "api/qptl/QPTL/Example.html",
                   self.theorem(new_identity["commit"], self.witness["theorem"]))
        self.record_release(new_identity)
        result = self.root / "result"
        with self.assertRaisesRegex(PacketError, "cannot replace an immutable"):
            self.promote(self.first_book, published, result)
        self.assertFalse(result.exists())
        record = json.loads((published / "v0.3.1" / RECEIPT).read_bytes())
        self.assertEqual(record["candidate"], self.identity)

    def test_book_include_error_refuses_even_when_mdbook_returns_success(self):
        docs = self.root / "docs"
        self.write(docs, "src/SUMMARY.md", "# Summary\n\n# Language Reference\n")
        self.write(docs, "src/reference/existing.md", "# Existing")
        markdown = self.root / "markdown"
        self.write(markdown, "index.md", "# API")
        self.write(markdown, "modules/example.md", "# Example")
        self.write(markdown, "source/example.md", "# Example source")
        with patch("assemble_release_site.subprocess.run",
                   return_value=SimpleNamespace(returncode=0, stderr="ERROR Include file is missing\n")), \
                patch("assemble_release_site.sys.stderr"):
            with self.assertRaisesRegex(PacketError, "mdBook reported a rendering error"):
                build_book(docs, markdown, inventory(markdown), self.root / "output", "/Qleisli/v0.3.1/")

    def test_main_supplied_versioned_directory_cannot_shadow_release(self):
        self.write(self.first_book, "v0.3.1/index.html", "<h1>Unreviewed replacement</h1>")
        with self.assertRaisesRegex(PacketError, "may not supply versioned"):
            self.promote(self.first_book, None, self.root / "result")


if __name__ == "__main__":
    unittest.main()
