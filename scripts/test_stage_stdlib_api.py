"""Regression tests for staging checked-candidate standard library Markdown.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_qleisli_sources import file_digest, inventory
from check_ratification_packet import PacketError
from stage_stdlib_api import (
    document, public_declarations, signature, source_id, verify_stdlib_markdown, verify_v031_docproof,
)
from stdlib_site import BOOK_LINK, add_book_link, verify_book_link


class StdlibReference(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.output = Path(temporary.name).resolve()
        self.sources = {"std/structure.qli": b"candidate structure", "std/state.qli": b"candidate state"}
        self.write("index.md", "# Qleisli standard library\n\n"
                   "- [std::state](modules/std/state.md)\n- [std::structure](modules/std/structure.md)\n")
        for module in ("state", "structure"):
            self.write(f"source/std/{module}.md", f"# Source std::{module}\n")
        self.write("modules/std/state.md", "# Module std::state\n\n## init0 (public)\n\n"
                   "```qli\npub unitary fn init0() -> Q<Bit>\n```\n")
        self.write("modules/std/structure.md", "# Module std::structure\n\n## transpose&#95;axes (public)\n\n"
                   "```qli\npub unitary fn transpose_axes[const n: Nat, const i: Nat, const j: Nat]"
                   "(q: Q<Bits<n>>) -> Q<Bits<n>>\n    requires i < j, j < n\n```\n")

    def write(self, name, text):
        path = self.output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def verify(self):
        return verify_stdlib_markdown(self.output, inventory(self.output), self.sources)

    def test_module_and_public_declaration_inventory(self):
        self.assertEqual(self.verify(), {"std::state": ["init0"], "std::structure": ["transpose_axes"]})
        (self.output / "source/std/state.md").unlink()
        with self.assertRaisesRegex(PacketError, "missing std module or source"):
            self.verify()

    def test_missing_index_link_is_rejected(self):
        self.write("index.md", "- [std::state](modules/std/state.md)\n")
        with self.assertRaisesRegex(PacketError, "complete module inventory"):
            self.verify()

    def test_public_inventory_rejects_duplicates_and_private_declarations(self):
        for page in ("## same (public)\n## same (public reexport)\n", "## hidden (private)\n"):
            with self.subTest(page=page), self.assertRaisesRegex(PacketError, "duplicate or private"):
                public_declarations(page)

    def test_module_inventory_accepts_rewrapped_constraints(self):
        page = self.output / "modules/std/structure.md"
        page.write_text(page.read_text(encoding="utf-8").replace(
            "    requires i < j, j < n", "        requires i < j,\n        j < n"), encoding="utf-8")
        self.assertEqual(self.verify()["std::structure"], ["transpose_axes"])

    def test_signature_rejects_an_incomplete_clause_or_a_printed_body(self):
        header = "pub static fn previous[const n: Nat]() -> Nat\n    requires n >= 1, n <= 8"
        template = "## previous (public)\n\n```qli\n{}\n```\n"
        signature(template.format(header), "previous", header)
        for wrong in (header.removesuffix(", n <= 8"), header + " { n - 1 }"):
            with self.subTest(wrong=wrong), self.assertRaisesRegex(PacketError, "body-bearing signature"):
                signature(template.format(wrong), "previous", header)

    def test_v031_docproof_requires_the_candidate_and_fresh_lean_identity(self):
        commit = "a" * 40
        source_digest = "sha256:" + "b" * 64
        manifest_digest = "sha256:" + "c" * 64
        toolchain = "leanprover/lean4:v4.35.0"
        self.write("lean/lean-toolchain", toolchain + "\n")
        self.write("lean/lake-manifest.json", "{}\n")
        lake_digest = "sha256:" + file_digest(self.output / "lean/lake-manifest.json")
        facts = {
            "Qleisli source commit": commit,
            "Stdlib source ID": source_digest,
            "Stdlib manifest digest": manifest_digest,
            "Theorem": "Qleisli.QftGraph.check&#95;fourier",
            "Lean replay": "Verified",
            "Proof source commit": commit,
            "Lean toolchain": toolchain,
            "Lake manifest": lake_digest,
        }

        def verify(facts):
            self.write("evidence.md", "".join(f"- **{key}** {value}\n" for key, value in facts.items()))
            verify_v031_docproof(self.output, self.output, inventory(self.output),
                                 commit, source_digest, manifest_digest)

        with self.assertRaisesRegex(PacketError, "missing v0.3.1"):
            verify_v031_docproof(self.output, self.output, inventory(self.output),
                                 commit, source_digest, manifest_digest)
        verify(facts)
        for field, value in (
            ("Qleisli source commit", "d" * 40),
            ("Proof source commit", "d" * 40),
            ("Lean replay", "Stale"),
            ("Lean toolchain", "leanprover/lean4:v4.30.0"),
            ("Lake manifest", "sha256:" + "e" * 64),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(PacketError, field):
                verify(facts | {field: value})

    def test_report_must_bind_the_actual_input_and_output_bytes(self):
        files = inventory(self.output)
        result = dict(output_format="markdown", document_private_items=False,
                      qleisli_check={"status": "not_run", "reason": "syntax_only"}, artifact_path=str(self.output),
                      source_count=len(self.sources), source_id=source_id(self.sources),
                      files=[dict(path=path, sha256="sha256:" + digest) for path, digest in files.items()])

        def stage_document():
            return document(None, ["--stdlib"], self.output, self.sources, None, "0.3.1", "0.3.1", {})

        with patch("stage_stdlib_api.tool_result", return_value=result):
            self.assertEqual(stage_document(), (result, files))
            result["artifact_path"] = os.path.relpath(self.output)
            self.assertEqual(stage_document(), (result, files))
            result["artifact_path"] = os.path.relpath(self.output.with_name("other"))
            with self.assertRaisesRegex(PacketError, "requested location"):
                stage_document()
            result["artifact_path"] = str(self.output)
            before = self.sources["std/state.qli"]
            self.sources["std/state.qli"] = b"wrong std"
            with self.assertRaisesRegex(PacketError, "different source bytes"):
                stage_document()
            self.sources["std/state.qli"] = before
            self.write("index.md", "rendered bytes changed\n")
            with self.assertRaisesRegex(PacketError, "mismatched qlidoc output inventory"):
                stage_document()

    def test_html_index_preserves_the_qualified_qlidoc_bytes(self):
        self.write("index.html", "<h1>Standard library</h1>\n<main>Native reference</main>\n")
        index = self.output / "index.html"
        raw = file_digest(index)
        self.assertEqual(add_book_link(index), raw)
        verify_book_link(index, raw)
        with self.assertRaisesRegex(PacketError, "unexpected qlidoc stdlib index"):
            add_book_link(index)
        index.write_bytes(index.read_bytes().replace(BOOK_LINK, BOOK_LINK + b"<p>Unexpected change</p>"))
        with self.assertRaisesRegex(PacketError, "differs from the qlidoc index"):
            verify_book_link(index, raw)


if __name__ == "__main__":
    unittest.main()
