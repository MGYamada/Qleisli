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
    CONSTRAINT_PROBES, document, generate, module_sections, public_declarations, search_inventory, signature,
    source_id, verify_stdlib_markdown, verify_v031_docproof,
)
from stdlib_site import BOOK_LINK, add_book_link, verify_book_link, verify_search_inventory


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

    def test_native_search_lists_exactly_the_public_declarations(self):
        reexport = ("# Module std::prelude\n\n<a id=\"reexport-init0\"></a>\n\n## init0 (public reexport)\n\n"
                    "[Source, line 6](../../source/std/prelude.md#L6)\n\n"
                    "[Declaration: std::state::init0](../../modules/std/state.md#decl-init0)\n\n"
                    "```qli\npub use std::state::init0;\n```\n")
        self.write("modules/std/prelude.md", reexport)
        stems = {"std/prelude", "std/state", "std/structure"}
        expected = {
            "std::prelude::init0": "modules/std/state.html#decl-init0",
            "std::state::init0": "modules/std/state.html#decl-init0",
            "std::structure::transpose_axes": "modules/std/structure.html#decl-transpose_axes",
        }
        self.assertEqual(search_inventory(self.output, stems), expected)
        search = self.output / "search.html"

        def results(entries):
            items = "".join(f'<li class="result"><a href="{href}"><code>{path}</code></a>'
                            f"<code>pub fn {path.rpartition('::')[2]}()</code></li>" for path, href in entries)
            search.write_text('<a href="index.html">Qleisli std</a><a href="modules/std/state.html">std::state</a>'
                              f'<input id="query"><ul class="results">{items}</ul>', encoding="utf-8")
            verify_search_inventory(search, expected)

        results(expected.items())
        rows = list(expected.items())
        for name, entries in (
            ("missing declaration", rows[1:]),
            ("missing reexport", [row for row in rows if row[0] != "std::prelude::init0"]),
            ("reexport to itself", [("std::prelude::init0", "modules/std/prelude.html#reexport-init0"), *rows[1:]]),
            ("wrong declaration", [*rows[:2], ("std::structure::transpose_axes", "modules/std/state.html#decl-init0")]),
            ("unexpected declaration", [*rows, ("std::structure::hidden", "modules/std/structure.html#decl-hidden")]),
            ("duplicate", [*rows, rows[1]]),
        ):
            with self.subTest(name=name), self.assertRaisesRegex(PacketError, "does not list exactly the public"):
                results(entries)

        for name, page, failure in (
            ("no original", reexport.replace("[Declaration: std::state::init0](../../modules/std/state.md#decl-init0)",
                                             ""), "must name one original declaration"),
            ("other label", reexport.replace("[Declaration: std::state::init0]", "[Declaration: std::gate::x]"),
             "inconsistent original declaration"),
            ("not a declaration", reexport.replace("state.md#decl-init0", "state.md#reexport-init0"),
             "inconsistent original declaration"),
            ("missing original", reexport.replace("std::state::init0](../../modules/std/state.md#decl-init0)",
                                                  "std::state::reset](../../modules/std/state.md#decl-reset)"),
             "does not resolve to a public declaration"),
            ("private", reexport + "\n## hidden (private)\n", "private declaration std::prelude::hidden"),
        ):
            self.write("modules/std/prelude.md", page)
            with self.subTest(name=name), self.assertRaisesRegex(PacketError, failure):
                search_inventory(self.output, stems)

    def test_generate_refuses_native_pages_that_omit_a_public_item(self):
        modules = ("prelude", "state", "structure", "transform")
        prelude = ("# Module std::prelude\n\n## init0 (public reexport)\n\n"
                   "[Declaration: std::state::init0](../../modules/std/state.md#decl-init0)\n")
        markdown = {
            "index.md": "".join(f"- [std::{name}](modules/std/{name}.md)\n" for name in modules),
            "modules/std/prelude.md": prelude,
            "modules/std/transform.md": "# Module std::transform\n\n## qft (public)\n",
            **{f"modules/std/{name}.md": (self.output / f"modules/std/{name}.md").read_text(encoding="utf-8")
               for name in ("state", "structure")},
            **{f"source/std/{name}.md": f"# Source std::{name}\n" for name in modules},
        }
        probe = {"modules/constraints.md": "# Module constraints\n\n" + "".join(
            f"## {name} (public)\n\n```qli\n{contract}\n```\n\n" for name, (contract, _) in CONSTRAINT_PROBES.items())}
        stems = {f"std/{name}" for name in modules}
        self.write("modules/std/prelude.md", prelude)
        self.write("modules/std/transform.md", markdown["modules/std/transform.md"])
        self.assertEqual(module_sections(self.output, stems), {
            "modules/std/prelude.html": {"reexport-init0"},
            "modules/std/state.html": {"decl-init0"},
            "modules/std/structure.html": {"decl-transpose_axes"},
            "modules/std/transform.html": {"decl-qft"},
        })
        self.write("modules/std/prelude.md", prelude + "\n## hidden (private)\n")
        with self.assertRaisesRegex(PacketError, "private declaration std::prelude::hidden"):
            module_sections(self.output, stems)

        def section(anchor, name):
            return f'<section class="item" id="{anchor}"><h2><code>{name}</code></h2></section>'

        results = {
            "std::prelude::init0": "modules/std/state.html#decl-init0",
            "std::state::init0": "modules/std/state.html#decl-init0",
            "std::structure::transpose_axes": "modules/std/structure.html#decl-transpose_axes",
            "std::transform::qft": "modules/std/transform.html#decl-qft",
        }

        def search(paths):
            items = "".join(f'<li><a href="{results[path]}"><code>{path}</code></a></li>' for path in paths)
            return f'<input id="query"><ul class="results">{items}</ul>'

        html = {
            "index.html": "<h1>Standard library</h1>\n",
            "search.html": search(results),
            "modules/std/prelude.html": section("reexport-init0", "init0"),
            "modules/std/state.html": section("decl-init0", "init0"),
            "modules/std/structure.html": section("decl-transpose_axes", "transpose_axes"),
            "modules/std/transform.html": section("decl-qft", "qft"),
            "evidence.html": "<h1>Verification records</h1>\n",
            "assets/qlidoc.css": "main {}\n",
            "assets/qlidoc.js": "'use strict';\n",
            **{f"source/std/{name}.html": "<pre></pre>\n" for name in modules},
        }
        std = dict(version="0.3.2", edition="2026", manifest_sha256="sha256:" + "a" * 64)
        root = self.output / "candidate"
        for name in modules:
            self.write(f"candidate/stdlib/src/{name}.qli", f"candidate {name}\n")
        self.write("candidate/stdlib/Qlirgo.toml", "[qrate]\n")

        def document(tool, args, out, sources, identity, compiler, companion, env, *, output_format="markdown"):
            pages = html if output_format == "html" else markdown if args == ["--stdlib"] else probe
            for name, text in pages.items():
                path = out / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            return dict(source_id=source_id(sources), bundled_std=std), inventory(out)

        def stage():
            identity = dict(tools=dict(qlirgo="b" * 64, qlidoc="c" * 64), candidate=dict(commit="d" * 40))
            with tempfile.TemporaryDirectory(dir=self.output) as directory:
                return generate(root, root / "bin", root / "kernel", "0.3.2", "0.3.2", identity, Path(directory))

        with (patch("stage_stdlib_api.document", side_effect=document),
              patch("stage_stdlib_api.audit_embedded_std", return_value=std)):
            receipt = stage()
            self.assertEqual((receipt["version"], receipt["html"].keys()), (2, html.keys()))
            for name, page, text, failure in (
                ("missing reexport result", "search.html", search(results.keys() - {"std::prelude::init0"}),
                 r"does not list exactly the public declarations: missing \['std::prelude::init0'\]"),
                ("missing reexport section", "modules/std/prelude.html", "<h1>std::prelude</h1>",
                 r"prelude.html does not document exactly its public declarations: missing \['reexport-init0'\]"),
                ("missing declaration section", "modules/std/structure.html", "<h1>std::structure</h1>",
                 r"structure.html does not document exactly .+ missing \['decl-transpose_axes'\]"),
                ("unexpected section", "modules/std/state.html",
                 section("decl-init0", "init0") + section("decl-hidden", "hidden"),
                 r"state.html does not document exactly .+ unexpected \['decl-hidden'\]"),
                ("not a section", "modules/std/state.html", '<div id="decl-init0"></div>',
                 "unexpected or duplicate qlidoc anchor: decl-init0"),
            ):
                before = html[page]
                html[page] = text
                with self.subTest(name=name), self.assertRaisesRegex(PacketError, failure):
                    stage()
                html[page] = before
            self.assertEqual(stage(), receipt)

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
