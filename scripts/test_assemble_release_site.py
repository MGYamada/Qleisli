"""Regressions for composing an immutable release site with the moving main Book.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

from http.client import HTTPConnection
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from assemble_release_site import (
    API_CHAPTER, QPTL_ENTRY, RECEIPT, STDLIB_ENTRY, assemble, build_book, check_release_payload, check_retained_release, compose,
    check_stdlib_qualification, file_digest, inventory, read_qptl, rehearse, write_json,
)
from check_distribution import DistributionError, File
from check_maintained_support import WORKSPACES, verify_stdlib_support
from check_ratification_packet import PacketError
from check_release_ready import Snapshot, digest
from pages_release_input import parse_request
from qptl_project_pages import SEARCH_INDEX, check_project_reference, stage_project_reference
from release_site_readiness import artifact_name, verify_site
from v032_pages_evidence import EvidenceFacts, check_pages_evidence
from v032_pages_input import ASSET_NAME, decision, prepare
from stage_stdlib_api import source_id
from stdlib_site import ASSETS, BOOK_LINK, EVIDENCE, HEADING, NATIVE_ROOT, SEARCH, TRANSFORM, TRANSFORM_SOURCE
from test_check_release_ready import archive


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
        self.write(self.release, f"{NATIVE_ROOT}/{TRANSFORM}", '<h2 id="qft-public">qft</h2>')
        self.write(self.release, QPTL_ENTRY,
                   '<a href="QPTL/Example.html#QPTL.example">Example theorem</a>'
                   '<script src="search/index.js"></script>')
        self.write(self.release, "api/qptl/search/index.js", "const searchIndex = [];")
        self.write(self.release, "api/qptl/QPTL/Example.html",
                   self.theorem(self.identity["commit"], self.witness["theorem"]))
        self.record_release(self.identity)
        self.legacy_digest = file_digest(self.release / RECEIPT)
        self.enterContext(patch("assemble_release_site.V031_MANIFEST_SHA256", self.legacy_digest))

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

    def native_release(self, version="0.3.2"):
        site = self.root / f"v{version}"
        identity = self.identity | {"product_version": version}
        shutil.copytree(self.release, site)
        for name in ("404.html", API_CHAPTER):
            path = site / name
            path.write_text(path.read_text(encoding="utf-8").replace("v0.3.1", site.name), encoding="utf-8")
        api = site / NATIVE_ROOT
        self.write(site, STDLIB_ENTRY, (HEADING + BOOK_LINK).decode()
                   + f'<a href="{SEARCH}">Search</a><a href="{TRANSFORM}">Transform</a>')
        self.write(api, SEARCH, f'<input id="query"><a href="{TRANSFORM}#decl-qft">std::transform::qft</a>'
                   f'<link rel="stylesheet" href="{ASSETS[0]}"><script src="{ASSETS[1]}"></script>')
        self.write(api, TRANSFORM, '<section id="decl-qft"><h2>qft</h2>'
                   f'<a href="../../{TRANSFORM_SOURCE}#L24">Source</a></section>'
                   '<section id="decl-qft2"><h2>qft2</h2>'
                   f'<a href="../../{TRANSFORM_SOURCE}#L44">Source</a>'
                   f'<a href="../../{EVIDENCE}#lean-proof">Verification record</a></section>')
        self.write(api, TRANSFORM_SOURCE, '<span id="L24"><span>pub unitary</span> fn qft[const n: Nat]('
                   '</span><span id="L44"><span>pub unitary</span> fn qft2(</span>')
        self.write(api, EVIDENCE, '<section id="lean-proof"><h2>Lean theorem</h2>'
                   f'<a href="{TRANSFORM}#decl-qft2">std::transform::qft2</a></section>')
        for asset in ASSETS:
            self.write(api, asset, "/* qlidoc asset */")
        (site / RECEIPT).unlink()
        write_json(site / RECEIPT, dict(format="qleisli.release-site", version=2, candidate=identity,
                                       inputs={"stdlib-html": "3" * 64, "qptl-html": "2" * 64},
                                       witness=self.witness, files=inventory(site, omit=RECEIPT)))
        return site

    def test_mixed_site_requires_the_original_legacy_baseline(self):
        native = self.native_release()
        current_mirror = self.root / "mirror"
        shutil.copytree(self.release, current_mirror / self.release.name)
        final = self.root / "mixed"
        new_digest = file_digest(native / RECEIPT)
        with self.assertRaisesRegex(PacketError, "published v0.3.1 baseline"):
            compose(self.first_book, None, native, final, release_manifest_sha256=new_digest)
        compose(self.first_book, current_mirror, native, final, release_manifest_sha256=new_digest)
        self.assertEqual(inventory(final / self.release.name), inventory(self.release))
        self.assertEqual(inventory(final / native.name), inventory(native))
        self.replace_retained_page(current_mirror / self.release.name)
        with self.assertRaisesRegex(PacketError, "manifest differs from the approved input"):
            compose(self.first_book, current_mirror, native, self.root / "changed",
                    release_manifest_sha256=new_digest)

    def test_v033_mount_uses_the_publication_register_for_v032(self):
        mirror = self.root / "registered"
        self.promote(self.first_book, None, mirror)
        candidate = self.native_release("0.3.3")
        digest = file_digest(candidate / RECEIPT)
        trusted = {self.release.name: self.legacy_digest}
        observed = set()
        request = HTTPConnection.request

        def record(connection, method, url, *args, **kwargs):
            observed.add((connection.port, url))
            return request(connection, method, url, *args, **kwargs)

        def serve(output, names):
            observed.clear()
            with patch("assemble_release_site.published_manifests", return_value=trusted), \
                    patch.object(HTTPConnection, "request", record):
                compose(self.first_book, mirror, candidate, output, release_manifest_sha256=digest)
            self.assertEqual(len({port for port, _ in observed}), 1)
            urls = {url for _, url in observed}
            self.assertIn(f"/Qleisli/v0.3.1/{NATIVE_ROOT}/{TRANSFORM}", urls)
            self.assertEqual(inventory(output / self.release.name), inventory(self.release))
            for name in names:
                for item in [STDLIB_ENTRY, API_CHAPTER, *(f"{NATIVE_ROOT}/{path}" for path in
                             (SEARCH, TRANSFORM, TRANSFORM_SOURCE, EVIDENCE, *ASSETS))]:
                    self.assertIn(f"/Qleisli/{name}/{item}", urls)
                self.assertEqual(inventory(output / name), inventory(self.root / name))
            return urls

        initial = self.root / "without-v032"
        urls = serve(initial, [candidate.name])
        self.assertFalse((initial / "v0.3.2").exists())
        self.assertFalse(any("/v0.3.2/" in url for url in urls))

        earlier = self.native_release("0.3.2")
        trusted[earlier.name] = file_digest(earlier / RECEIPT)
        with self.assertRaisesRegex(PacketError, "missing published Pages release"):
            serve(self.root / "missing", [])
        retained = mirror / earlier.name
        shutil.copytree(earlier, retained)
        serve(self.root / "with-v032", [earlier.name, candidate.name])
        with patch("assemble_release_site.published_manifests", return_value=trusted), \
                patch("assemble_release_site.subprocess.run") as browser:
            rehearse(self.first_book, candidate, digest, baseline=mirror, chromium=Path("/test/chromium"))
            browser.assert_called_once()
            command, = browser.call_args.args
            self.assertEqual(command[0], "node")
            self.assertEqual(command[1].name, "check_stdlib_mount.cjs")
            self.assertEqual(command[2], Path("/test/chromium"))
            self.assertRegex(command[3], r"^http://127\.0\.0\.1:[0-9]+$")
            self.assertEqual(command[4:], ["v0.3.3", "v0.3.2"])
            self.assertTrue(browser.call_args.kwargs["check"])
            browser.side_effect = subprocess.CalledProcessError(1, command)
            with self.assertRaises(subprocess.CalledProcessError):
                rehearse(self.first_book, candidate, digest, baseline=mirror, chromium=Path("/test/chromium"))
        (retained / NATIVE_ROOT / ASSETS[0]).unlink()
        with self.assertRaisesRegex(PacketError, "differs from its record"):
            serve(self.root / "damaged", [])

    def replace_retained_page(self, site):
        self.write(site, "index.html", "<h1>Replacement Book</h1>")
        receipt = site / RECEIPT
        updated = json.loads(receipt.read_bytes()) | {"files": inventory(site, omit=RECEIPT)}
        receipt.unlink()
        write_json(receipt, updated)
        check_retained_release(site)  # The replacement agrees with its own receipt.

    def test_ordinary_push_checks_legacy_even_without_native_release(self):
        mirror = self.root / "mirror"
        self.promote(self.first_book, None, mirror)
        self.replace_retained_page(mirror / self.release.name)
        with self.assertRaisesRegex(PacketError, "manifest differs from the approved input"):
            compose(self.first_book, mirror, None, self.root / "changed")

    def test_ordinary_push_requires_registered_native_promotion_and_exact_bytes(self):
        mirror = self.root / "mirror"
        self.promote(self.first_book, None, mirror)
        native = self.native_release()
        trusted = file_digest(native / RECEIPT)
        promoted = self.root / "promoted"
        compose(self.first_book, mirror, native, promoted, release_manifest_sha256=trusted)
        with self.assertRaisesRegex(PacketError, "unregistered Pages release"):
            compose(self.first_book, promoted, None, self.root / "unregistered")
        pins = {self.release.name: self.legacy_digest, native.name: trusted}
        with patch("assemble_release_site.published_manifests", return_value=pins):
            with self.assertRaisesRegex(PacketError, "missing published Pages release"):
                compose(self.first_book, mirror, None, self.root / "missing")
            refreshed = self.root / "refreshed"
            compose(self.first_book, promoted, None, refreshed)
            self.assertEqual(inventory(refreshed / native.name), inventory(native))
            self.replace_retained_page(promoted / native.name)
            with self.assertRaisesRegex(PacketError, "manifest differs from the approved input"):
                compose(self.first_book, promoted, None, self.root / "changed")

    def test_ordinary_push_refuses_extra_consistent_release(self):
        mirror = self.root / "mirror"
        self.promote(self.first_book, None, mirror)
        extra = self.native_release("9.9.9")
        check_retained_release(extra)
        shutil.copytree(extra, mirror / extra.name)
        with self.assertRaisesRegex(PacketError, "unregistered Pages release.*v9.9.9"):
            compose(self.first_book, mirror, None, self.root / "changed")

    def test_rehearsal_can_retain_a_candidate_without_registering_it(self):
        mirror = self.root / "mirror"
        self.promote(self.first_book, None, mirror)
        native = self.native_release()
        with patch("assemble_release_site.check_release_mount"):
            rehearse(self.first_book, native, file_digest(native / RECEIPT), baseline=mirror)
        self.assertFalse((mirror / native.name).exists())

    def qptl_project(self, directory):
        (directory / SEARCH_INDEX).parent.mkdir(parents=True)
        for asset in ("index.html", "navbar.html", "search.html", "search.js", "style.css", "QPTL.html"):
            self.write(directory, asset, "test asset")
        self.write(directory, "QPTL/Example.html", self.theorem(self.identity["commit"], self.witness["theorem"]))
        return dict(
            modules={"QPTL.Example": {"url": "./QPTL/Example.html", "importedBy": []}},
            declarations={"QPTL.example": {"kind": "theorem", "docLink": "./QPTL/Example.html#QPTL.example"}},
            instances={}, instancesFor={},
        )

    def test_qptl_reference_keeps_only_project_html_and_search(self):
        source = self.root / "qptl"
        index = self.qptl_project(source)
        index["modules"]["QPTL.Example"]["importedBy"] = ["Mathlib.Changed"]
        for dependency in ("Shared", "Changed"):
            index["modules"][f"Mathlib.{dependency}"] = {"url": f"./Mathlib/{dependency}.html", "importedBy": []}
            index["declarations"][dependency] = {"kind": "def", "docLink": f"./Mathlib/{dependency}.html#{dependency}"}
        index["instancesFor"] = {"Example": ["Changed", "QPTL.example"]}
        commit = "c" * 40
        source_url = f"https://github.com/leanprover-community/mathlib4/blob/{commit}/Mathlib/Changed.lean"
        self.write(source, "Mathlib/Shared.html", '<h1 id="Shared">An imported theorem</h1>')
        self.write(source, "Mathlib/Changed.html",
                   f'<p class="gh_nav_link"><a href="{source_url}">source</a></p>'
                   f'<div class="decl" id="Changed"><div class="gh_link"><a href="{source_url}#L6">source</a></div></div>')
        self.write(source, "QPTL/Example.html",
                   '<a class="decl" href="../Mathlib/Shared.html?v=1&amp;k=2#Shared">Shared</a>'
                   '<a href="../Mathlib/Changed.html#Changed">Changed</a>')
        write_json(source / SEARCH_INDEX, index)
        files = inventory(source)
        baseline = {"api/qptl/Mathlib/Shared.html": files["Mathlib/Shared.html"]}
        output = self.root / "qptl-project"
        stage_project_reference(source, output, files, baseline)
        self.assertEqual(inventory(source), files)
        self.assertFalse((output / "Mathlib").exists())
        page = (output / "QPTL/Example.html").read_text()
        self.assertIn('/Qleisli/v0.3.1/api/qptl/Mathlib/Shared.html?v=1&amp;k=2#Shared', page)
        self.assertIn(f'{source_url}#L6', page)
        search = json.loads((output / SEARCH_INDEX).read_bytes())
        self.assertEqual(set(search["declarations"]), {"QPTL.example"})
        self.assertEqual(search["modules"]["QPTL.Example"]["importedBy"], [])
        self.assertEqual(search["instancesFor"], {"Example": ["QPTL.example"]})
        self.assertNotIn("Mathlib", (output / "navbar.html").read_text())
        self.write(output, "Mathlib/Changed.html", "unexpected dependency page")
        with self.assertRaisesRegex(PacketError, "includes dependency files"):
            check_project_reference(output)

    def test_oversize_site_is_refused_before_publication(self):
        output = self.root / "oversize"
        mirror = self.root / "mirror"
        self.promote(self.first_book, None, mirror)
        with patch("assemble_release_site.GITHUB_PAGES_MAX_BYTES", 1):
            with self.assertRaisesRegex(PacketError, "above the GitHub Pages limit"):
                compose(self.first_book, mirror, None, output)
        self.assertFalse(output.exists())

    def reviewed_evidence(self, native):
        commit = self.identity["commit"]
        page = native / NATIVE_ROOT / EVIDENCE
        examples = "".join(
            f'<section id="{name}"><dl><dt>Ordinary check</dt><dd>Passed</dd>'
            '<dt>Execution</dt><dd>Matched</dd></dl></section>'
            for name in ("identity-measurement", "bell-pair"))
        proof = (f'<dl><dt>Proof source commit</dt><dd>{commit}</dd>'
                 '<dt>Lean replay</dt><dd>Verified</dd></dl>')
        data = (f'<dl><dt>Qleisli source commit</dt><dd>{commit}</dd></dl>' + examples
                + page.read_text().replace("</section>", proof + "</section>"))
        page.write_text(data, encoding="utf-8")
        return data

    def test_v032_pages_rejects_failed_stale_and_ambiguous_evidence(self):
        native = self.native_release()
        data = self.reviewed_evidence(native)
        for old, new in (
            ("Verified", "Failed"), ("Passed", "Mismatched record"), ("Matched", "Failed"),
            ("a" * 40, "b" * 40), ("Proof source commit", "Missing source"),
            ("identity-measurement", "bell-pair"), ("bell-pair", "unknown"),
            ("</section>", ""), ("<dd>Matched</dd>", ""),
            ("<dd>Verified</dd>", "<dd>Verified</dd><dt>Lean replay</dt><dd>Verified</dd>"),
        ):
            with self.subTest(old=old), self.assertRaises(PacketError):
                parser = EvidenceFacts()
                parser.feed(data.replace(old, new, 1))
                parser.verify(self.identity["commit"])

    def test_v032_pages_review_covers_the_producer_and_all_native_assets(self):
        native = self.native_release()
        self.reviewed_evidence(native)
        meta = json.loads((native / RECEIPT).read_bytes()) | {"files": inventory(native, omit=RECEIPT)}
        files = inventory(native / NATIVE_ROOT)
        inputs = dict(reference_sha256=meta["inputs"]["stdlib-html"], native=files)
        check_pages_evidence(native, meta, {"pages_evidence": inputs})
        for change in ({}, inputs | {"reference_sha256": "4" * 64},
                       inputs | {"native": files | {ASSETS[0]: "0" * 64}},
                       inputs | {"native": files | {"extra": "1" * 64}}):
            with self.subTest(change=change), self.assertRaisesRegex(PacketError, "independently reviewed"):
                check_pages_evidence(native, meta, {"pages_evidence": change})
        with self.assertRaisesRegex(PacketError, "independently reviewed"):
            check_pages_evidence(native, meta, {})
        (native / NATIVE_ROOT / EVIDENCE).write_text("changed")
        with self.assertRaisesRegex(PacketError, "changed during verification"):
            check_pages_evidence(native, meta, {"pages_evidence": inputs})

    def test_v032_pages_input_checks_independent_decision_and_archive(self):
        native = self.native_release()
        self.reviewed_evidence(native)
        qptl = native / "api/qptl"
        (qptl / "search/index.js").unlink()
        write_json(qptl / SEARCH_INDEX, self.qptl_project(qptl))
        original = json.loads((native / RECEIPT).read_bytes())
        (native / RECEIPT).unlink()
        original["witness"]["asset"] = SEARCH_INDEX
        write_json(native / RECEIPT, original | {"files": inventory(native)})
        selected = {"candidate": self.identity["commit"], "criteria": "c" * 40, "approval": "d" * 40}
        scope = dict(pages_evidence=dict(reference_sha256=original["inputs"]["stdlib-html"],
                                         native=inventory(native / NATIVE_ROOT)))
        reviewed = json.dumps({"scope": scope}).encode()
        source = self.root / ASSET_NAME
        with tarfile.open(source, "w:gz") as tar:
            tar.add(native, arcname=native.name)
        manifest = file_digest(native / RECEIPT)
        checksum = file_digest(source)
        url = "https://github.com/MGYamada/Qleisli/issues/882#issuecomment-83"
        comment = {
            "id": 83, "html_url": url, "issue_url": "https://api.github.com/repos/MGYamada/Qleisli/issues/882",
            "author_association": "OWNER", "user": {"login": "MGYamada", "type": "User"},
            "created_at": "2026-12-01T08:00:00Z", "updated_at": "2026-12-01T08:00:00Z",
            "body": (f"Approve Qleisli v0.3.2 Pages for `{selected['candidate']}` from release asset `59` "
                     f"with archive SHA-256 `{checksum}` and manifest SHA-256 `{manifest}`.\n"
                     f"Release requirements `{selected['criteria']}` and approval `{selected['approval']}`."),
        }
        asset = {"id": 59, "name": ASSET_NAME, "state": "uploaded",
                 "size": source.stat().st_size, "digest": f"sha256:{checksum}"}
        responses = {
            "repos/MGYamada/Qleisli/issues/comments/83": comment,
            "repos/MGYamada/Qleisli/releases/assets/59": asset,
        }

        def api(endpoint):
            return json.dumps(responses[endpoint]).encode()

        def download(endpoint, path):
            self.assertEqual(endpoint, "repos/MGYamada/Qleisli/releases/assets/59")
            shutil.copy2(source, path)

        def validate_requirements(root, criteria, approval, *, api, candidate):
            self.assertEqual((criteria, approval, candidate),
                             (selected["criteria"], selected["approval"], selected["candidate"]))
            return {"requirements_sha256": digest(reviewed)}

        def git_input(root, *args):
            if args[1] == "show":
                self.assertEqual(args[2], selected["criteria"] + ":release/v0.3.2-requirements.json")
                return reviewed
            return self.identity["tree"].encode()

        self.assertEqual(parse_request("345:1"), ("345", "1"))
        self.assertEqual(parse_request("v0.3.2:83"), ("v0.3.2", "83"))
        with self.assertRaisesRegex(PacketError, "RUN_ID:ATTEMPT"):
            parse_request("v0.3.2:83\nasset=91")
        with patch("v032_pages_input.check_requirements", side_effect=validate_requirements), \
                patch("v032_pages_input.git", side_effect=git_input):
            output = self.root / "promotion" / "v0.3.2"
            args = {"api": api, "fetch": lambda *_: None, "download": download}
            self.assertEqual(prepare(self.root, "83", output, selected["candidate"], **args), manifest)
            self.assertEqual(inventory(output), inventory(native))
            with self.assertRaisesRegex(PacketError, "different release tag"):
                prepare(self.root, "83", output, "e" * 40, **args)
            failed = self.root / "failed" / "v0.3.2"
            with patch("v032_pages_input.git", return_value=b"{}"), \
                    self.assertRaisesRegex(PacketError, "approved bytes"):
                prepare(self.root, "83", failed, selected["candidate"], **args)
            self.assertFalse(failed.exists())
            approved = reviewed
            reviewed = b'{"scope":{}}'
            with self.assertRaisesRegex(PacketError, "independently reviewed"):
                prepare(self.root, "83", failed, selected["candidate"], **args)
            self.assertFalse(failed.exists())
            reviewed = approved
            asset["size"] += 1
            with self.assertRaisesRegex(PacketError, "archive differs"):
                prepare(self.root, "83", failed, selected["candidate"], **args)
            self.assertFalse(failed.exists())
            for changes in ({"updated_at": "2026-12-01T08:00:01Z"}, {"updated_at": None},
                            {"created_at": None, "updated_at": None}):
                with self.subTest(changes=changes), patch.dict(comment, changes), \
                        self.assertRaisesRegex(PacketError, "unedited"):
                    decision("83", api=api)
            comment["author_association"] = "MEMBER"
            with self.assertRaisesRegex(PacketError, "owner's exact decision"):
                decision("83", api=api)

    def test_native_site_requires_native_receipt_search_assets_and_version_links(self):
        native = self.native_release()
        original = json.loads((native / RECEIPT).read_bytes())

        def check(values, diagnostic):
            (native / RECEIPT).unlink()
            write_json(native / RECEIPT, values)
            with self.assertRaisesRegex(PacketError, diagnostic):
                check_retained_release(native)

        check(original | {"version": 1}, "unknown native HTML format")
        check(original | {"inputs": {"stdlib-markdown": "3" * 64, "qptl-html": "2" * 64}},
              "invalid API input identities")
        native_dirs = native / NATIVE_ROOT
        index = native / STDLIB_ENTRY
        initial = index.read_text()
        index.write_text(initial.replace("../../reference/", "/Qleisli/v0.3.1/reference/"))
        check(original | {"files": inventory(native, omit=RECEIPT)}, "outside the published path")
        index.write_text(initial)
        self.write(native_dirs, SEARCH, '<input id="query">')
        check(original | {"files": inventory(native, omit=RECEIPT)}, "search is missing")

    def test_native_qft_links_belong_to_their_declarations(self):
        native = self.native_release()
        receipt = native / RECEIPT
        original = json.loads(receipt.read_bytes())
        api = native / NATIVE_ROOT
        proof_link = f'<a href="../../{EVIDENCE}#lean-proof">Verification record</a>'
        cases = (
            (TRANSFORM, (("#L24", "#L44"),), "qft source link must land on its declaration"),
            (TRANSFORM, ((proof_link, ""), ("<h2>qft</h2>", f"<h2>qft</h2>{proof_link}")),
             "qft2 must link to its own Lean verification record"),
            (EVIDENCE, (("#decl-qft2", "#decl-qft"),), "verification record must link back"),
            (TRANSFORM_SOURCE, (('<span id="L24">', '<span id="L24"></span><span id="L24">'),),
             "duplicate qlidoc anchor"),
            (TRANSFORM_SOURCE, (("<span>pub unitary</span> fn qft2(", "<span>pub observe</span> fn qft2("),),
             "must document the unitary qft and qft2 declarations"),
        )
        for name, replacements, failure in cases:
            with self.subTest(failure=failure):
                page = api / name
                before = page.read_text(encoding="utf-8")
                mutated = before
                for old, new in replacements:
                    self.assertIn(old, mutated)
                    mutated = mutated.replace(old, new, 1)
                page.write_text(mutated, encoding="utf-8")
                receipt.unlink()
                write_json(receipt, original | {"files": inventory(native, omit=RECEIPT)})
                with self.assertRaisesRegex(PacketError, failure):
                    check_retained_release(native)
                page.write_text(before, encoding="utf-8")

    def test_every_native_declaration_links_its_source_and_records(self):
        native = self.native_release()
        receipt = native / RECEIPT
        original = json.loads(receipt.read_bytes())
        api = native / NATIVE_ROOT
        gate, gate_source = "modules/std/gate.html", "source/std/gate.html"
        prelude, prelude_source = "modules/std/prelude.html", "source/std/prelude.html"
        record = '<a href="../../evidence.html#bell-pair">Verification record</a>'
        self.write(api, gate, '<section id="decl-x"><h2>x</h2>'
                   f'<a href="../../{gate_source}#L3">Source</a></section>'
                   '<section id="decl-cnot"><h2>cnot</h2>'
                   f'<a href="../../{gate_source}#L7">Source</a>{record}</section>')
        self.write(api, gate_source, '<span id="L3"><span>pub</span> <span>unitary</span> fn x(</span>'
                   '<span id="L7"><span>pub unitary</span> fn cnot(control: Q&lt;Bit&gt;,</span>')
        self.write(api, prelude, '<section id="reexport-cnot"><h2>cnot</h2>'
                   f'<a href="../../{prelude_source}#L5">Source</a>'
                   '<a href="gate.html#decl-cnot">std::gate::cnot</a></section>')
        self.write(api, prelude_source, '<span id="L5"><span>pub use</span> std::gate::{x, cnot};</span>')
        evidence = api / EVIDENCE
        evidence.write_text(evidence.read_text(encoding="utf-8") + '<section id="bell-pair"><h2>bell-pair</h2>'
                            f'<a href="{gate}#decl-cnot">std::gate::cnot</a></section>', encoding="utf-8")

        def check():
            receipt.unlink()
            write_json(receipt, original | {"files": inventory(native, omit=RECEIPT)})
            check_retained_release(native)

        check()
        single_line = (api / prelude_source).read_text(encoding="utf-8")
        self.write(api, prelude_source, '<span id="L5">pub use std::gate::{</span>'
                   '<span id="L6">x, // comment with a semicolon;</span>'
                   '<span id="L7">cnot,</span><span id="L8">};</span>')
        check()
        self.write(api, prelude_source, '<span id="L5">pub use std::gate::{</span>'
                   '<span id="L6">x, /* cnot, */</span><span id="L7">};</span>'
                   '<span id="L8">pub use std::gate::cnot;</span>')
        with self.assertRaisesRegex(PacketError, "cnot source link must land on its declaration"):
            check()
        self.write(api, prelude_source, single_line)
        cases = (
            (gate, (("#L7", "#L3"),), "cnot source link must land on its declaration"),
            (gate_source, (("<span>pub unitary</span> fn cnot", "<span>unitary</span> fn cnot"),),
             "cnot source link must land on its declaration"),
            (gate, ((f"{gate_source}#L7", f"{TRANSFORM_SOURCE}#L24"),),
             "cnot must link to one source line from its own declaration"),
            (gate, ((f'<a href="../../{gate_source}#L3">Source</a>', ""),),
             "x must link to one source line from its own declaration"),
            (gate, (("<h2>x</h2>", f'<h2>x</h2><a href="../../{gate_source}#L7">Source</a>'),),
             "x must link to one source line from its own declaration"),
            (gate, (('<section id="decl-x">', '<div id="decl-x">'),), "unexpected or duplicate qlidoc anchor"),
            (gate, (("evidence.html#bell-pair", "evidence.html"),), "cnot links to a missing verification record"),
            (EVIDENCE, ((f"{gate}#decl-cnot", f"{gate}#decl-x"),),
             "cnot verification record must link back to its declaration"),
            (gate, ((record, ""),), "verification record bell-pair cites a declaration that does not link to it"),
            (prelude, (("gate.html#decl-cnot", "gate.html#decl-x"),),
             "cnot reexport must link to its original declaration"),
            (prelude, (("gate.html#decl-cnot", "../std/prelude.html#reexport-cnot"),),
             "cnot reexport must link to its original declaration"),
            (prelude_source, (("{x, cnot}", "{x}"),), "cnot source link must land on its declaration"),
        )
        for name, replacements, failure in cases:
            with self.subTest(failure=failure, name=name):
                page = api / name
                before = page.read_text(encoding="utf-8")
                mutated = before
                for old, new in replacements:
                    self.assertIn(old, mutated)
                    mutated = mutated.replace(old, new, 1)
                page.write_text(mutated, encoding="utf-8")
                with self.assertRaisesRegex(PacketError, failure):
                    check()
                page.write_text(before, encoding="utf-8")
        check()
        self.write(api, "modules/std/unlisted.html", "<h1>std::unlisted</h1>")
        with self.assertRaisesRegex(PacketError, "missing source listing for modules/std/unlisted.html"):
            check()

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

    def test_release_readiness_joins_the_site_to_the_package_and_approved_tools(self):
        root, evidence = self.root / "candidate", self.root / "evidence"
        context = dict(repository="MGYamada/Qleisli", commit=self.identity["commit"],
                       tree=self.identity["tree"], event="push", run_id="61", attempt="2")
        directory = evidence / artifact_name(context)
        site = directory / self.release.name
        shutil.copytree(self.release, site)
        manifest = (site / RECEIPT).read_bytes()
        toolchain = {"lean": "checked-pin"}
        qptl = dict(format="qleisli.release-qptl-input", version=1, candidate=self.identity,
                    context=context, toolchain=toolchain, files=inventory(site / "api/qptl"))
        source = "pub fn example() -> Bit { 0 }\n"
        std_manifest = '[qrate]\nversion="0.3.1"\n'
        std_path = "stdlib/Qlirgo.toml"
        source_path = "stdlib/src/example.qli"
        self.write(root, std_path, std_manifest)
        self.write(root, source_path, source)
        crate = archive({std_path: std_manifest.encode(), source_path: source.encode(),
                         ".cargo_vcs_info.json": json.dumps(dict(git=dict(sha1=context["commit"]))).encode()},
                        prefix="qleisli-0.3.1/")
        exact_candidate = dict(commit=context["commit"], tree=context["tree"], clean=True)
        package_report = "2" * 64
        report = dict(format="qleisli.distribution-validation", version=2, status="passed",
                      candidate=exact_candidate, package={"version": "0.3.1"}, archive_rust={},
                      package_report_sha256=package_report, crate={"sha256": digest(crate)})
        distribution = {"distribution.json": json.dumps(report).encode(), "package.crate": crate, "source.tar": b"archive"}
        pin = dict(commit="c" * 40, version="0.3.1", lock_sha256="d" * 64)
        approved = json.dumps(dict(candidate=self.identity, companion=pin)).encode()
        stdlib = dict(format="qleisli.stdlib-api-reference", version=1, status="passed", qualification="non-registry",
                      product_version="0.3.1", candidate=exact_candidate, context=context,
                      package_report_sha256=package_report, crate_sha256=digest(crate),
                      companion_commit=pin["commit"], companion_version=pin["version"],
                      companion_lock_sha256=pin["lock_sha256"],
                      effective_std=dict(name="std", version="0.3.1", edition="2026",
                                         manifest_sha256=f"sha256:{digest(std_manifest.encode())}",
                                         modules=[dict(name="std::example", sha256=f"sha256:{digest(source.encode())}")]))

        def publish_receipts(stdlib_report, qptl_report):
            for name, receipt in (("stdlib", stdlib_report), ("qptl", qptl_report)):
                self.write(directory, f"{name}-reference.json", json.dumps(receipt))
            updated = json.loads(manifest)
            updated["inputs"] = {"stdlib-markdown": file_digest(directory / "stdlib-reference.json"),
                                 "qptl-html": file_digest(directory / "qptl-reference.json")}
            self.write(site, RECEIPT, json.dumps(updated))
            return dict(result="success", outputs={"site_manifest_sha256": file_digest(site / RECEIPT)})

        def validate(job, inputs=distribution, requirements=approved):
            with patch("assemble_release_site.qptl_toolchain", return_value=toolchain):
                verify_site(root, evidence, job, context, requirements, inputs, Snapshot())

        job = publish_receipts(stdlib, qptl)
        validate(job)
        with self.assertRaisesRegex(PacketError, "missing checked same-run"):
            validate(dict(job, result="skipped"))
        with self.assertRaisesRegex(PacketError, "trusted producer digest"):
            validate(dict(job, outputs={"site_manifest_sha256": "0" * 64}))
        with self.assertRaisesRegex(PacketError, "different crate"):
            validate(job, distribution | {"package.crate": b"alternate package"})
        with self.assertRaisesRegex(PacketError, "different approved companion"):
            validate(job, requirements=json.dumps(dict(candidate=self.identity,
                                                        companion=pin | {"lock_sha256": "0" * 64})).encode())
        with self.assertRaisesRegex(PacketError, "different Qleisli candidate"):
            validate(job, requirements=json.dumps(dict(candidate=dict(self.identity, tree="0" * 40),
                                                        companion=pin)).encode())
        with self.assertRaisesRegex(PacketError, "different package producer report"):
            validate(publish_receipts(dict(stdlib, package_report_sha256="0" * 64), qptl))
        with self.assertRaisesRegex(PacketError, "different candidate or run"):
            validate(publish_receipts(stdlib, dict(qptl, context=dict(context, attempt="1"))))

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

    def test_book_lists_qlidoc_verification_records_when_present(self):
        for include_evidence in (False, True):
            with self.subTest(include_evidence=include_evidence):
                docs = self.root / f"docs-{include_evidence}"
                self.write(docs, "src/SUMMARY.md", "# Summary\n\n# Language Reference\n")
                self.write(docs, "src/reference/existing.md", "# Existing")
                markdown = self.root / f"markdown-{include_evidence}"
                self.write(markdown, "index.md", "# API")
                self.write(markdown, "modules/example.md", "# Example")
                self.write(markdown, "source/example.md", "# Example source")
                if include_evidence:
                    self.write(markdown, "evidence.md", "# Stdlib verification records")
                with patch("assemble_release_site.subprocess.run",
                           return_value=SimpleNamespace(returncode=0, stderr="")):
                    build_book(docs, markdown, inventory(markdown), self.root / "output", "/Qleisli/v0.3.1/")
                summary = (docs / "src/SUMMARY.md").read_text(encoding="utf-8")
                self.assertEqual("api/stdlib/evidence.md" in summary, include_evidence)

    def test_native_reference_has_one_book_entry(self):
        docs = self.root / "docs"
        self.write(docs, "src/SUMMARY.md", "# Summary\n\n# Reference\n")
        self.write(docs, "src/reference/existing.md", "# Existing")
        with patch("assemble_release_site.subprocess.run",
                   return_value=SimpleNamespace(returncode=0, stderr="")):
            build_book(docs, self.release, {}, self.root / "output", "/Qleisli/v0.3.2/", layout="html")
        summary = (docs / "src/SUMMARY.md").read_text(encoding="utf-8")
        self.assertIn("# Reference\n\n- [API Reference](reference/api-reference.md)", summary)
        self.assertNotIn("api/stdlib", summary)
        chapter = (docs / "src/reference/api-reference.md").read_text(encoding="utf-8")
        self.assertIn("../api/stdlib/index.html", chapter)
        self.assertIn("../api/qptl/index.html", chapter)
        self.assertFalse((docs / "src/api").exists())

    def test_native_producer_receipt_binds_tool_source_and_published_bytes(self):
        qualification = self.root / "qualification.json"
        identity = self.identity | {"product_version": "0.3.2"}
        files = {"index.html": "9" * 64}
        report = dict(format="qleisli.stdlib-api-reference", version=2, status="passed",
                      qualification="non-registry", product_version="0.3.2",
                      candidate=dict(commit=identity["commit"], tree=identity["tree"], clean=True),
                      html=files, qlidoc_index_sha256="8" * 64, tools={"qlidoc": "7" * 64}, source_id="sha256:" + "6" * 64)
        write_json(qualification, report)
        check_stdlib_qualification(qualification, file_digest(qualification), files, identity, None)
        for key in ("qlidoc_index_sha256", "tools", "source_id"):
            with self.subTest(key=key), self.assertRaisesRegex(PacketError, "must identify the qlidoc build"):
                qualification.unlink()
                write_json(qualification, report | {key: None})
                check_stdlib_qualification(qualification, file_digest(qualification), files, identity, None)

    def test_native_assembly_requires_the_package_and_audit_before_staging(self):
        checkout, stdlib, qptl = (self.root / name for name in ("checkout", "stdlib", "qptl"))
        self.write(stdlib, "index.html", "<h1>stdlib</h1>")
        identity = self.identity | {"product_version": "0.3.2"}
        release = self.root / "v0.3.2"
        with patch("assemble_release_site.candidate", return_value=identity), \
                patch("assemble_release_site.check_stdlib_qualification", return_value={}), \
                patch("assemble_release_site.build_book") as build:
            with self.assertRaisesRegex(PacketError, "requires its maintained support audit"):
                assemble(checkout, stdlib, self.root / "stdlib.json", "0" * 64,
                         qptl, self.root / "qptl.json", self.witness, release)
            build.assert_not_called()
        self.assertFalse(release.exists())

    def test_native_stdlib_input_joins_the_audit_to_the_exact_support_archive(self):
        identity = self.identity | {"product_version": "0.3.2"}
        candidate = {key: identity[key] for key in ("commit", "tree")} | {"clean": True}
        context = dict(run_id="71", attempt="2")
        manifest = b'[qrate]\nversion = "0.3.2"\n'
        src = b"pub fn example() -> Bit { 0 }\n"
        cargo = b'[package]\nname = "qleisli-tooling"\nversion = "0.3.2"\n'
        files = {"stdlib/Qlirgo.toml": File(manifest), "stdlib/src/example.qli": File(src),
                 "Cargo.toml": File(cargo)}
        package = self.root / "support.crate"
        raw = archive({name: item.data for name, item in files.items()} | {"Cargo.toml.orig": cargo},
                      prefix="qleisli-tooling-0.3.2/")
        package.write_bytes(raw)
        package_sha = digest(raw)
        std = dict(manifest_sha256="sha256:" + digest(manifest),
                   modules=[dict(name="std::example", sha256="sha256:" + digest(src))])
        pin = dict(commit="c" * 40, version="0.3.2", locks={name: "1" * 64 for name in WORKSPACES})
        tools = {name: str(n) * 64 for n, name in enumerate(("qlidoc", "qlirgo", "qlilint", "qlifmt"), 1)}
        workspaces = {name: dict(original_lock_sha256=sha) for name, sha in pin["locks"].items()}
        workspaces["."]["tools"] = tools
        common = dict(candidate=candidate, context=context, product_version="0.3.2",
                      companion_commit=pin["commit"], support_package_sha256=package_sha,
                      kernel_sha256="4" * 64, native_runtime_report_sha256="5" * 64)
        audit = dict(status="passed", product_version="0.3.2", companion_version="0.3.2",
                     effective_std=std, kernel_sha256="4" * 64, std_manifest_sha256=digest(manifest),
                     tools={name: tools[name] for name in ("qlirgo", "qlilint", "qlifmt")})
        report = dict(common, format="qleisli.maintained-support-source-check", version=1,
                      workspaces=workspaces, audit=audit)
        reference = dict(common, source_count=1, source_id=source_id({"std/example.qli": src}),
                         effective_std=std, companion_version="0.3.2",
                         companion_workspaces=workspaces, tools=tools)
        path = self.root / "maintained.json"

        def verify(overrides, **changes):
            path.write_text(json.dumps(report | overrides), encoding="utf-8")
            qualified = reference | {"support_audit_sha256": file_digest(path)} | changes
            return verify_stdlib_support(self.root, qualified, identity, context, path, package)

        with patch("check_maintained_support.selected_pin", return_value=pin), \
                patch("check_maintained_support.support_files",
                      return_value=(files, {"source_tree": identity["tree"]})):
            self.assertEqual(verify({}), (file_digest(path), package_sha))
            with self.assertRaisesRegex(DistributionError, "different maintained support audit"):
                verify({}, support_audit_sha256="0" * 64)
            with self.assertRaisesRegex(DistributionError, "same candidate or run"):
                verify({"context": {"run_id": "71", "attempt": "1"}})
            with self.assertRaisesRegex(DistributionError, "audited companion"):
                verify({}, tools=tools | {"qlidoc": "0" * 64})
            with self.assertRaisesRegex(DistributionError, "sources differ"):
                verify({}, source_id="sha256:" + "0" * 64)
            package.write_bytes(b"other crate")
            with self.assertRaisesRegex(DistributionError, "different support package"):
                verify({})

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
