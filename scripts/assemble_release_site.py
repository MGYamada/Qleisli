#!/usr/bin/env python3
"""Assemble a candidate's Book and API references and retain immutable Pages releases.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
from functools import partial
import hashlib
from html.parser import HTMLParser
from http.client import HTTPConnection
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from threading import Thread
import tomllib
from urllib.parse import quote, unquote, urlsplit

from check_book import URLBase, check_book, resolve_local
from check_distribution import clean_candidate
from check_maintained_support import verify_stdlib_support
from qptl_project_pages import SEARCH_INDEX, stage_project_reference
from check_ratification_packet import PacketError, json_object
from check_release_ready import COMMIT, SHA, capture_context, envelope, require, write_json
from stdlib_site import (
    API_CHAPTER, EVIDENCE, NATIVE_PATHS, NATIVE_ROOT, TRANSFORM, parse, reference_format, verify_book_link,
    verify_native_anchors,
)
from v032_pages_evidence import verify_pair

ROOT = Path(__file__).resolve().parents[1]
MOUNT = "/Qleisli/"
VERSION = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+")
RELEASE_DIR = re.compile(r"v[0-9]+\.[0-9]+\.[0-9]+")
RECEIPT = "release-site.json"
STDLIB_ENTRY = "api/stdlib/index.html"
QPTL_ENTRY = "api/qptl/index.html"
GITHUB_PAGES_MAX_BYTES = 1_000_000_000
V031_PAGES_COMMIT = "37f3cb7b62d62f92e3fa26517819357fb719cc37"
V031_MANIFEST_SHA256 = "6cef6dd1055aa39d8b345a4bccddc806a1d94bd8f7b039b6a97a04208b867bb1"


def published_manifests():
    """Record successful promotions here from their independent approved inputs."""
    return {"v0.3.1": V031_MANIFEST_SHA256}


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(root, *, omit=None):
    require(root.is_dir() and not root.is_symlink(), f"missing or linked directory: {root}")
    files = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"linked site input: {path}")
        if path.is_dir():
            continue
        require(path.is_file(), f"unexpected site entry: {path}")
        name = path.relative_to(root).as_posix()
        if name != omit:
            files[name] = file_digest(path)
    return files


def candidate(root):
    identity = clean_candidate(root)
    version = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
    require(VERSION.fullmatch(version), "versioned Pages builds require a stable product version")
    return dict(product_version=version, commit=identity["commit"], tree=identity["tree"])


def current_context(root):
    return capture_context(root, os.environ) if os.environ.get("GITHUB_ACTIONS") == "true" else None


def qptl_toolchain(root):
    qptl = root / "qptl"
    workspace = qptl / "docbuild"
    pin = (qptl / "lean-toolchain").read_text().strip()
    require((workspace / "lean-toolchain").read_text().strip() == pin
            and (root / "lean/lean-toolchain").read_text().strip() == pin,
            "QPTL docs and release Lean pins differ")
    packages = json_object((workspace / "lake-manifest.json").read_bytes(), "QPTL docs lock")["packages"]
    docs = {row["name"].strip("«»"): row.get("rev") for row in packages}
    qptl_lock = json_object((qptl / "lake-manifest.json").read_bytes(), "QPTL lock")["packages"]
    required = {row["name"]: row["rev"] for row in qptl_lock if row["type"] == "git"}
    require(required.get("mathlib") and all(docs.get(name) == rev for name, rev in required.items()),
            "QPTL docs and library dependency locks differ")
    config = tomllib.loads((workspace / "lakefile.toml").read_text())
    declared = {row["name"]: row for row in config["require"]}
    require(declared.get("qptl", {}).get("path") == ".."
            and docs.get("doc-gen4") == declared.get("doc-gen4", {}).get("rev")
            and isinstance(docs.get("doc-gen4"), str) and COMMIT.fullmatch(docs["doc-gen4"]),
            "QPTL doc-gen4 workspace is missing its exact dependency pin")
    return dict(lean=pin, mathlib=docs["mathlib"], doc_gen4=docs["doc-gen4"],
                lock_sha256=file_digest(workspace / "lake-manifest.json"))


def record_qptl(root, directory, record):
    root, directory = root.resolve(), directory.resolve()
    workspace = root / "qptl/docbuild"
    require(directory == workspace / ".lake/build/doc", "select the candidate's Lake documentation output")
    require(not record.resolve().is_relative_to(directory), "QPTL receipt must be outside the HTML")
    identity, context = candidate(root), current_context(root)
    toolchain = qptl_toolchain(root)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=workspace, text=True)
    lean = toolchain["lean"].rsplit(":v", 1)[-1]
    require(version.startswith(f"Lean (version {lean},"), "doc-gen4 used a different Lean")
    for name, pin in (("mathlib", toolchain["mathlib"]), ("doc-gen4", toolchain["doc_gen4"])):
        checkout = workspace / ".lake/packages" / name
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
        require(actual == pin, f"QPTL docs used a different {name} checkout")
    files = inventory(directory)
    require("index.html" in files, "missing QPTL API index")
    require(candidate(root) == identity and current_context(root) == context,
            "candidate changed during QPTL API recording")
    write_json(record, dict(format="qleisli.release-qptl-input", version=1, candidate=identity,
                            context=context, toolchain=toolchain, files=files))


def read_qptl(root, directory, record, identity, context):
    raw = record.read_bytes()
    files = inventory(directory)
    validate_qptl(root, raw, files, identity, context)
    return files, hashlib.sha256(raw).hexdigest()


def validate_qptl(root, raw, files, identity, context):
    receipt = json_object(raw, "QPTL input receipt")
    envelope(receipt, "release-qptl-input", {"candidate", "context", "toolchain", "files"})
    require(receipt["candidate"] == identity and receipt["context"] == context,
            "QPTL output is for a different candidate or run")
    require(receipt["toolchain"] == qptl_toolchain(root), "QPTL API used a different toolchain or dependencies")
    require(files and receipt["files"] == files, "QPTL HTML differs from its input receipt")


def read_stdlib_reference(raw, expected_digest, identity, context):
    require(isinstance(expected_digest, str) and SHA.fullmatch(expected_digest)
            and hashlib.sha256(raw).hexdigest() == expected_digest,
            "stdlib API qualification differs from the producer digest")
    report = json_object(raw, "stdlib API qualification")
    layout = reference_format(identity["product_version"])
    require(report.get("format") == "qleisli.stdlib-api-reference"
            and type(report.get("version")) is int and report["version"] == (2 if layout == "html" else 1)
            and ("markdown" not in report if layout == "html" else "html" not in report)
            and report.get("status") == "passed" and report.get("qualification") == "non-registry",
            "unknown or failed stdlib API qualification")
    require(report.get("product_version") == identity["product_version"]
            and report.get("candidate") == dict(commit=identity["commit"], tree=identity["tree"], clean=True)
            and report.get("context") == context, "stdlib API qualification is for a different candidate or run")
    require(context is None or layout == "html" or isinstance(report.get("package_report_sha256"), str)
            and SHA.fullmatch(report["package_report_sha256"]),
            "hosted stdlib API must identify its checked package report")
    if layout == "html":
        require(isinstance(report.get("qlidoc_index_sha256"), str) and SHA.fullmatch(report["qlidoc_index_sha256"])
                and isinstance(report.get("tools"), dict)
                and isinstance(report["tools"].get("qlidoc"), str) and SHA.fullmatch(report["tools"]["qlidoc"])
                and isinstance(report.get("source_id"), str) and report["source_id"].startswith("sha256:")
                and SHA.fullmatch(report["source_id"].removeprefix("sha256:")),
                "native stdlib receipt must identify the qlidoc build, raw index and source bytes")
    return report


def check_stdlib_qualification(qualification, expected_digest, files, identity, context):
    report = read_stdlib_reference(qualification.read_bytes(), expected_digest, identity, context)
    require(files and report.get(reference_format(identity["product_version"])) == files,
            "stdlib API qualification has a different document inventory")
    return report


def build_book(source, stdlib_input, stdlib, destination, site_path, *, layout="markdown"):
    native = layout == "html"
    if not native:
        require("index.md" in stdlib and any(path.startswith("modules/") and path.endswith(".md") for path in stdlib),
                "qlidoc Markdown needs an index and public module pages")
        stdlib_source = source / "src/api/stdlib"
        shutil.copytree(stdlib_input, stdlib_source)
        require(inventory(stdlib_source) == stdlib, "staged qlidoc Markdown differs from its input receipt")
    chapter = source / "src/reference/api-reference.md"
    extension = "html" if native else "md"
    with chapter.open("x", encoding="utf-8") as output:
        output.write("# API Reference\n\n"
                     f"- [Qleisli standard library API](../api/stdlib/index.{extension})\n"
                     "- [QPTL Lean API](../api/qptl/index.html)\n")
    summary_path = source / "src/SUMMARY.md"
    summary = summary_path.read_text(encoding="utf-8")
    headings = [title for title in ("\n# Reference\n", "\n# Language Reference\n") if title in summary]
    require(len(headings) == 1, "Book summary must have exactly one Reference section")
    heading = headings[0]
    chapters = ["", "- [API Reference](reference/api-reference.md)"]
    if not native:
        chapters.append("  - [Qleisli standard library API](api/stdlib/index.md)")
        if "evidence.md" in stdlib:
            chapters.append("    - [Verification records](api/stdlib/evidence.md)")
        for name in stdlib:
            if name.startswith("modules/") and name.endswith(".md"):
                module = name.removeprefix("modules/")
                source_page = f"source/{module}"
                require(source_page in stdlib, f"missing qlidoc source listing: {source_page}")
                title = module.removesuffix(".md").replace("/", "::")
                chapters.extend((f"    - [{title}](api/stdlib/{quote(name)})",
                                 f"      - [Source](api/stdlib/{quote(source_page)})"))
    summary_path.write_text(summary.replace(heading, heading + "\n".join(chapters) + "\n", 1), encoding="utf-8")
    settings = dict(os.environ, MDBOOK_OUTPUT__HTML__SITE_URL=site_path)
    build = subprocess.run(["mdbook", "build", str(source), "--dest-dir", str(destination)],
                           env=settings, check=True, stderr=subprocess.PIPE, text=True)
    sys.stderr.write(build.stderr)
    # mdBook can report an include error and still exit with status zero.
    require(not re.search(r"^\s*ERROR ", build.stderr, re.MULTILINE), "mdBook reported a rendering error")


class TheoremSource(HTMLParser):
    """Read a declaration's own source link from the pinned doc-gen4 HTML structure."""

    def __init__(self, theorem):
        super().__init__(convert_charrefs=True)
        self.theorem = theorem
        self.depth = 0
        self.declaration = None
        self.source = None
        self.is_theorem = False
        self.links = []

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if tag == "div":
            self.depth += 1
            classes = (attrs.get("class") or "").split()
            if attrs.get("id") == self.theorem and "decl" in classes:
                self.declaration = self.depth
            elif self.declaration is not None:
                if "theorem" in classes:
                    self.is_theorem = True
                if "gh_link" in classes:
                    self.source = self.depth
        elif tag == "a" and self.source is not None and attrs.get("href"):
            self.links.append(attrs["href"])

    def handle_endtag(self, tag):
        if tag == "div":
            if self.depth == self.source:
                self.source = None
            if self.depth == self.declaration:
                self.declaration = None
            self.depth -= 1


def theorem_source(site, identity, witness):
    module = Path(witness["page"])
    chapter = site / "api/qptl" / module
    require(module.suffix == ".html" and not module.is_absolute()
            and chapter.resolve().is_relative_to(site / "api/qptl") and chapter.is_file(),
            "missing QPTL theorem page")
    parser = TheoremSource(witness["theorem"])
    parser.feed(chapter.read_text(encoding="utf-8"))
    parser.close()
    require(parser.is_theorem and len(parser.links) == 1, "missing QPTL theorem source link")
    link = urlsplit(parser.links[0])
    expected = f"/MGYamada/Qleisli/blob/{identity['commit']}/qptl/{module.with_suffix('.lean').as_posix()}"
    require(link.scheme == "https" and link.netloc == "github.com" and not link.query
            and unquote(link.path) == expected and re.fullmatch(r"L[1-9][0-9]*(?:-L[1-9][0-9]*)?", link.fragment),
            "QPTL theorem source does not identify its module at the candidate commit")


def check_release_payload(site, identity, witness):
    site = site.resolve()
    prefix = f"{MOUNT}v{identity['product_version']}/"
    # Check all rendered Book and stdlib links. The separately generated QPTL
    # tree is checked through its entry point and its theorem/search witnesses.
    errors, _ = check_book(site, prefix, external_html_roots=(Path("api/qptl"),))
    require(not errors, "\n".join(errors))
    chapter = site / API_CHAPTER
    require(chapter.is_file(), "missing API Reference chapter")
    destinations = set()
    for link in parse(chapter).references:
        if link.attribute != "href" or link.is_base:
            continue
        local = resolve_local(site, URLBase(chapter), link.target, prefix)
        if local is not None:
            target = local[0].path
            if target.is_dir():
                target /= "index.html"
            destinations.add(target)
    require({site / STDLIB_ENTRY, site / QPTL_ENTRY} <= destinations,
            "API Reference must link to both APIs in the same release")
    if reference_format(identity["product_version"]) == "html":
        verify_native_anchors(site, prefix)
    theorem_source(site, identity, witness)
    asset = (site / "api/qptl" / witness["asset"]).resolve()
    require(asset.is_relative_to(site / "api/qptl") and asset.is_file() and asset.stat().st_size > 0,
            "missing QPTL dependency or search asset")


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format, *args):
        pass


def check_release_mount(site, identity, witness, staging, *, retained_v031=None, retained_native=(), chromium=None):
    # Use a separate HTTP document root to reproduce the project Pages mount.
    http_root = staging / "http"
    mount = http_root / MOUNT.strip("/")
    mount.mkdir(parents=True)
    (mount / site.name).symlink_to(site, target_is_directory=True)
    handler = partial(QuietHandler, directory=str(http_root))
    files = {"index.html", API_CHAPTER, STDLIB_ENTRY, QPTL_ENTRY,
             "api/qptl/" + witness["page"], "api/qptl/" + witness["asset"]}
    if reference_format(identity["product_version"]) == "html":
        files.update(f"{NATIVE_ROOT}/{path}" for path in NATIVE_PATHS)
    paths = {f"{site.name}/{path}": site / path for path in files}
    if retained_v031 is not None:
        (mount / retained_v031.name).symlink_to(retained_v031, target_is_directory=True)
        deep_link = f"{NATIVE_ROOT}/{TRANSFORM}"
        require("qft-public" in parse(retained_v031 / deep_link).anchors,
                "missing retained v0.3.1 QFT declaration link")
        paths[f"{retained_v031.name}/{deep_link}"] = retained_v031 / deep_link
    # Only mount sites already validated against the independent publication
    # register. A staged candidate or an unregistered mirror entry is no pin.
    for previous in retained_native:
        (mount / previous.name).symlink_to(previous, target_is_directory=True)
        verify_native_anchors(previous, f"{MOUNT}{previous.name}/")
        for item in [API_CHAPTER, *(f"{NATIVE_ROOT}/{path}" for path in NATIVE_PATHS)]:
            paths[f"{previous.name}/{item}"] = previous / item
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = Thread(target=server.serve_forever)
        thread.start()
        try:
            for path, expected in sorted(paths.items()):
                connection = HTTPConnection(*server.server_address, timeout=10)
                try:
                    url = f"{MOUNT}{quote(path)}"
                    connection.request("GET", url)
                    response = connection.getresponse()
                    require(response.status == 200 and response.read() == expected.read_bytes(),
                            f"wrong response at the project Pages mount: {url}")
                finally:
                    connection.close()
            if chromium is not None:
                require(retained_v031 is not None and reference_format(identity["product_version"]) == "html",
                        "browser rehearsal requires the retained v0.3.1 and a native API")
                subprocess.run(["node", ROOT / "scripts/check_stdlib_mount.cjs", chromium,
                                f"http://127.0.0.1:{server.server_port}", site.name,
                                *(previous.name for previous in retained_native)], check=True, timeout=120)
        finally:
            server.shutdown()
            thread.join()


def assemble(root, stdlib, stdlib_receipt, stdlib_sha256, qptl, qptl_record, witness, output,
             *, support_audit=None, support_package=None, baseline=None, pages_replay=None):
    root, output = root.resolve(), output.resolve()
    identity, context = candidate(root), current_context(root)
    require(not any(output.is_relative_to(path.resolve()) for path in (root, stdlib, qptl)),
            "write the release site outside its inputs")
    require(output.name == f"v{identity['product_version']}", "release site output directory must match the version")
    require(not output.exists(), f"release Pages output already exists: {output}")
    stdlib_files = inventory(stdlib)
    report = check_stdlib_qualification(stdlib_receipt, stdlib_sha256, stdlib_files, identity, context)
    layout = reference_format(identity["product_version"])
    baseline_files = None
    if baseline is not None:
        require(layout == "html" and baseline.name == "v0.3.1",
                "the QPTL reference needs the retained v0.3.1 site")
        baseline_files = check_retained_release(baseline, V031_MANIFEST_SHA256)["files"]
    support_inputs = ()
    if layout == "html":
        require(support_audit is not None and support_package is not None,
                "native stdlib API requires its maintained support audit and exact support package")
        support_inputs = (support_audit, support_package)
        if pages_replay is None:
            require("pages_replay" not in report, "Pages replay requires the original maintained support audit")
            support_digests = verify_stdlib_support(root, report, identity, context, *support_inputs)
        else:
            require("pages_replay" in report, "missing Pages replay record")
            support_digests = verify_pair(root, report, identity, context, *support_inputs, pages_replay,
                                          (stdlib / EVIDENCE).read_bytes())
            support_inputs += (pages_replay / "ordinary/stdlib/reference.json", pages_replay / "ordinary/report.json")
    else:
        require(support_audit is None and support_package is None and pages_replay is None,
                "Markdown stdlib API uses the versioned compiler package qualification")
    qptl_files, qptl_sha256 = read_qptl(root, qptl, qptl_record, identity, context)
    with tempfile.TemporaryDirectory(prefix="qleisli-release-site-", dir=output.parent) as temporary:
        staging = Path(temporary).resolve()
        site = staging / f"v{identity['product_version']}"
        prefix = f"{MOUNT}{site.name}/"
        source = staging / "docs"
        shutil.copytree(root / "docs", source)
        shutil.copytree(root / "governance", staging / "governance")
        shutil.copytree(root / "assets/lockup", staging / "assets/lockup")
        build_book(source, stdlib, stdlib_files, site, prefix, layout=layout)
        if layout == "html":
            native = site / NATIVE_ROOT
            shutil.copytree(stdlib, native)
            require(inventory(native) == stdlib_files, "staged native HTML differs from its input receipt")
            verify_book_link(site / STDLIB_ENTRY, report["qlidoc_index_sha256"])
        if layout == "html":
            require(witness["asset"] == SEARCH_INDEX, "check the published QPTL search index")
            stage_project_reference(qptl, site / "api/qptl", qptl_files, baseline_files or {})
        else:
            shutil.copytree(qptl, site / "api/qptl")
        require(inventory(stdlib) == stdlib_files and inventory(qptl) == qptl_files,
                "release API inputs changed during assembly")
        check_release_payload(site, identity, witness)
        qptl_source = root / "qptl" / Path(witness["page"]).with_suffix(".lean")
        require(qptl_source.is_file(), "the QPTL theorem source is absent from the candidate")
        check_release_mount(site, identity, witness, staging, retained_v031=baseline)
        require(candidate(root) == identity and current_context(root) == context,
                "candidate changed during Pages assembly")
        require(file_digest(stdlib_receipt) == stdlib_sha256 and file_digest(qptl_record) == qptl_sha256,
                "API receipts changed during Pages assembly")
        if support_inputs:
            require(tuple(file_digest(path) for path in support_inputs) == support_digests,
                    "maintained support inputs changed during Pages assembly")
        inputs = {f"stdlib-{layout}": stdlib_sha256, "qptl-html": qptl_sha256}
        write_json(site / RECEIPT, dict(format="qleisli.release-site", version=2 if layout == "html" else 1, candidate=identity,
                                        inputs=inputs, witness=witness, files=inventory(site)))
        require(not output.exists(), f"release Pages output already exists: {output}")
        site.rename(output)


def check_retained_release(root, manifest_sha256=None):
    files = inventory(root, omit=RECEIPT)
    raw = (root / RECEIPT).read_bytes()
    require(manifest_sha256 is None or hashlib.sha256(raw).hexdigest() == manifest_sha256,
            "release manifest differs from the approved input")
    receipt = json_object(raw, "retained release site")
    release_version = root.name.removeprefix("v")
    require(RELEASE_DIR.fullmatch(root.name), f"wrong retained release identity: {root}")
    layout = reference_format(release_version)
    fields = {"candidate", "inputs", "witness", "files"}
    if layout == "markdown":
        envelope(receipt, "release-site", fields)
    else:
        require(receipt.keys() == {"format", "version", *fields}
                and receipt["format"] == "qleisli.release-site" and type(receipt["version"]) is int
                and receipt["version"] == 2, "release-site: unknown native HTML format/version")
    inputs = receipt["inputs"]
    require(isinstance(inputs, dict) and inputs.keys() == {f"stdlib-{layout}", "qptl-html"}
            and all(isinstance(value, str) and SHA.fullmatch(value) for value in inputs.values()),
            "invalid API input identities in release manifest")
    identity = receipt["candidate"]
    require(type(identity) is dict and identity.keys() == {"product_version", "commit", "tree"}
            and release_version == identity["product_version"]
            and all(type(identity[key]) is str and COMMIT.fullmatch(identity[key]) for key in ("commit", "tree")),
            f"wrong retained release identity: {root}")
    require(files == receipt["files"] and {API_CHAPTER, STDLIB_ENTRY, QPTL_ENTRY} <= files.keys(),
            f"retained release site payload differs from its record: {root}")
    check_release_payload(root, identity, receipt["witness"])
    return receipt


def other_native_sites(staged, selected, published):
    return tuple(staged / name for name in sorted(published)
                 if name != selected and reference_format(name[1:]) == "html")


def compose(book, retained, release, output, *, release_manifest_sha256=None):
    """Build the full Pages payload without changing any published input directory."""
    _compose(book, retained, release, output, published_manifests(), release_manifest_sha256)


def _compose(book, retained, release, output, published, release_manifest_sha256=None):
    output = output.resolve()
    require((release is None and release_manifest_sha256 is None)
            or (release is not None and isinstance(release_manifest_sha256, str) and SHA.fullmatch(release_manifest_sha256)),
            "release promotion requires a trusted manifest digest")
    require(not any(output.is_relative_to(path.resolve()) for path in (book, retained, release) if path is not None),
            "write the full Pages site outside its inputs")
    require(not output.exists(), f"Pages output already exists: {output}")
    root_files = inventory(book)
    require({"index.html", "404.html"} <= root_files.keys(), "missing main Book entry pages")
    require(not any(RELEASE_DIR.fullmatch(path.name) for path in book.iterdir()),
            "main Book may not supply versioned directories")
    retained_releases = [] if retained is None else [
        folder for folder in sorted(retained.iterdir()) if RELEASE_DIR.fullmatch(folder.name)
    ]
    require(release is None or RELEASE_DIR.fullmatch(release.name), "expected a versioned Pages release directory")
    new_native = release is not None and reference_format(release.name[1:]) == "html"
    needs_baseline = new_native or any(reference_format(folder.name[1:]) == "html" for folder in retained_releases)
    if needs_baseline:
        require(any(folder.name == "v0.3.1" for folder in retained_releases),
                "native Pages release requires the published v0.3.1 baseline")
    # Only a separately verified manual promotion may introduce a new digest.
    # Never discover either a trusted version or its digest from the mirror.
    approved = published.copy()
    versions = {folder.name for folder in retained_releases}
    if release is not None:
        require(approved.get(release.name, release_manifest_sha256) == release_manifest_sha256,
                "cannot replace an immutable Pages release manifest")
        approved[release.name] = release_manifest_sha256
        versions.add(release.name)
    require(not versions - approved.keys(),
            f"unregistered Pages release: {sorted(versions - approved.keys())}")
    require(not approved.keys() - versions,
            f"missing published Pages release: {sorted(approved.keys() - versions)}")
    with tempfile.TemporaryDirectory(prefix="qleisli-pages-", dir=output.parent) as temporary:
        staging = Path(temporary).resolve()
        staged = staging / "full-site"
        shutil.copytree(book, staged)
        require(inventory(staged) == root_files, "main Book changed during staging")
        for folder in retained_releases:
            expected = approved[folder.name]
            require(isinstance(expected, str) and SHA.fullmatch(expected),
                    f"missing approved Pages manifest digest: {folder.name}")
            record = check_retained_release(folder, expected)
            shutil.copytree(folder, staged / folder.name)
            require(check_retained_release(staged / folder.name, expected) == record, "release changed during retention")
        if release is not None:
            record = check_retained_release(release, release_manifest_sha256)
            target = staged / release.name
            if not target.exists():
                shutil.copytree(release, target)
            require(check_retained_release(target, release_manifest_sha256) == record, "release changed during staging")
            if new_native:
                check_release_mount(target, record["candidate"], record["witness"], staging,
                                    retained_v031=staged / "v0.3.1",
                                    retained_native=other_native_sites(staged, release.name, published))
        size = sum(path.stat().st_size for path in staged.rglob("*") if path.is_file())
        require(size <= GITHUB_PAGES_MAX_BYTES,
                f"composed site is {size:,} bytes, above the GitHub Pages limit of {GITHUB_PAGES_MAX_BYTES:,}")
        require(not output.exists(), f"Pages output already exists: {output}")
        staged.rename(output)


def rehearse(book, release, manifest_sha256, *, baseline=None, chromium=None):
    with tempfile.TemporaryDirectory(prefix="qleisli-pages-rehearsal-") as temporary:
        work = Path(temporary).resolve()
        published = work / "published"
        compose(book, baseline, release, published, release_manifest_sha256=manifest_sha256)
        next_book = work / "next-book"
        shutil.copytree(book, next_book)
        index = next_book / "index.html"
        first_index = index.read_bytes()
        index.write_bytes(first_index + b"\n<!-- rehearsal of a later main Book build -->\n")
        refreshed = work / "refreshed"
        # Simulate registering the checked rehearsal input, without publishing it.
        pins = published_manifests() | {release.name: manifest_sha256}
        _compose(next_book, published, None, refreshed, pins)
        retained = refreshed / release.name
        receipt = check_retained_release(retained, manifest_sha256)
        require((refreshed / "index.html").read_bytes() == index.read_bytes()
                and (published / "index.html").read_bytes() == first_index,
                "next main Book did not replace the root independently of the release")
        previous = refreshed / "v0.3.1" if reference_format(receipt["candidate"]["product_version"]) == "html" else None
        check_release_mount(retained, receipt["candidate"], receipt["witness"], work,
                            retained_v031=previous, retained_native=other_native_sites(refreshed, release.name, pins),
                            chromium=chromium)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    record = commands.add_parser("record-qptl")
    record.add_argument("--root", type=Path, default=ROOT)
    record.add_argument("--input", type=Path, required=True)
    record.add_argument("--output", type=Path, required=True)
    release = commands.add_parser("assemble")
    release.add_argument("--root", type=Path, default=ROOT)
    for name in ("stdlib", "stdlib-receipt", "qptl", "qptl-record", "output"):
        release.add_argument("--" + name, type=Path, required=True)
    release.add_argument("--stdlib-sha256", required=True)
    release.add_argument("--support-audit", type=Path)
    release.add_argument("--support-package", type=Path)
    release.add_argument("--baseline", type=Path, help="verified v0.3.1 site for dependency links")
    release.add_argument("--theorem-page", required=True)
    release.add_argument("--theorem", required=True)
    release.add_argument("--qptl-asset", required=True)
    pages = commands.add_parser("compose")
    pages.add_argument("--book", type=Path, required=True)
    pages.add_argument("--retained", type=Path)
    pages.add_argument("--release", type=Path)
    pages.add_argument("--release-manifest-sha256")
    pages.add_argument("--output", type=Path, required=True)
    trial = commands.add_parser("rehearse")
    trial.add_argument("--book", type=Path, required=True)
    trial.add_argument("--release", type=Path, required=True)
    trial.add_argument("--release-manifest-sha256", required=True)
    trial.add_argument("--retained", type=Path)
    trial.add_argument("--chromium", type=Path, help="Exercise the mixed native API with Playwright and this browser")
    args = parser.parse_args()
    try:
        if args.command == "record-qptl":
            record_qptl(args.root, args.input, args.output)
        elif args.command == "assemble":
            assemble(args.root, args.stdlib, args.stdlib_receipt, args.stdlib_sha256, args.qptl, args.qptl_record,
                     dict(page=args.theorem_page, theorem=args.theorem, asset=args.qptl_asset), args.output,
                     support_audit=args.support_audit, support_package=args.support_package, baseline=args.baseline)
        elif args.command == "rehearse":
            rehearse(args.book, args.release, args.release_manifest_sha256, baseline=args.retained, chromium=args.chromium)
        else:
            compose(args.book, args.retained, args.release, args.output,
                    release_manifest_sha256=args.release_manifest_sha256)
    except (PacketError, OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as failure:
        print(f"release Pages: {failure}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
