"""Check the published layout of qlidoc's native stdlib reference.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import hashlib
from html.parser import HTMLParser
import re
from typing import NamedTuple

from check_book import BookHTMLParser, URLBase, resolve_local
from check_docs import rust_code
from check_release_ready import require

API_CHAPTER = "reference/api-reference.html"
NATIVE_ROOT = "api/stdlib"
INDEX = "index.html"
SEARCH = "search.html"
MODULES = "modules"
SOURCES = "source"
TRANSFORM = "modules/std/transform.html"
TRANSFORM_SOURCE = "source/std/transform.html"
EVIDENCE = "evidence.html"
ASSETS = ("assets/qlidoc.css", "assets/qlidoc.js")
NATIVE_PATHS = (INDEX, SEARCH, TRANSFORM, TRANSFORM_SOURCE, EVIDENCE, *ASSETS)
BOOK_LINK = b'<p><a href="../../reference/api-reference.html">Back to the Qleisli Book</a></p>'
HEADING = b"<h1>Standard library</h1>"
# qlidoc gives each public declaration a `decl-` section and each public
# reexport a `reexport-` section on its module page.
DECLARATION_ANCHOR = re.compile(r"(decl|reexport)-(.+)")
SOURCE_LINE = re.compile(r"L[1-9][0-9]*")
SEARCH_RESULT = re.compile(r"modules/[^#]+\.html#.+")


def reference_format(version):
    release = version.partition("-")[0].partition("+")[0]
    return "html" if tuple(map(int, release.split("."))) >= (0, 3, 2) else "markdown"


def add_book_link(index):
    raw = index.read_bytes()
    require(raw.count(HEADING) == 1 and BOOK_LINK not in raw, "unexpected qlidoc stdlib index")
    index.write_bytes(raw.replace(HEADING, HEADING + BOOK_LINK, 1))
    return hashlib.sha256(raw).hexdigest()


def verify_book_link(index, raw_digest):
    data = index.read_bytes()
    require(data.count(BOOK_LINK) == 1 and data.count(HEADING + BOOK_LINK) == 1
            and hashlib.sha256(data.replace(BOOK_LINK, b"", 1)).hexdigest() == raw_digest,
            "native index differs from the qlidoc index plus the Book link")


def parse(path):
    parser = BookHTMLParser()
    parser.feed(path.read_text(encoding="utf-8"))
    parser.close()
    return parser.page


def links(site, path, page, prefix, attribute="href"):
    return {
        (local[0].path, local[1])
        for link in page.references
        if link.attribute == attribute and not link.is_base
        if (local := resolve_local(site, URLBase(path), link.target, prefix)) is not None
    }


class AnchoredElements(HTMLParser):
    def __init__(self, tag, anchors):
        super().__init__(convert_charrefs=True)
        self.tag = tag
        self.anchors = anchors
        self.elements = {}
        self.active = None
        self.depth = 0

    def handle_starttag(self, tag, attrs):
        anchor = next((value for key, value in attrs if key == "id"), None)
        if anchor in self.anchors:
            require(tag == self.tag and anchor not in self.elements and self.active is None,
                    f"unexpected or duplicate qlidoc anchor: {anchor}")
            self.active = BookHTMLParser(), []
            self.elements[anchor] = self.active
        if self.active is not None:
            if tag == self.tag:
                self.depth += 1
            self.active[0].handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if self.active is not None and tag == self.tag:
            self.depth -= 1
            if self.depth == 0:
                self.active = None

    def handle_data(self, data):
        if self.active is not None:
            self.active[1].append(data)


def elements(path, tag, anchors):
    parser = AnchoredElements(tag, anchors)
    parser.feed(path.read_text(encoding="utf-8"))
    parser.close()
    require(parser.active is None and parser.elements.keys() == anchors,
            f"missing or unclosed qlidoc anchor in {path.name}")
    return {anchor: (scope.page, "".join(content))
            for anchor, (scope, content) in parser.elements.items()}


class TaggedIds(HTMLParser):
    def __init__(self, tag):
        super().__init__(convert_charrefs=True)
        self.tag = tag
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        if tag == self.tag:
            self.ids.update(value for key, value in attrs if key == "id" and value)


def tagged_ids(path, tag):
    parser = TaggedIds(tag)
    parser.feed(path.read_text(encoding="utf-8"))
    parser.close()
    return parser.ids


class Declaration(NamedTuple):
    kind: str
    name: str
    line: str
    records: frozenset


def record_citations(site, native, prefix):
    """Map each verification record to the declarations it links to."""
    modules, proof = native / MODULES, native / EVIDENCE
    return {
        record: {(target, anchor) for target, anchor in links(site, proof, page, prefix)
                 if target.is_relative_to(modules) and DECLARATION_ANCHOR.fullmatch(anchor)}
        for record, (page, _) in elements(proof, "section", tagged_ids(proof, "section")).items()
    }


def reexport_declares(source_lines, line, name):
    """Check the leaf name of the public import starting at the linked line."""
    if not re.match(r"\s*pub\b", source_lines[line]):
        return False
    number = int(line[1:])
    parts = []
    while (text := source_lines.get(f"L{number}")) is not None:
        before, separator, _ = text.partition(";")
        parts.append(before)
        if separator:
            declaration = re.fullmatch(r"\s*pub\s+use\s+([\w\s:{},]+)", "\n".join(parts))
            return declaration is not None and re.search(
                rf"(?<!\w){re.escape(name)}\s*(?=[,}}]|$)", declaration[1]) is not None
        number += 1
    return False


def declaration_navigation(site, native, records, prefix):
    """Check the source line and verification record links of every documented declaration."""
    modules, sources, proof = native / MODULES, native / SOURCES, native / EVIDENCE
    declarations, originals = {}, {}
    for module in sorted(modules.glob("**/*.html")):
        source = sources / module.relative_to(modules)
        require(source.is_file(), f"missing source listing for {module.relative_to(native)}")
        anchors = {anchor for anchor in parse(module).anchors if DECLARATION_ANCHOR.fullmatch(anchor)}
        pending = {}
        for anchor, (page, _) in elements(module, "section", anchors).items():
            kind, name = DECLARATION_ANCHOR.fullmatch(anchor).groups()
            targets = links(site, module, page, prefix)
            listed = [(target, line) for target, line in targets if target.is_relative_to(sources)]
            require(len(listed) == 1 and listed[0][0] == source and SOURCE_LINE.fullmatch(listed[0][1]),
                    f"{name} must link to one source line from its own declaration")
            cited = frozenset(line for target, line in targets if target == proof)
            require(cited <= set(records), f"{name} links to a missing verification record")
            if kind == "reexport":
                resolved = [(target, line) for target, line in targets
                            if target != module and target.is_relative_to(modules) and line.startswith("decl-")]
                require(len(resolved) == 1 and resolved[0][1] == f"decl-{name}",
                        f"{name} reexport must link to its original declaration")
                originals[name, module] = resolved[0]
            pending[anchor] = kind, name, listed[0][1], cited
        needed = {line for _, _, line, _ in pending.values()}
        has_reexports = any(kind == "reexport" for kind, _, _, _ in pending.values())
        if has_reexports:
            needed.update(filter(SOURCE_LINE.fullmatch, tagged_ids(source, "span")))
        lines = {line: text for line, (_, text) in elements(source, "span", needed).items()}
        if has_reexports:
            # The source spans follow document order. Keep line breaks when masking
            # comments and literals so the original link still identifies its line.
            code = dict(zip(lines, rust_code("\n".join(lines.values())).split("\n"), strict=True))
        for anchor, (kind, name, line, cited) in pending.items():
            text = lines[line]
            matches = (reexport_declares(code, line, name) if kind == "reexport"
                       else re.match(rf"\s*pub\s+(?:[a-z]+\s+)*fn\s+{re.escape(name)}\s*[\[(]", text))
            require(matches, f"{name} source link must land on its declaration")
            declarations[module, anchor] = Declaration(kind, name, text, cited)
    require(declarations, "native stdlib reference documents no declarations")
    for (name, _), original in originals.items():
        require(original in declarations and declarations[original].kind == "decl",
                f"{name} reexport must link to its original declaration")
    return declarations


def verify_transform_navigation(declarations, module):
    """Keep the first-preview QFT declarations as named witnesses."""
    qft, qft2 = (declarations.get((module, f"decl-{name}")) for name in ("qft", "qft2"))
    require(qft is not None and qft2 is not None
            and all(re.match(rf"\s*pub\s+unitary\s+fn\s+{entry.name}\s*[\[(]", entry.line) for entry in (qft, qft2)),
            "the transform module must document the unitary qft and qft2 declarations")
    require("lean-proof" in qft2.records and "lean-proof" not in qft.records,
            "qft2 must link to its own Lean verification record")


def verify_record_links(declarations, records):
    """Require declarations and verification records to link to each other."""
    for record, cited in records.items():
        citing = {key for key, entry in declarations.items() if record in entry.records}
        unanswered = ", ".join(sorted(declarations[key].name for key in citing - cited))
        require(not unanswered, f"{unanswered} verification record must link back to its declaration")
        require(cited <= citing, f"verification record {record} cites a declaration that does not link to it")


class SearchResults(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.results = []
        self.active = None

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            require(self.active is None, "nested link in native search")
            self.active = dict(attrs).get("href"), []

    def handle_endtag(self, tag):
        if tag == "a" and self.active is not None:
            href, text = self.active
            self.results.append((href, "".join(text).strip()))
            self.active = None

    def handle_data(self, data):
        if self.active is not None:
            self.active[1].append(data)


def verify_search_inventory(search, expected):
    """Require exactly one search result per public item, each opening its expected declaration."""
    parser = SearchResults()
    parser.feed(search.read_text(encoding="utf-8"))
    parser.close()
    require(parser.active is None, "unclosed link in native search")
    results = [(text, href) for href, text in parser.results if href and SEARCH_RESULT.fullmatch(href)]
    found = dict(results)
    missing = sorted(expected.keys() - found.keys())
    unexpected = sorted(found.keys() - expected.keys())
    wrong = sorted(path for path in expected.keys() & found.keys() if found[path] != expected[path])
    require(len(found) == len(results) and not (missing or unexpected or wrong),
            "native search does not list exactly the public declarations: "
            f"missing {missing}, unexpected {unexpected}, wrong target {wrong}, "
            f"duplicates {len(results) - len(found)}")


def verify_module_sections(native, expected):
    """Require each module page to give exactly its public declarations and reexports one section each."""
    for page, anchors in sorted(expected.items()):
        path = native / page
        found = {anchor for anchor in parse(path).anchors if DECLARATION_ANCHOR.fullmatch(anchor)}
        missing, unexpected = sorted(anchors - found), sorted(found - anchors)
        require(not (missing or unexpected), f"native {page} does not document exactly its public declarations: "
                f"missing {missing}, unexpected {unexpected}")
        elements(path, "section", anchors)


def verify_native_anchors(site, prefix):
    """Check search, declaration, source and evidence navigation in the mounted tree."""
    site = site.resolve()
    native = site / NATIVE_ROOT
    require(all((native / name).is_file() and (native / name).stat().st_size for name in NATIVE_PATHS),
            "missing qlidoc native page or asset")
    index = native / INDEX
    search = native / SEARCH
    module = native / TRANSFORM
    index_links = links(site, index, parse(index), prefix)
    require({(site / API_CHAPTER, ""), (search, ""), (module, "")} <= index_links,
            "native index must link to the same-version Book, search and transform module")
    search_page = parse(search)
    require("query" in search_page.anchors
            and (module, "decl-qft") in links(site, search, search_page, prefix)
            and (native / ASSETS[0], "") in links(site, search, search_page, prefix)
            and (native / ASSETS[1], "") in links(site, search, search_page, prefix, "src"),
            "native search is missing its QFT entry, input or assets")
    records = record_citations(site, native, prefix)
    declarations = declaration_navigation(site, native, records, prefix)
    verify_transform_navigation(declarations, module)
    verify_record_links(declarations, records)
