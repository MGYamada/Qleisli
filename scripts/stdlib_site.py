"""Check the published layout of qlidoc's native stdlib reference.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import hashlib
from html.parser import HTMLParser
import re

from check_book import BookHTMLParser, URLBase, resolve_local
from check_release_ready import require

API_CHAPTER = "reference/api-reference.html"
NATIVE_ROOT = "api/stdlib"
INDEX = "index.html"
SEARCH = "search.html"
TRANSFORM = "modules/std/transform.html"
TRANSFORM_SOURCE = "source/std/transform.html"
EVIDENCE = "evidence.html"
ASSETS = ("assets/qlidoc.css", "assets/qlidoc.js")
NATIVE_PATHS = (INDEX, SEARCH, TRANSFORM, TRANSFORM_SOURCE, EVIDENCE, *ASSETS)
BOOK_LINK = b'<p><a href="../../reference/api-reference.html">Back to the Qleisli Book</a></p>'
HEADING = b"<h1>Standard library</h1>"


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


def verify_transform_navigation(site, module, source, proof, prefix):
    declarations = ("qft", "qft2")
    sections = elements(module, "section", {f"decl-{name}" for name in declarations})
    targets = {name: links(site, module, sections[f"decl-{name}"][0], prefix) for name in declarations}
    source_lines = {}
    for name, destinations in targets.items():
        anchors = [anchor for target, anchor in destinations if target == source]
        require(len(anchors) == 1 and re.fullmatch(r"L[1-9][0-9]*", anchors[0]),
                f"{name} must link to one source line from its own declaration")
        source_lines[name] = anchors[0]
    source_elements = elements(source, "span", set(source_lines.values()))
    for name, anchor in source_lines.items():
        line = source_elements[anchor][1]
        require(re.match(rf"\s*pub\s+unitary\s+fn\s+{name}\s*(?:\[|\()", line) is not None,
                f"{name} source link must land on its declaration")

    record = (proof, "lean-proof")
    require(record in targets["qft2"] and record not in targets["qft"],
            "qft2 must link to its own Lean verification record")
    evidence_page, _ = elements(proof, "section", {"lean-proof"})["lean-proof"]
    require((module, "decl-qft2") in links(site, proof, evidence_page, prefix),
            "qft2 Lean verification record must link back to its declaration")


def verify_native_anchors(site, prefix):
    """Check search, declaration, source and evidence navigation in the mounted tree."""
    native = site / NATIVE_ROOT
    require(all((native / name).is_file() and (native / name).stat().st_size for name in NATIVE_PATHS),
            "missing qlidoc native page or asset")
    index = native / INDEX
    search = native / SEARCH
    module = native / TRANSFORM
    source = native / TRANSFORM_SOURCE
    proof = native / EVIDENCE
    index_links = links(site, index, parse(index), prefix)
    require({(site / API_CHAPTER, ""), (search, ""), (module, "")} <= index_links,
            "native index must link to the same-version Book, search and transform module")
    search_page = parse(search)
    require("query" in search_page.anchors
            and (module, "decl-qft") in links(site, search, search_page, prefix)
            and (native / ASSETS[0], "") in links(site, search, search_page, prefix)
            and (native / ASSETS[1], "") in links(site, search, search_page, prefix, "src"),
            "native search is missing its QFT entry, input or assets")
    verify_transform_navigation(site, module, source, proof, prefix)
