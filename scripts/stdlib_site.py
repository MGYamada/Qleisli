"""Check the published layout of qlidoc's native stdlib reference.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import hashlib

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
    module_page = parse(module)
    module_links = links(site, module, module_page, prefix)
    require({"decl-qft", "decl-qft2"} <= module_page.anchors
            and any(target == source and anchor.startswith("L") for target, anchor in module_links)
            and (proof, "lean-proof") in module_links
            and "lean-proof" in parse(proof).anchors,
            "missing QFT declaration, source or proof navigation")
