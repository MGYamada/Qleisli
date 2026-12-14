"""Stage the project reference from the pinned doc-gen4 output.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

from functools import cache
from html import escape, unescape
import json
import posixpath
import re
import shutil
from urllib.parse import quote, unquote, urlsplit, urlunsplit

from check_ratification_packet import json_object
from check_release_ready import require

SEARCH_INDEX = "declarations/declaration-data.bmp"
ASSETS = {
    "404.html", "color-scheme.js", "declaration-data.js", "expand-nav.js", "favicon.svg",
    "find/index.html", "find/find.js", "foundational_types.html", "how-about.js",
    "importedBy.js", "index.html", "instances.js", "jump-src.js", "mathjax-config.js",
    "nav.js", "navbar.html", "references.bib", "references.html", "search.html",
    "search.js", "style.css", SEARCH_INDEX,
}
MATHLIB_DOCS = "https://leanprover-community.github.io/mathlib4_docs/"
RETAINED_DOCS = "/Qleisli/v0.3.1/api/qptl/"
ANCHOR_HREF = re.compile(r'(<a\b[^<>]*?\shref=")([^"]+)(")')
MODULE_SOURCE = re.compile(r'<p class="gh_nav_link"><a href="([^"]+)">source</a>')
DECLARATION_SOURCE = re.compile(r'<div class="gh_link"><a href="([^"]+)">source</a>')
PINNED_SOURCE = re.compile(r"https://github\.com/[^/]+/[^/]+/blob/[0-9a-f]{40}/[^#]+\.lean(?:#L[0-9]+(?:-L[0-9]+)?)?")


def project_page(path):
    return path == "QPTL.html" or (path.startswith("QPTL/") and path.endswith(".html"))


def doc_path(url, page="."):
    link = urlsplit(url)
    if link.scheme or link.netloc or not link.path or link.path.startswith("/"):
        return ""
    path = unquote(link.path)
    return posixpath.normpath(posixpath.join(posixpath.dirname(page), path))


def search_index(qptl):
    index = json_object((qptl / SEARCH_INDEX).read_bytes(), "doc-gen4 search index")
    require(set(index) == {"declarations", "instances", "instancesFor", "modules"},
            "unexpected doc-gen4 search index")
    return index


def project_index(index):
    modules = {name: row for name, row in index["modules"].items() if project_page(doc_path(row["url"]))}
    declarations = {name: row for name, row in index["declarations"].items()
                    if project_page(doc_path(row["docLink"]))}
    for name, row in modules.items():
        modules[name] = row | {"importedBy": [name for name in row["importedBy"] if name in modules]}

    def project_instances(entries):
        filtered = {name: [instance for instance in members if instance in declarations]
                    for name, members in entries.items()}
        return {name: members for name, members in filtered.items() if members}

    return dict(modules=modules, declarations=declarations,
                instances=project_instances(index["instances"]),
                instancesFor=project_instances(index["instancesFor"]))


def write_navigation(output, modules):
    links = "\n".join(f'<div class="nav_link"><a href="{escape(row["url"])}">{escape(name)}</a></div>'
                      for name, row in sorted(modules.items()))
    (output / "navbar.html").write_text(
        '<!doctype html><html lang="en"><head><meta charset="utf-8"><title>QPTL modules</title>'
        '<base target="_parent"><link rel="stylesheet" href="./style.css"></head>'
        '<body><nav class="nav"><a href="./index.html">Index</a> · <a href="./search.html">Search</a>'
        f"<h3>QPTL modules</h3>{links}</nav></body></html>\n", encoding="utf-8",
    )


def stage_project_reference(source, output, files, baseline_files):
    """Keep QPTL and its assets. Resolve imports to retained docs or upstream."""
    index = search_index(source)
    projected = project_index(index)
    dependencies = {doc_path(row["url"]) for row in index["modules"].values()} - {
        doc_path(row["url"]) for row in projected["modules"].values()
    }
    dependencies.add("tactics.html")

    @cache
    def generated_html(path):
        return (source / path).read_text(encoding="utf-8")

    def pinned_source(path, fragment):
        if path not in files or path == "tactics.html":
            return None
        html = generated_html(path)
        declaration = f'<div class="decl" id="{escape(unquote(fragment), quote=True)}">'
        _, found, rest = html.partition(declaration)
        match = DECLARATION_SOURCE.search(rest.split('<div class="decl" id="', 1)[0]) if found else None
        if match is None:
            match = MODULE_SOURCE.search(html)
        if match is not None and PINNED_SOURCE.fullmatch(match[1]):
            return match[1]
        return None

    def rewrite_href(match, page):
        target = unescape(match[2])
        path = doc_path(target, page)
        if path not in dependencies:
            return match[0]
        old = urlsplit(target)
        published = baseline_files.get(f"api/qptl/{path}")
        if published is not None and published == files.get(path):
            href = urlunsplit(("", "", RETAINED_DOCS + quote(path), old.query, old.fragment))
        else:
            upstream = urlsplit(MATHLIB_DOCS)
            href = pinned_source(path, old.fragment) or urlunsplit((
                upstream.scheme, upstream.netloc, upstream.path + quote(path), old.query, old.fragment,
            ))
        return match[1] + escape(href, quote=True) + match[3]

    for leaf in files:
        if not (project_page(leaf) or leaf in ASSETS):
            continue
        target = output / leaf
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.suffix == ".html":
            html = (source / leaf).read_text(encoding="utf-8")
            target.write_text(ANCHOR_HREF.sub(lambda match: rewrite_href(match, leaf), html), encoding="utf-8")
        else:
            shutil.copyfile(source / leaf, target)
    (output / SEARCH_INDEX).write_text(json.dumps(projected, sort_keys=True, separators=(",", ":")) + "\n",
                                       encoding="utf-8")
    write_navigation(output, projected["modules"])
    check_project_reference(output)


def check_project_reference(qptl):
    files = {file.relative_to(qptl).as_posix() for file in qptl.rglob("*") if file.is_file()}
    index = search_index(qptl)
    require({"index.html", "navbar.html", "search.html", "search.js", "style.css", "QPTL.html"} <= files,
            "QPTL project reference is incomplete")
    require(all(leaf in ASSETS or project_page(leaf) for leaf in files),
            "QPTL project reference includes dependency files")
    require(index["modules"] and index["declarations"] and project_index(index) == index,
            "QPTL search includes dependency declarations or modules")
    require(all(doc_path(row["url"]) in files for row in index["modules"].values())
            and all(doc_path(row["docLink"]) in files for row in index["declarations"].values()),
            "QPTL search points to a missing module")
