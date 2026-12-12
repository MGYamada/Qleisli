"""Share byte-identical imported QPTL documentation from the retained site.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

from pathlib import PurePosixPath
from urllib.parse import quote

from check_ratification_packet import json_object
from check_release_ready import SHA, require

SHARED_PAGES = "api/qptl/shared-dependency-pages.json"
DEPENDENCIES = {"Mathlib", "Init", "Lean", "Std"}


def dependency_page(path):
    parts = PurePosixPath(path).parts
    return (len(parts) >= 4 and parts[:2] == ("api", "qptl") and parts[2] in DEPENDENCIES
            and PurePosixPath(path).as_posix() == path and ".." not in parts and "\\" not in path
            and PurePosixPath(path).suffix == ".html")


def previous_page(path):
    target = "/Qleisli/v0.3.1/" + quote(path)
    return (
        "<!doctype html>\n<meta charset=\"utf-8\">\n<title>Shared Lean dependency documentation</title>\n"
        f'<a id="dependency" href="{target}">Open the retained dependency documentation</a>\n'
        "<script>\n"
        'const link = document.getElementById("dependency");\n'
        "link.href += location.search + location.hash;\n"
        "location.replace(link.href);\n"
        "</script>\n"
    ).encode()


def share_dependency_pages(site, qptl_files, baseline_files, witness):
    """Return the map of replaced source bytes and write their stable redirects."""
    shared = {}
    exclusions = {f"api/qptl/{witness[key]}" for key in ("page", "asset")}
    for leaf, digest in sorted(qptl_files.items()):
        path = f"api/qptl/{leaf}"
        if path not in exclusions and dependency_page(path) and baseline_files.get(path) == digest:
            (site / path).write_bytes(previous_page(path))
            shared[path] = digest
    return shared


def verify_shared_pages(site, baseline_files):
    references = site / SHARED_PAGES
    if not references.is_file():
        return
    pages = json_object(references.read_bytes(), "shared QPTL dependency pages")
    require(bool(pages), "shared QPTL dependency page list is empty")
    for path, digest in pages.items():
        require(dependency_page(path) and type(digest) is str and SHA.fullmatch(digest)
                and baseline_files.get(path) == digest,
                f"shared dependency does not match the retained v0.3.1 page: {path}")
        require((site / path).read_bytes() == previous_page(path),
                f"changed shared QPTL dependency redirect: {path}")
