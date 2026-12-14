#!/usr/bin/env python3
"""Check that the GMP FFI boundary stays the one the D7 review covers (#823).

The compiler and the arithmetic crate forbid `unsafe`. The backend crate
denies it, with one `allow(unsafe_code)` on its `ffi` module, and only that
module may contain `unsafe`, `extern` or `#[link]`. Its extern list must equal
the reviewed list and the shim's exported functions. CI requires a named D7
approval covering the file digests in `rinf-gmp/backend/REVIEW.json`.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib

from check_docs import rust_code

ROOT = Path(__file__).resolve().parents[1]
CRATES = "rinf-gmp"
BACKEND = f"{CRATES}/backend"
ARITHMETIC = f"{CRATES}/arithmetic"
FFI = f"{BACKEND}/src/ffi.rs"
LIB = f"{BACKEND}/src/lib.rs"
SHIM = f"{BACKEND}/mpz.c"
REVIEW = f"{BACKEND}/REVIEW.json"
REVIEWED_FILES = (FFI, LIB, SHIM, f"{BACKEND}/build.rs", f"{BACKEND}/Cargo.toml")
BACKEND_LINTS = {"rust": {"unsafe_code": "deny", "unsafe_op_in_unsafe_fn": "deny"},
                 "clippy": {"undocumented_unsafe_blocks": "deny", "missing_safety_doc": "deny"}}
FORBIDDEN = re.compile(r"\bunsafe\b|\bextern\b|#\s*!?\[\s*link\b")
ALLOW = re.compile(r"#\s*!?\[\s*allow\s*\(([^)]*)\)\s*\]")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rust_externs(text):
    """Function names declared in `unsafe extern "C"` blocks (string literals are masked)."""
    code = rust_code(text)
    names = []
    for block in re.finditer(r"\bunsafe\s+extern\s*\{(.*?)\n\}", code, re.DOTALL):
        names += re.findall(r"\bfn\s+([A-Za-z_]\w*)\s*\(", block[1])
    return names


def shim_exports(text):
    """Non-static functions the C shim defines."""
    code = re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.DOTALL)
    names = []
    for match in re.finditer(r"^([A-Za-z_][\w \t*]*?)\b([A-Za-z_]\w*)\s*\([^;{]*\)\s*\{", code, re.MULTILINE):
        if not re.search(r"\bstatic\b", match[1]):
            names.append(match[2])
    return names


def lints(manifest):
    return manifest.get("lints", {})


def check(root=ROOT):
    problems = []
    manifests = {}
    for name in ("Cargo.toml", f"{ARITHMETIC}/Cargo.toml", f"{BACKEND}/Cargo.toml"):
        manifests[name] = tomllib.loads((root / name).read_text())
    for name in ("Cargo.toml", f"{ARITHMETIC}/Cargo.toml"):
        if lints(manifests[name]).get("rust", {}).get("unsafe_code") != "forbid":
            problems.append(f"{name} must forbid unsafe_code")
    backend = manifests[f"{BACKEND}/Cargo.toml"]
    for group, expected in BACKEND_LINTS.items():
        for lint, level in expected.items():
            if lints(backend).get(group, {}).get(lint) != level:
                problems.append(f"{BACKEND}/Cargo.toml must set {group} {lint} = {level!r}")
    if backend["package"].get("links") != "gmp" or backend["package"].get("publish") is not False:
        problems.append(f"{BACKEND}/Cargo.toml must declare links = \"gmp\" and publish = false")

    allows = []
    for path in sorted((root / CRATES).rglob("*.rs")):
        relative = path.relative_to(root).as_posix()
        if "target" in path.relative_to(root / CRATES).parts:
            continue
        code = rust_code(path.read_text())
        if relative != FFI and FORBIDDEN.search(code):
            problems.append(f"{relative} uses unsafe, extern or #[link] outside {FFI}")
        if re.search(r"#\s*!\[", code) and "unsafe_code" in code:
            problems.append(f"{relative} changes a crate-level unsafe_code lint")
        for match in ALLOW.finditer(code):
            if "unsafe" in match[1]:
                allows.append((relative, code[match.end():].lstrip().split("\n", 1)[0]))
    if allows != [(LIB, "mod ffi;")]:
        problems.append(f"expected exactly one allow(unsafe_code), on `mod ffi;` in {LIB}; found {allows}")

    review = json.loads((root / REVIEW).read_text())
    if (review.get("format"), review.get("version")) != ("qleisli.gmp-boundary-review", 1):
        problems.append(f"{REVIEW} has an unknown format")
        return problems
    reviewer = review.get("reviewer")
    if review.get("status") != "approved" or not isinstance(reviewer, str) or not reviewer.strip():
        problems.append(f"{REVIEW} must be approved with a named reviewer before CI can pass")
    externs = rust_externs((root / FFI).read_text())
    exports = shim_exports((root / SHIM).read_text())
    reviewed = review.get("externs", [])
    if sorted(externs) != sorted(reviewed) or len(set(externs)) != len(externs):
        problems.append(f"{FFI} externs differ from the reviewed list: {sorted(set(externs) ^ set(reviewed))}")
    if sorted(exports) != sorted(reviewed):
        problems.append(f"{SHIM} exports differ from the reviewed list: {sorted(set(exports) ^ set(reviewed))}")
    subset = review.get("execution_subset", [])
    if not subset or not set(subset) <= set(reviewed):
        problems.append(f"{REVIEW} execution_subset must be a nonempty part of the reviewed externs")
    files = review.get("files", {})
    if sorted(files) != sorted(REVIEWED_FILES):
        problems.append(f"{REVIEW} must list exactly {', '.join(REVIEWED_FILES)}")
    for name in REVIEWED_FILES:
        if name in files and files[name] != digest(root / name):
            problems.append(f"{name} changed since its review record; review it and update {REVIEW}")
    return problems


def write(root=ROOT):
    """Record the current file digests. Changed files reopen the review: it becomes pending."""
    path = root / REVIEW
    review = json.loads(path.read_text())
    files = {name: digest(root / name) for name in REVIEWED_FILES}
    if files != review.get("files"):
        review.update(status="pending", reviewer=None)
    review["files"] = files
    path.write_text(json.dumps(review, indent=2) + "\n")


def main(argv=None, *, root=ROOT):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--write-digests", action="store_true",
                        help="record new digests and fail the check until the reopened review is approved")
    args = parser.parse_args(argv)
    if args.write_digests:
        write(root)
    problems = check(root)
    for problem in problems:
        print(f"GMP boundary: {problem}", file=sys.stderr)
    if problems:
        sys.exit(1)
    print("GMP boundary: one allow site, matching externs and digests, recorded D7 approval")


if __name__ == "__main__":
    main()
