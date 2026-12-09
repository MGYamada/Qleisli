"""Stage the pinned companion's public API reference for a checked candidate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
from html import unescape
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile

from check_qleisli_sources import (
    ROOT, audit_embedded_std, file_digest, inventory, qualification_inputs,
    qualified_tools, require_same_candidate, selected_pair, tool_result,
)
from check_release_ready import require, write_json
from stdlib_site import (
    NATIVE_PATHS, SEARCH, add_book_link, reference_format, verify_module_sections, verify_search_inventory,
)

# Probe both grammar forms even when the bundled library has neither kind of
# declaration. These sources are kept out of the staged public reference.
CONSTRAINT_PROBES = {
    "bounded_previous": (
        "pub static fn bounded_previous[const n: Nat]() -> Nat\n    requires n >= 1, n <= 8",
        "n - 1",
    ),
    "first_bit": (
        "pub classical fn first_bit[const n: Nat](word: Bits<n>) -> Bit\n    requires n >= 1, n <= 8",
        "word[0]",
    ),
}
DECLARATION = re.compile(r"^## (.+) \((public|public reexport|private)\)$", re.MULTILINE)
REEXPORT_TARGET = re.compile(r"^\[Declaration: ([^\]\n]+)\]\(([^)\s]+)\)$", re.MULTILINE)
MODULE_PAGE = re.compile(r"modules/(.+)\.md")
SECTION_KINDS = {"public": "decl", "public reexport": "reexport"}


def source_id(sources):
    """Reproduce the pinned qlidoc source identity from its paths and raw bytes."""
    domain = b"qleisli.source.v1"
    digest = hashlib.sha256(len(domain).to_bytes(8, "big") + domain)
    digest.update(len(sources).to_bytes(8, "big"))
    for name, source in sorted(sources.items()):
        label = name.encode("utf-8")
        digest.update(len(label).to_bytes(8, "big"))
        digest.update(label)
        digest.update(len(source).to_bytes(8, "big"))
        digest.update(source)
    return "sha256:" + digest.hexdigest()


def document(tool, args, out, sources, identity, compiler, companion, env, *, output_format="markdown"):
    result = tool_result(tool, [*args, f"--output-format={output_format}", "--output", str(out)],
                         "qlidoc", 1, "doc", identity, compiler, companion, env)
    require(result["output_format"] == output_format and result["document_private_items"] is False
            and result["qleisli_check"] == {"status": "not_run", "reason": "syntax_only"}
            and not out.is_symlink() and Path(result["artifact_path"]).resolve() == out.resolve(),
            f"qlidoc did not stage public {output_format} at the requested location")
    require(type(result["source_count"]) is int and result["source_count"] == len(sources)
            and result["source_id"] == source_id(sources), "qlidoc read different source bytes")
    files = inventory(out)
    rows = [{"path": name, "sha256": "sha256:" + digest} for name, digest in sorted(files.items())]
    require(bool(rows) and result["files"] == rows, "missing reference or mismatched qlidoc output inventory")
    return result, files


def public_declarations(markdown):
    matches = list(DECLARATION.finditer(markdown))
    names = [unescape(match[1]) for match in matches]
    require(len(names) == len(set(names)) and all(match[2] != "private" for match in matches),
            "duplicate or private API declaration in public Markdown")
    return names


def signature(markdown, declaration, expected):
    headings = list(DECLARATION.finditer(markdown))
    for number, heading in enumerate(headings):
        if unescape(heading[1]) != declaration:
            continue
        end = headings[number + 1].start() if number + 1 < len(headings) else len(markdown)
        block = re.search(r"^(`{3,})qli\n(.+?)\n\1$", markdown[heading.end():end], re.MULTILINE | re.DOTALL)
        require(block and block[2].split() == expected.split(),
                f"incomplete or body-bearing signature for {declaration}")
        return
    require(False, f"missing declaration {declaration}")


def verify_stdlib_markdown(out, files, sources):
    stems = {name.removesuffix(".qli") for name in sources}
    modules = {f"modules/{stem}.md" for stem in stems}
    expected = {"index.md", *modules, *(f"source/{stem}.md" for stem in stems)}
    require(stems and expected <= files.keys() and all(name.endswith(".md") for name in files),
            "missing std module or source Markdown")
    index = (out / "index.md").read_text(encoding="utf-8")
    linked = re.findall(r"^- \[[^\n]+\]\((modules/[^\n)]+)\)$", index, re.MULTILINE)
    require(len(linked) == len(modules) and set(linked) == modules,
            "stdlib index does not link the complete module inventory")
    declarations = {}
    for stem in sorted(stems):
        page = (out / f"modules/{stem}.md").read_text(encoding="utf-8")
        module = stem.replace("/", "::")
        require(unescape(page.partition("\n")[0]) == f"# Module {module}", f"wrong module heading for {module}")
        declarations[module] = public_declarations(page)
    require(any(declarations.values()), "stdlib Markdown contains no public declarations")
    constraints = (
        "pub unitary fn transpose_axes[const n: Nat, const i: Nat, const j: Nat](q: Q<Bits<n>>) -> Q<Bits<n>>"
        "\n    requires i < j, j < n"
    )
    signature((out / "modules/std/structure.md").read_text(encoding="utf-8"), "transpose_axes", constraints)
    return declarations


def search_inventory(markdown, stems):
    """Map each public item path to the native declaration its search result must open.

    A public declaration opens its own section. A public reexport opens the
    original declaration that its Markdown entry names.
    """
    declarations, reexports = {}, {}
    for stem in sorted(stems):
        page_path = f"modules/{stem}.md"
        page = (markdown / page_path).read_text(encoding="utf-8")
        headings = list(DECLARATION.finditer(page))
        for number, heading in enumerate(headings):
            name, kind = unescape(heading[1]), heading[2]
            path = f"{stem.replace('/', '::')}::{name}"
            if kind == "public":
                declarations[path] = f"modules/{stem}.html#decl-{name}"
                continue
            require(kind == "public reexport", f"private declaration {path} in public Markdown")
            end = headings[number + 1].start() if number + 1 < len(headings) else len(page)
            targets = REEXPORT_TARGET.findall(page, heading.end(), end)
            require(len(targets) == 1, f"reexport {path} must name one original declaration")
            label, link = targets[0]
            target, _, fragment = link.partition("#")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(page_path), target))
            original = MODULE_PAGE.fullmatch(target)
            require(original is not None and fragment.startswith("decl-")
                    and unescape(label) == f"{original[1].replace('/', '::')}::{fragment.removeprefix('decl-')}",
                    f"reexport {path} names an inconsistent original declaration")
            reexports[path] = f"modules/{original[1]}.html#{fragment}"
    require(declarations and set(reexports.values()) <= set(declarations.values()),
            "a public reexport does not resolve to a public declaration")
    return declarations | reexports


def module_sections(markdown, stems):
    """Map each native module page to the declaration and reexport sections its Markdown inventory documents."""
    sections = {}
    for stem in sorted(stems):
        page = (markdown / f"modules/{stem}.md").read_text(encoding="utf-8")
        anchors = sections[f"modules/{stem}.html"] = set()
        for name, kind in DECLARATION.findall(page):
            name = unescape(name)
            require(kind in SECTION_KINDS, f"private declaration {stem.replace('/', '::')}::{name} in public Markdown")
            anchors.add(f"{SECTION_KINDS[kind]}-{name}")
    return sections


def verify_v031_docproof(root, markdown, files, commit, std_source_id, std_manifest_sha256):
    require("evidence.md" in files, "missing v0.3.1 qlidoc verification records")
    lines = (markdown / "evidence.md").read_text(encoding="utf-8").splitlines()
    expected = {
        "Qleisli source commit": commit,
        "Stdlib source ID": std_source_id,
        "Stdlib manifest digest": std_manifest_sha256,
        "Theorem": "Qleisli.QftGraph.check_fourier",
        "Lean replay": "Verified",
        "Proof source commit": commit,
        "Lean toolchain": (root / "lean/lean-toolchain").read_text(encoding="utf-8").strip(),
        "Lake manifest": "sha256:" + file_digest(root / "lean/lake-manifest.json"),
    }
    for field, value in expected.items():
        prefix = f"- **{field}** "
        observed = [unescape(line.removeprefix(prefix)) for line in lines if line.startswith(prefix)]
        require(observed == [value], f"v0.3.1 qlidoc evidence differs for {field}")


def generate(root, binaries, kernel, companion, compiler, identity, stage):
    env = dict(PATH=str(binaries), QLEISLI_KERNEL=str(kernel))
    std_root = root / "stdlib"
    files = inventory(std_root / "src")
    std = audit_embedded_std(binaries / "qlirgo", identity["tools"]["qlirgo"], kernel, compiler,
                             companion, env, dict(files=files, manifest_sha256=file_digest(std_root / "Qlirgo.toml")))
    sources = {"std/" + name: (std_root / "src" / name).read_bytes() for name in files}
    require(all(hashlib.sha256(value).hexdigest() == files[path.removeprefix("std/")]
                for path, value in sources.items()), "stdlib changed while reading documentation inputs")
    tool = binaries / "qlidoc"
    digest = identity["tools"]["qlidoc"]
    markdown = stage / "markdown"
    result, outputs = document(tool, ["--stdlib"], markdown, sources, digest, compiler, companion, env)
    require(result["bundled_std"] == {key: std[key] for key in ("version", "edition", "manifest_sha256")},
            "qlidoc bundled std differs from the natively checked std")
    declarations = verify_stdlib_markdown(markdown, outputs, sources)
    if compiler == "0.3.1":
        verify_v031_docproof(root, markdown, outputs, identity["candidate"]["commit"],
                             result["source_id"], std["manifest_sha256"])

    with tempfile.TemporaryDirectory(prefix="qlidoc-constraint-probe-") as temporary:
        workspace = Path(temporary).resolve()
        probe = workspace / "constraints.qli"
        source = "\n\n".join(f"{contract} {{\n    {body}\n}}"
                             for contract, body in CONSTRAINT_PROBES.values()) + "\n"
        probe.write_text(source, encoding="utf-8")
        output = workspace / "docs"
        probe_result, probe_files = document(tool, [str(probe)], output, {probe.name: probe.read_bytes()},
                                             digest, compiler, companion, env)
        page_path = "modules/constraints.md"
        page = (output / page_path).read_text(encoding="utf-8")
        require(public_declarations(page) == list(CONSTRAINT_PROBES), "missing public constraint probe declarations")
        for name, (expected, _) in CONSTRAINT_PROBES.items():
            signature(page, name, expected)
        probes = dict(source_id=probe_result["source_id"], markdown_sha256=probe_files[page_path],
                      signatures={name: contract for name, (contract, _) in CONSTRAINT_PROBES.items()})

    receipt = dict(format="qleisli.stdlib-api-reference", version=1, status="passed", qualification="non-registry",
                   product_version=compiler, companion_version=companion, **identity, effective_std=std,
                   source_id=result["source_id"], source_count=len(sources),
                   public_declarations=declarations, signature_probes=probes)
    if reference_format(compiler) == "markdown":
        return receipt | {"markdown": outputs}

    html = stage / "html"
    native, files = document(tool, ["--stdlib"], html, sources, digest, compiler, companion, env,
                             output_format="html")
    require(native["bundled_std"] == result["bundled_std"], "native HTML used a different bundled std")
    stems = {name.removesuffix(".qli") for name in sources}
    required = {*NATIVE_PATHS, *(f"modules/{stem}.html" for stem in stems), *(f"source/{stem}.html" for stem in stems)}
    require(required <= files.keys(), "native stdlib reference is missing modules, source listings or assets")
    verify_search_inventory(html / SEARCH, search_inventory(markdown, stems))
    verify_module_sections(html, module_sections(markdown, stems))
    raw_index_digest = add_book_link(html / "index.html")
    require(raw_index_digest == files["index.html"], "qlidoc index changed before adding the Book link")
    published = files | {"index.html": file_digest(html / "index.html")}
    require(inventory(html) == published, "native reference changed outside the Book link")
    return receipt | dict(version=2, html=published, qlidoc_index_sha256=raw_index_digest)


def stage(root, companion, kernel, crate, package_report, output, *, approved_release=False):
    compiler, pin = selected_pair(root, approved_release=approved_release)
    base, context, crate = qualification_inputs(root, crate, package_report)
    output = output.parent.resolve() / output.name
    require(not output.resolve().is_relative_to(root) and not output.is_symlink() and not output.exists(),
            "reference output must be a new directory outside the candidate checkout")
    with tempfile.TemporaryDirectory(prefix="stdlib-api-", dir=output.parent) as directory:
        staging = Path(directory).resolve()
        with qualified_tools(root, companion, kernel, crate, base, compiler, pin, ("qlirgo", "qlidoc")) as (binaries, _, identity):
            receipt = generate(root, binaries, kernel, pin["version"], compiler, identity, staging)
        require_same_candidate(root, base, context)
        if context is not None:
            receipt["context"] = context
        if package_report is not None:
            digest = file_digest(package_report)
            require(digest == os.environ.get("PACKAGE_REPORT_SHA256"), "package report changed during generation")
            receipt["package_report_sha256"] = digest
        write_json(staging / "reference.json", receipt)
        output.mkdir()
        try:
            layout = reference_format(compiler)
            (staging / layout).rename(output / layout)
            (staging / "reference.json").rename(output / "reference.json")
        except OSError:
            shutil.rmtree(output)
            raise
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--approved-release-pair", action="store_true")
    parser.add_argument("--companion", required=True, type=Path)
    parser.add_argument("--kernel", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    packages = parser.add_mutually_exclusive_group(required=True)
    packages.add_argument("--crate", type=Path)
    packages.add_argument("--package-report", type=Path)
    args = parser.parse_args()
    try:
        receipt = stage(args.root.resolve(), args.companion.resolve(), args.kernel.resolve(),
                        args.crate, args.package_report, args.output, approved_release=args.approved_release_pair)
        count = sum(map(len, receipt["public_declarations"].values()))
        print(f"Staged {count} public declarations in {receipt['source_count']} std modules")
        return 0
    except (OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as failure:
        print(f"stdlib API reference refused: {failure}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
