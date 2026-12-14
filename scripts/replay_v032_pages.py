#!/usr/bin/env python3
"""Rehearse the reviewed v0.3.2 Pages-only companion on a clean local candidate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from assemble_release_site import candidate, check_stdlib_qualification, inventory
from check_distribution import clean_candidate, extract_checked, tracked_files, verify_extracted_source
from check_maintained_support import _audit, check, selected_pin, verify_stdlib_support
from check_qleisli_sources import file_digest
from check_ratification_packet import PacketError, json_object
from check_release_ready import digest, git, require, write_json
from stdlib_site import EVIDENCE
from v032_pages_evidence import CANDIDATE, COMPANION, PLAN, RECORD, source_record, verify_pair

VERIFIER = Path(__file__).resolve().parents[1]
ORDINARY = "f3e0b330b2eb6de3eed1b1d3687b4c751283b7bd"


def checked_inputs(root, repo, work):
    require(not os.environ.get("GITHUB_ACTIONS"), "this is the local release rehearsal")
    require(not any(os.environ.get(key) for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                                                     "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES")),
            "unset Git checkout and object overrides before replay")
    require(not work.exists() and not any(work.is_relative_to(p) for p in (root, repo, VERIFIER)),
            "choose a new rehearsal directory outside all three checkouts")
    verifier, identity, source = clean_candidate(VERIFIER), candidate(root), clean_candidate(repo)
    require(root != VERIFIER and identity["commit"] == CANDIDATE and identity["product_version"] == "0.3.2"
            and source["commit"] == COMPANION and selected_pin(root, "0.3.2")["commit"] == ORDINARY,
            "wrong Pages verifier, candidate or companion checkout")
    return verifier, identity, source


def stage_source(repo, work):
    # Import only tracked Python and proof inputs. A separate object store keeps
    # generated commits, refs and index writes out of both source repositories.
    runner = work / "runner"
    files = tracked_files(repo, COMPANION)
    hashes = {name: digest(entry.data) for name, entry in files.items()}
    require(all(entry.mode == 0o644 for entry in files.values()) and
            digest(json.dumps(hashes, sort_keys=True).encode()) ==
            "4d6a73ef17c1d6c71ac1c252c684017cd6430208f3d360bafee7044a59279483",
            "the selected qlirgo source inventory changed")
    extract_checked(files, runner)
    db = work / "objects.git"
    subprocess.run(["git", "init", "--bare", "--quiet", db], check=True)
    objects = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
    require("\n" not in objects and Path(objects).is_absolute(), "invalid companion object directory")
    (db / "objects/info/alternates").write_text(objects + "\n", encoding="utf-8")
    return db, runner, files


def crate(directory):
    return directory / "package-target/package/qleisli-tooling-0.3.2.crate"


def reference(directory):
    return directory / "stdlib/reference.json"


def read_reference(directory, identity):
    path = reference(directory)
    return check_stdlib_qualification(path, file_digest(path), inventory(directory / "stdlib/html"), identity, None)


def build(root, repo, lean_bin, work):
    verifier, identity, source = checked_inputs(root, repo, work)
    work.mkdir()
    kernel = root / "lean-kernel/.lake/build/bin/qleisli-kernel"
    native = work / "native-runtime"
    subprocess.run([sys.executable, "-B", "scripts/ci_profiles.py", "--checks", "native-runtime",
                    "--output", native], cwd=root, check=True)
    subprocess.run(["cargo", "build", "--frozen", "--release", "--bin", "qleisli",
                    "--target-dir", work / "compiler"], cwd=root, check=True)
    compiler = work / "compiler/release/qleisli"
    directory, original = work / "build", work / "ordinary"
    paired = (root, CANDIDATE, kernel, native / "results.json", directory)
    check(*paired, companion_root=repo, offline=True, stage_stdlib=True)
    before = read_reference(directory, identity)
    verify_stdlib_support(root, before, identity, None, directory / "report.json", crate(directory))
    db, runner, files = stage_source(repo, work)
    tools = dict(qleisli=compiler, checker=kernel, qlirgo=directory / "target/release/qlirgo")
    measured = {key: file_digest(path) for key, path in tools.items()}
    command = [sys.executable, "-B", "scripts/verify_stdlib_evidence.py", "--qleisli-version", "0.3.2",
               "--qleisli-source", root, "--lean-bin", lean_bin]
    for name, path in tools.items():
        command.extend(["--" + name, path, "--" + name + "-sha256", "sha256:" + measured[name]])
    env = dict(os.environ, GIT_DIR=str(db), GIT_WORK_TREE=str(runner), GIT_NO_REPLACE_OBJECTS="1")
    child = subprocess.check_output([*command, "--stage-v032", COMPANION], env=env, cwd=runner, text=True).strip()
    replay = source_record(db, child)
    replay.update(verifier=verifier["commit"], compiler_sha256=measured["qleisli"],
                  original_reference_sha256=file_digest(reference(directory)))
    # Build paths can enter Rust binaries. Keep the path and start with a new
    # target directory, support package and extracted source tree.
    directory.rename(original)
    _audit(*paired, companion_root=db, offline=True, stage_stdlib=True, pages_commit=child)
    current = read_reference(directory, identity)
    require(measured == {key: file_digest(path) for key, path in tools.items()},
            "the actual runner, checker or qlirgo changed between replays")
    subprocess.run([*command, "--plan", directory / "companion" / PLAN,
                    "--check", directory / "companion" / RECORD], cwd=runner, check=True)
    verify_extracted_source(files, runner)
    current["pages_replay"] = replay
    verify_pair(root, current, identity, None, directory / "report.json", crate(directory),
                work, (directory / "stdlib/html" / EVIDENCE).read_bytes())
    require(clean_candidate(VERIFIER) == verifier and candidate(root) == identity and clean_candidate(repo) == source,
            "a source checkout changed during Pages generation")
    require(measured == {key: file_digest(path) for key, path in tools.items()}
            and current["html"] == inventory(directory / "stdlib/html"),
            "Pages outputs changed during replay")
    receipt = work / "replayed-reference.json"
    write_json(receipt, current)
    # This is a review input only. No archive, approval or deployment is issued.
    write_json(work / "pages-evidence.json", dict(reference_sha256=file_digest(receipt), native=current["html"]))


def assemble_replay(root, work, retained):
    """Check the original and replayed audits before issuing a local site."""
    from assemble_release_site import RECEIPT, assemble, check_retained_release, record_qptl, rehearse
    from qptl_project_pages import SEARCH_INDEX
    from v032_pages_evidence import check_pages_evidence

    require(candidate(root)["commit"] == CANDIDATE, "wrong v0.3.2 release candidate")
    reference_path = work / "replayed-reference.json"
    selection = json_object((work / "pages-evidence.json").read_bytes(), "Pages review input")
    require(file_digest(reference_path) == selection["reference_sha256"], "changed reviewed reference")
    html = root / "qptl/docbuild/.lake/build/doc"
    require((html.parent / "qptl-source-commit").read_text().strip() == CANDIDATE,
            "build the candidate QPTL reference before assembling Pages")
    destination = work / "v0.3.2"
    require(not destination.exists(), "choose a new v0.3.2 site output")
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        subprocess.run([sys.executable, "-B", "scripts/ci_profiles.py", "--checks", "book",
                        "--output", scratch / "book-check"], cwd=root, check=True)
        qptl_record = scratch / "qptl.json"
        record_qptl(root, html, qptl_record)
        site = scratch / "v0.3.2"
        directory = work / "build"
        witness = dict(page="QPTL/RInfCanonical.html", theorem="QPTL.DyadicCyclotomic.scalarEvaluation_eq_iff_terms",
                       asset=SEARCH_INDEX)
        assemble(root, directory / "stdlib/html", reference_path, selection["reference_sha256"],
                 html, qptl_record, witness, site, support_audit=directory / "report.json",
                 support_package=crate(directory), baseline=retained / "v0.3.1", pages_replay=work)
        manifest = file_digest(site / RECEIPT)
        report = check_retained_release(site, manifest)
        check_pages_evidence(site, report, {"pages_evidence": selection})
        rehearse(root / "target/mdbook", site, manifest, baseline=retained)
        require(file_digest(site / RECEIPT) == manifest, "the site changed during rehearsal")
        qptl_record.rename(work / "qptl.json")
        (scratch / "book-check").rename(work / "book-check")
        site.rename(destination)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command, names in (("build", ("qlirgo", "lean-bin")), ("assemble", ("retained",))):
        sub = commands.add_parser(command)
        for name in ("root", "work", *names):
            sub.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    try:
        root = args.root.resolve(strict=True)
        work = args.work.resolve()
        if args.command == "build":
            build(root, args.qlirgo.resolve(strict=True), args.lean_bin.resolve(strict=True), work)
            print(work / "pages-evidence.json")
        else:
            print(assemble_replay(root, work, args.retained.resolve(strict=True)))
    except (PacketError, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"v0.3.2 Pages replay failed: {error}\n")


if __name__ == "__main__":
    main()
