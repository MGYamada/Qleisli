#!/usr/bin/env python3
"""Exercise LGPL relinking at a pinned source without producing release packages.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import difflib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

# Use the reviewed controller's checks even with isolated Python imports.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_paired_native import (SYSTEM_PATH, audit_checker, check_image, defined_gmp_symbols, map_archives,
                                 run_logged, stage_checker, stage_compiler)
from build_pinned_gmp import (build_environment, check_selection, configure_argv, file_digest, host_facts,
                              host_target, load_baselines, output, parse_check_log, parse_config_log,
                              parse_header, require, target_entry, verify_source)
from check_distribution import extract_checked, git, tracked_files
from gmp_relink_probe import check_isolation, exercise, offline
from stage_qlirgo_support import PAIRED_VERSIONS

CANDIDATE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
TREE = "0e541ea5c59d1e0e860dfb4170421eeca719354d"
FIXTURE = "tests/fixtures/interop/clean-reuse.qasm"
MARKER = b"QL-D12:%s:mpz_init"


@dataclass(frozen=True)
class Candidate:
    commit: str
    tree: str
    version: str


def select_candidate(root, commit, tree, *, version="0.3.3"):
    require(version in PAIRED_VERSIONS, "unknown relink version")
    if commit is None and tree is None and version == "0.3.3":
        selected = Candidate(CANDIDATE, TREE, "0.3.2")
    else:
        require(all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)
                    for value in (commit, tree)), f"supply both the v{version} commit and tree")
        selected = Candidate(commit, tree, version)
    require(git(root, "--no-replace-objects", "rev-parse", "HEAD").decode().strip() == selected.commit
            and git(root, "--no-replace-objects", "rev-parse", "HEAD^{tree}").decode().strip() == selected.tree
            and not git(root, "status", "--porcelain"), "wrong or dirty candidate checkout")
    manifest = git(root, "--no-replace-objects", "show", f"{selected.commit}:Cargo.toml")
    package = tomllib.loads(manifest.decode())["package"]
    require(package["name"] == "qleisli" and package["version"] == selected.version
            and package.get("publish") is False, "unexpected relink product or version")
    return selected


def save(path, record):
    path.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")


def patch_init(source):
    """Preserve mpz_init semantics and expose calls only on explicit diagnostic runs."""
    include = '#include "gmp-impl.h"'
    line = "  SIZ (x) = 0;"
    require(source.count(include) == source.count(line) == 1, "unexpected GMP mpz/init.c")
    return source.replace(include, """#include <stdio.h>
#include <stdlib.h>
#ifdef __linux__
extern char *program_invocation_short_name;
#define QL_D12_NAME program_invocation_short_name
#else
#define QL_D12_NAME getprogname ()
#endif
""" + include).replace(line, line + """
  /* D12 local diagnostic, never part of a distribution build. */
  if (getenv ("QL_D12_TRACE") != NULL)
    fprintf (stderr, "QL-D12:%s:mpz_init\\n", QL_D12_NAME);""")


def build_variant(work, entry, env, results):
    source = work / "gmp-6.3.0.tar.xz"
    verify_source(source, load_baselines()["gmp"])
    src, build, prefix = work / "gmp-6.3.0", work / "gmp-build", work / "variant"
    build.mkdir()
    with tarfile.open(source, "r:xz") as tf:
        require({f.name.split("/", 1)[0] for f in tf} == {src.name}, "unexpected GMP archive layout")
        tf.extractall(work, filter="data")
    init = src / "mpz/init.c"
    original = file_digest(init)
    before = init.read_text()
    after = patch_init(before)
    init.write_text(after)
    patch = results / "gmp.patch"
    patch.write_text("".join(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                                  "a/mpz/init.c", "b/mpz/init.c")))
    log = results / "gmp.log"
    jobs = f"-j{min(6, os.cpu_count() or 1)}"
    for command in (configure_argv(src, entry, prefix), ["make", jobs], ["make", jobs, "check"], ["make", "install"]):
        run_logged(command, log, cwd=build, env=build_environment(entry, env))
    totals = parse_check_log(log.read_text(errors="replace"))
    header, archive = prefix / "include/gmp.h", prefix / "lib/libgmp.a"
    selected = parse_config_log((build / "config.log").read_text(errors="replace"))
    check_selection(selected, parse_header(header.read_text()), entry)
    require(MARKER in archive.read_bytes(), "modified library lacks marker")
    verify_source(source, load_baselines()["gmp"])
    save(results / "variant.json", dict(upstream=file_digest(source), before=original, after=file_digest(init),
                                       patch=file_digest(patch), tests=totals, selection=selected,
                                       header=file_digest(header), library=file_digest(archive)))
    return archive


def replace_gmp(text, library, darwin):
    """The pinned Linux toolchain names GMP twice. Replace every occurrence."""
    flag = '"-lgmp"'
    require(text.count(flag) == (1 if darwin else 2) and "gmp" not in text.replace(flag, "").lower(),
            "unexpected GMP arguments in the Lean linker response")
    return text.replace(flag, f'"{library}"')


def inspect(image, link_map, library, floor, results):
    text = link_map.read_text(errors="replace")
    found = map_archives(text)
    require([Path(name).resolve() for name in found] == [library], f"{image.name}: unexpected GMP links {found}")
    excerpt = results / (image.name + "-gmp.txt")
    excerpt.write_text("".join(line for line in text.splitlines(keepends=True) if "libgmp" in line))
    require(MARKER in image.read_bytes(), f"{image.name}: no diagnostic GMP linked")
    return dict(sha256=file_digest(image), size=image.stat().st_size, link_map=file_digest(link_map),
                gmp_lines=file_digest(excerpt), library=file_digest(library), archives=found,
                symbols=defined_gmp_symbols(image, bool(floor)), minimum_macos=check_image(image, bool(floor), floor))


def relink(work, target, floor, lean, rust, library, original, env, results):
    dest = work / "pair/bin"
    dest.mkdir(parents=True)
    cli, checker = dest / "qleisli", dest / "qleisli-kernel"
    compiler = work / "compiler"
    rsp = original.with_suffix(".rsp")
    modified = work / "relink.rsp"
    modified.write_text(replace_gmp(rsp.read_text(), library, bool(floor)))
    flags = [f"-mmacosx-version-min={floor}"] if floor else []
    kernel_map, cli_map = work / "kernel.map", work / "cli.map"
    mapping = f"-Wl,-map,{kernel_map}" if floor else f"-Wl,-Map={kernel_map}"
    run_logged([lean / "clang", "@" + str(modified), *flags, mapping, "-o", checker],
               results / "kernel-link.log", env=env, cwd=work / "inputs/lean-kernel")
    images = {checker.name: inspect(checker, kernel_map, library, floor, results)}
    require(file_digest(original) != file_digest(checker), "unchanged checker after relinking")

    # Cargo's links override is scoped to this development build. Never forge a pinned GMP receipt.
    backend = compiler / "rinf-gmp/backend"
    require(tomllib.loads((backend / "Cargo.toml").read_text())["package"]["links"] == "gmp",
            "unexpected shim package")
    shim = work / "shim"
    shim.mkdir()
    log = results / "cli-link.log"
    run_logged(["/usr/bin/cc", "-std=c11", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", *flags,
                "-c", backend / "mpz.c", "-I", library.parent.parent / "include", "-o", shim / "mpz.o"], log, env=env)
    run_logged(["/usr/bin/ar", "crs", shim / "libqleisli_gmp_shim.a", shim / "mpz.o"], log, env=env)
    config = results / "developer.toml"
    paths = [f"native={shim}", f"native={library.parent}"]
    config.write_text('[source.crates-io]\nreplace-with = "offline"\n[source.offline]\ndirectory = '
                      + json.dumps(str(work / "vendor")) + f'\n[target.{target}.gmp]\nrustc-link-search = '
                      + json.dumps(paths) + '\nrustc-link-lib = ["static=qleisli_gmp_shim", "static:-bundle=gmp"]\n')
    cargo_env = dict(env, QLEISLI_LINK_MAP=str(cli_map), QLEISLI_PACKAGED_KERNEL_SHA256=file_digest(checker),
                     QLEISLI_PACKAGED_KERNEL_BYTES=str(checker.stat().st_size))
    if floor and (rust.parent / "lib/libLLVM.dylib").is_file():
        cargo_env["DYLD_FALLBACK_LIBRARY_PATH"] = str(rust.parent / "lib")
    run_logged([rust / "cargo", "--config", config, "build", "--frozen", "--release", "--bin", "qleisli",
                "--features", "packaged-kernel", "--target-dir", work / "target"], log, cwd=compiler, env=cargo_env)
    require("stripping debug info with" not in log.read_text(errors="replace"), "check Rust objcopy setup")
    shutil.copyfile(work / "target/release/qleisli", cli)
    cli.chmod(0o755)
    images[cli.name] = inspect(cli, cli_map, library, floor, results)
    save(results / "links.json", dict(original_checker=file_digest(original), original_response=file_digest(rsp),
                                      modified_response=file_digest(modified), images=images))
    return {name: row["sha256"] for name, row in images.items()}

def prepare_sources(source, work, selected):
    compiler = work / "compiler"
    record = stage_compiler(source, selected.commit, compiler)
    require(record["source_tree"] == selected.tree and record["product_version"] == selected.version,
            "wrong compiler source tree")
    if selected.version in PAIRED_VERSIONS:
        stage_checker(source, selected.commit, work / "inputs")
    else:
        # The immutable 0.3.2 kernel has just the one external input.
        files = tracked_files(source, selected.commit, paths=("lean-kernel", FIXTURE))
        require(FIXTURE in files and "lean-kernel/Audit.lean" in files, "missing Lean inputs")
        extract_checked(files, work / "inputs")
    locks = tomllib.loads((compiler / "Cargo.lock").read_text())["package"]
    crates = {f"{p['name']}-{p['version']}": p["checksum"] for p in locks if "source" in p}
    vendor = work / "vendor"
    require(crates and {p.name for p in vendor.iterdir()} == crates.keys(), "unexpected vendored dependencies")
    for name, checksum in crates.items():
        info = json.loads((vendor / name / ".cargo-checksum.json").read_bytes())
        require(info["package"] == checksum and info["files"], f"unlocked vendor input: {name}")
    return record | dict(crates=crates)


def rehearse(args):
    work, lean, rust = args.work, args.lean_bin, args.rust_bin
    results = work / "results"
    results.mkdir()
    entry = target_entry(load_baselines(), args.target)
    floor = entry.get("minimum_macos")
    check_isolation(args.offline_control, bool(floor))
    for child in ("home", "cargo", "tmp"):
        (work / child).mkdir()
    tempfile.tempdir = str(work / "tmp")
    env = dict(HOME=str(work / "home"), CARGO_HOME=str(work / "cargo"), TMPDIR=tempfile.tempdir,
               PATH=f"{lean}:{rust}:{SYSTEM_PATH}", LC_ALL="C", CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="4")
    if floor:
        env["MACOSX_DEPLOYMENT_TARGET"] = floor
    # Avoid the invoking account's caches, build flags and variables for all subprocesses.
    os.environ.clear()
    os.environ.update(env)
    source = prepare_sources(args.source, work, args.selected)
    versions = dict(lean=output([lean / "lean", "--version"]).strip(),
                    rust=output([rust / "rustc", "-vV"]).strip(), python=sys.version.split()[0])
    require("4.35.0" in versions["lean"] and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in versions["lean"]
            and "1.99.1" in versions["rust"] and "58cf8f9c35b355199727627d07ae34a4e2846d67" in versions["rust"]
            and f"host: {args.target}" in versions["rust"], "unexpected release toolchains")
    if (work / "context.txt").is_file():
        shutil.copyfile(work / "context.txt", results / "context.txt")
    stock = lean.parent / "lib/libgmp.a"
    stock_sha = file_digest(stock)
    save(results / "inputs.json", dict(source=source, target=args.target, versions=versions,
                                       host=host_facts(entry, "/usr/bin/cc", env), stock_library=stock_sha))
    kernel = work / "inputs/lean-kernel"
    with ThreadPoolExecutor(max_workers=1) as pool:
        variant = pool.submit(build_variant, work, entry, env, results)
        run_logged([lean / "lake", "-v", "build", "QleisliKernel", "qleisli-kernel"],
                   results / "lean-build.log", cwd=kernel, env=env)
        audit_checker(lean / "lake", kernel, results, env)
        library = variant.result()
    original = kernel / ".lake/build/bin/qleisli-kernel"
    print("GMP tests and Lean audit passed. Relinking the checker, then the CLI.", flush=True)
    images = relink(work, args.target, floor, lean, rust, library, original, env, results)
    probes = exercise(work / "pair", original, images, results, version=args.selected.version)
    require(file_digest(stock) == stock_sha, "installed toolchain library changed")
    require(file_digest(work / "compiler/Cargo.lock") == source["lock_sha256"], "lock changed")
    require(file_digest(library) == json.loads((results / "variant.json").read_bytes())["library"],
            "modified library changed during the test")
    save(results / "exercise.json", probes)
    save(results / "relink.json", dict(format="qleisli.developer-relink", version=1, candidate=args.selected.commit,
                                      tree=args.selected.tree, target=args.target, network_control_denied=True,
                                      files={f.name: file_digest(f) for f in sorted(results.iterdir())}))
    print("Development pair verified. A separate named review is required before distribution.")


def select_arguments(args):
    selections = []
    for version in PAIRED_VERSIONS:
        profile = "v" + version.replace(".", "")
        commit, tree = getattr(args, profile + "_commit"), getattr(args, profile + "_tree")
        if commit is not None or tree is not None:
            selections.append((version, commit, tree))
    require(len(selections) <= 1, "mixed relink selections")
    if not selections:
        return select_candidate(args.source, None, None)
    [(version, commit, tree)] = selections
    return select_candidate(args.source, commit, tree, version=version)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("work", "source", "lean-bin", "rust-bin"):
        parser.add_argument("--" + name, type=lambda x: Path(x).resolve(strict=True), required=True)
    parser.add_argument("--target", required=True)
    for version in PAIRED_VERSIONS:
        profile = "v" + version.replace(".", "")
        parser.add_argument(f"--{profile}-commit", help=f"full {version} commit, requires --{profile}-tree")
        parser.add_argument(f"--{profile}-tree", help=f"independently supplied {version} source tree")
    parser.add_argument("--offline-control", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    require(args.target == host_target(), "use the native target")
    require(not re.search(r'[\s,"]', str(args.work)), "use a work path without quotes, spaces or commas")
    args.selected = select_arguments(args)
    if args.offline_control is None:
        offline(Path(__file__).resolve(), sys.argv[1:], args.target.endswith("-darwin"), sys.executable)
    else:
        rehearse(args)


if __name__ == "__main__":
    main()
