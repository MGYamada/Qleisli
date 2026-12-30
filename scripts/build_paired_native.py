#!/usr/bin/env python3
"""Build the paired checker and CLI against one pinned GMP prefix (#823, D13).

Lean's compiler always links `-lgmp` from its own sysroot, so the checker is
linked by a disposable copy of the pinned Lean toolchain whose only change is
`lib/libgmp.a`; the runner's toolchain is never written. The CLI is then linked
against the same prefix, bound to the checker digest, and asked for a link map
that must name that one archive. The receipt records both links.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tomllib

from build_pinned_gmp import (BuildError, ROOT, file_digest, host_target, load_baselines, output, require,
                              verify_receipt)
from check_distribution import clean_candidate, digest, extract_checked, git, tracked_files, verify_extracted_source
from check_lean_kernel import CHECKER_FIXTURES, POLICY, audit, source_paths, verify_inputs
from stage_qlirgo_support import paired_feature

CHECKER_BUILD = Path(".lake/build/bin/qleisli-kernel")
RUST_TOOLCHAIN = "1.99.1"
SYSTEM_PATH = "/usr/bin:/bin:/usr/sbin:/sbin"
# Reject explicit compiler, wrapper, flag, target and linker substitutions.
# Both builders also start from a small environment independent of these names.
REFUSED = ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "RUSTC_WRAPPER",
           "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
           "RUSTC", "CARGO_BUILD_RUSTC", "CARGO_BUILD_TARGET", "CC", "AR", "LEAN_CC", "LEAN_SYSROOT", "LEAN_PATH")
REFUSED_PATTERN = re.compile(r"CARGO_TARGET_[A-Z0-9_]+_(?:RUSTFLAGS|LINKER)")
# Build the exact commit's compiler and in-tree GMP crates unmodified.
ANALYSIS_V035 = ("qcp/src/target.rs", "qdb/src/debug.rs", "qdb/macos-arm64.json", "qdb/environment.py",
                 "qdb/search.py", "qdb/proof.py", "qdb/provider.py", "qdb/worker.py")
ANALYSIS_V036 = ("qcp/src/measurement.rs", "qdb/src/obligation.rs", "qdb/src/witness.rs",
                 "qdb/ordered.py", "qlt/src/documentation.rs", "qlt/src/language.rs")
COMPILER_INPUTS = ("Cargo.toml", "Cargo.lock", "build.rs", "README.crates.md", "LICENSE", "NOTICE",
                   "src", "stdlib", "qcp/src/logical.rs", "qlt/src/permutation.rs",
                   "rinf-gmp/arithmetic", "rinf-gmp/backend", *ANALYSIS_V035, *ANALYSIS_V036)


def refuse_ambient(environment):
    present = sorted(name for name in environment
                     if environment[name] and (name in REFUSED or REFUSED_PATTERN.fullmatch(name)))
    require(not present, f"unset {', '.join(present)} before the paired build")


def run_logged(command, log, **options):
    with open(log, "ab") as stream:
        stream.write(f"$ {' '.join(map(str, command))}\n".encode())
        stream.flush()
        completed = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, **options)
    require(completed.returncode == 0, f"{Path(command[0]).name} failed; see {log}")


def gmp_prefix_symbol(darwin):
    # Mach-O prefixes C symbols with one more underscore.
    return "___gmp" if darwin else "__gmp"


def stock_toolchain(lean):
    prefix = Path(output(["lean", "--print-prefix"], cwd=lean).strip()).resolve(strict=True)
    pinned = (lean / "lean-toolchain").read_text().strip().rsplit(":v", 1)[1]
    version = output([str(prefix / "bin/lean"), "--version"]).strip()
    require(f"version {pinned}," in version, f"expected Lean {pinned}, found {version}")
    require((prefix / "lib/libgmp.a").is_file() and not (prefix / "lib/libgmp.a").is_symlink(),
            "the pinned Lean toolchain has no regular lib/libgmp.a")
    return prefix, version


def copy_toolchain(stock, copy, library, darwin):
    """Copy the toolchain and replace only its GMP archive."""
    require(not copy.exists(), f"choose a new toolchain copy directory: {copy}")
    cloned = darwin and subprocess.run(["cp", "-c", "-R", str(stock), str(copy)], capture_output=True).returncode == 0
    if not cloned:
        shutil.rmtree(copy, ignore_errors=True)
        shutil.copytree(stock, copy, symlinks=True)
    root = copy.resolve(strict=True)
    for path in copy.rglob("*"):
        if path.is_symlink():
            require(path.resolve().is_relative_to(root), f"toolchain link leaves the copy: {path}")
    target = copy / "lib/libgmp.a"
    require(target.is_file() and not target.is_symlink(), "the toolchain copy has no regular lib/libgmp.a")
    target.unlink()
    shutil.copyfile(library, target)
    found = sorted(str(path.relative_to(copy)) for path in copy.rglob("libgmp*"))
    require(found == ["lib/libgmp.a"] and file_digest(target) == file_digest(library),
            f"the toolchain copy must hold only the pinned GMP archive, found {found}")
    return found


def runtime_gmp_imports(copy, darwin):
    symbol = gmp_prefix_symbol(darwin)
    listing = output(["nm", "-u", str(copy / "lib/lean/libleanrt.a")])
    imports = sorted({line.split()[-1] for line in listing.splitlines()
                      if line.split() and line.split()[-1].startswith(symbol)})
    require(imports and all(name.startswith(symbol + "z_") for name in imports),
            "Lean's runtime must import only mpz functions from GMP")
    return imports


def link_command(log_text, copy, checker):
    lines = [line for line in log_text.splitlines()
             if re.search(rf"-o {re.escape(str(checker))}( |$)", line)]
    require(len(lines) == 1, "the Lean build log must hold one checker link command")
    require(f"{copy}/bin/clang " in lines[0], "the checker was not linked by the toolchain copy")
    return lines[0]


def link_tokens(command, response):
    """Return the checker link arguments from Lake's response file or, without one, the command."""
    if f"@{response}" in command.split():
        return re.findall(r'"((?:[^"\\]|\\.)*)"', response.read_text())
    return shlex.split(command.split(".> ", 1)[-1])


def link_search(tokens, copy):
    """Every search path and sysroot lies in the copy, and GMP is named only as `-lgmp`.

    Lean's Linux release names `-lgmp` twice (its internal and extra linker
    flags); both resolve in the copy, which holds no other GMP library.
    """
    def following(flag):
        return [tokens[index + 1] for index, token in enumerate(tokens[:-1]) if token == flag]
    searches = following("-L") + [token[2:] for token in tokens if token.startswith("-L") and len(token) > 2]
    roots = following("--sysroot") + [token.split("=", 1)[1] for token in tokens if token.startswith("--sysroot=")]
    require(searches and all(Path(path).is_relative_to(copy) for path in searches + roots),
            "the checker link searched outside the toolchain copy")
    references = [token for token in tokens if "gmp" in token.lower()]
    require(references and set(references) == {"-lgmp"}, "the checker link must name GMP only as -lgmp")
    return dict(paths=searches, sysroots=roots, gmp_flags=len(references))


def defined_gmp_symbols(image, darwin):
    listing = output(["nm", "-U" if darwin else "--defined-only", str(image)])
    symbol = gmp_prefix_symbol(darwin) + "z_"
    count = sum(1 for line in listing.splitlines() if line.split() and line.split()[-1].startswith(symbol))
    require(count > 0, f"{image.name} defines no GMP mpz function")
    return count


def symbol_sizes(path):
    listing = output(["nm", "-S", "--defined-only", str(path)])
    return {(fields[3], fields[1]) for fields in map(str.split, listing.splitlines())
            if len(fields) == 4 and re.match(r"__gmp[nz]_", fields[3])}


def compare_symbol_sizes(checker, pinned, stock):
    """ELF symbols carry sizes; every sized GMP symbol must match the pinned archive."""
    linked = symbol_sizes(checker)
    mismatches = sorted(linked - symbol_sizes(pinned))
    stock_differences = len(linked - symbol_sizes(stock))
    require(linked and not mismatches, f"checker GMP symbols differ from the pinned archive: {mismatches[:5]}")
    return dict(compared=len(linked), pinned_mismatches=0, stock_differences=stock_differences,
                conclusive=stock_differences > 0)


def check_image(image, darwin, floor):
    if darwin:
        commands = output(["otool", "-l", str(image)])
        minimums = re.findall(r"(?m)^\s*minos ([0-9.]+)$", commands)
        require(minimums == [floor], f"{image.name} must declare minimum macOS {floor}, not {minimums}")
        libraries = output(["otool", "-L", str(image)])
    else:
        libraries = output(["readelf", "--dynamic", "--wide", str(image)])
    require("libgmp" not in libraries, f"{image.name} must not load GMP dynamically")
    return floor


def map_archives(text):
    """Return every GMP library path a linker map names."""
    directory = r"/[^\s()\[\]:]*/"
    return sorted(set(re.findall(rf"({directory}libgmp(?:\.[0-9]+)*\.(?:a|dylib)|{directory}libgmp\.so(?:\.[0-9]+)*)",
                                 text)))


def install(source, destination):
    require(not destination.exists(), f"refusing to replace {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    destination.chmod(0o755)
    return dict(sha256=file_digest(destination), size=destination.stat().st_size)


def rust_toolchain_bin():
    cargo = Path(output(["rustup", "which", "--toolchain", RUST_TOOLCHAIN, "cargo"]).strip())
    require(cargo.is_file(), f"Rust {RUST_TOOLCHAIN} is not installed")
    return cargo.parent


def prepare(args, baselines, environment):
    """Check the host, the environment and the GMP prefix against its receipt."""
    target = args.target
    require(host_target() == target, f"build the {target} pair on a native {target} host")
    refuse_ambient(environment)
    darwin = target.endswith("-apple-darwin")
    prefix = args.gmp_prefix.resolve(strict=True)
    receipt_bytes = args.gmp_receipt.read_bytes()
    gmp = json.loads(receipt_bytes)
    entry = verify_receipt(gmp, prefix, target, baselines)
    floor = entry.get("minimum_macos")
    if darwin:
        require(environment.get("MACOSX_DEPLOYMENT_TARGET") in (None, "", floor),
                "MACOSX_DEPLOYMENT_TARGET differs from the reviewed baseline")
    record = dict(receipt_sha256=file_digest(args.gmp_receipt), library_sha256=gmp["library"]["sha256"],
                  header_sha256=gmp["header"]["sha256"])
    return darwin, floor, prefix, receipt_bytes, record


def stage_checker(root, commit, destination):
    """Include the kernel's external compile-time fixtures from the selected commit."""
    files = tracked_files(root, commit, paths=("lean-kernel", *CHECKER_FIXTURES, *POLICY))
    missing = {"lean-kernel/Audit.lean", *CHECKER_FIXTURES, *POLICY} - files.keys()
    require(not missing, f"missing Lean inputs: {sorted(missing)}")
    require(not any(name.startswith("lean-kernel/.lake/") for name in files), "tracked Lean build cache")
    extract_checked(files, destination)
    return files


def audit_checker(lake, kernel, evidence, environment):
    """Keep the compiled audit and both replay logs with the build that supplied the checker."""
    run_logged([str(lake), "env", "lean", "-DwarningAsError=true", "Audit.lean"], evidence / "lean-audit.log",
               cwd=kernel, env=environment)
    for root in ("QleisliKernel", "Main"):
        run_logged([str(lake), "env", "leanchecker", "--fresh", root], evidence / f"lean-replay-{root}.log",
                   cwd=kernel, env=environment)


def build_checker(commit, work, evidence, library, darwin, floor, environment):
    source = work / "checker-source"
    files = stage_checker(ROOT, commit, source)
    source_paths(source)
    kernel = source / "lean-kernel"
    checker = kernel / CHECKER_BUILD
    stock, lean_version = stock_toolchain(kernel)
    stock_digest = file_digest(stock / "lib/libgmp.a")
    copy = work / "lean-toolchain"
    copy_files = copy_toolchain(stock, copy, library, darwin)
    imports = runtime_gmp_imports(copy, darwin)
    lean_environment = dict(HOME=environment["HOME"], PATH=f"{copy}/bin:{SYSTEM_PATH}", LC_ALL="C",
                            TMPDIR=environment.get("TMPDIR", "/tmp"))
    if darwin:
        lean_environment["MACOSX_DEPLOYMENT_TARGET"] = floor
    report = audit(source, environment=lean_environment, expected_prefix=copy, original=ROOT)
    lean_log = evidence / "lean-build.log"
    run_logged([str(copy / "bin/lake"), "-v", "build", "QleisliKernel", "qleisli-kernel"], lean_log,
               cwd=kernel, env=lean_environment)
    verify_inputs(source, report)
    audit_checker(copy / "bin/lake", kernel, evidence, lean_environment)
    verify_inputs(source, report)
    verify_extracted_source(files, source)
    log_text = lean_log.read_text(errors="replace")
    require(str(stock) not in log_text, "the Lean build used the runner's toolchain")
    command = link_command(log_text, copy, checker)
    searches = link_search(link_tokens(command, checker.with_name("qleisli-kernel.rsp")), copy)
    lean = dict(version=lean_version, stock_prefix=str(stock), stock_gmp_sha256=stock_digest,
                copy=str(copy), copy_gmp_files=copy_files, runtime_gmp_imports=imports)
    return checker, lean, dict(link_command=command, link_search=searches), stock


def stage_compiler(root, commit, destination):
    """Extract the compiler's build inputs at an exact commit, unchanged."""
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "supply an exact Qleisli commit SHA")
    resolved = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{commit}}")
    require(resolved.strip().decode() == commit, "compiler source selector must name a commit")
    files = tracked_files(root, commit, paths=COMPILER_INPUTS)
    # Relinking older releases must use only the inputs of the selected commit.
    has_debug = "src/analysis/straight.rs" in files or any(name in files for name in ANALYSIS_V035)
    ordered = (any(name in files for name in ANALYSIS_V036) or
               ("src/analysis.rs" in files and b"qcp/src/measurement.rs" in files["src/analysis.rs"].data))
    for path in COMPILER_INPUTS:
        if not ordered and path in ANALYSIS_V036:
            continue
        if not has_debug and not ordered and path in ANALYSIS_V035:
            continue
        require(path in files or any(name.startswith(path + "/") for name in files),
                f"missing compiler input: {path}")
    manifest = files["Cargo.toml"].data
    cargo = tomllib.loads(manifest.decode())
    require(cargo["package"]["name"] == "qleisli" and paired_feature(cargo) is not None,
            "the compiler manifest at this commit has no reviewed GMP and packaged-checker setup")
    tree = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{tree}}").strip().decode()
    extract_checked(files, destination)
    return dict(format="qleisli.cli-source", version=1, product_version=cargo["package"]["version"],
                source_commit=commit, source_tree=tree, manifest_sha256=digest(manifest),
                lock_sha256=digest(files["Cargo.lock"].data))


def cli_environment(environment, rust, floor):
    """Use the selected toolchain and system tools for both pair and signed CLI builds."""
    result = {key: environment[key] for key in ("HOME", "TMPDIR", "CARGO_HOME", "CARGO_NET_OFFLINE")
              if key in environment}
    result.update(PATH=f"{rust}{os.pathsep}{SYSTEM_PATH}", LC_ALL="C", RUSTC=str(rust / "rustc"),
                  CC="/usr/bin/cc", AR="/usr/bin/ar")
    if floor:
        result["MACOSX_DEPLOYMENT_TARGET"] = floor
        # rust-objcopy in the macOS toolchain needs its own LLVM library.
        if (rust.parent / "lib/libLLVM.dylib").is_file():
            result["DYLD_FALLBACK_LIBRARY_PATH"] = str(rust.parent / "lib")
    return result


def build_cli(commit, work, evidence, prefix, receipt, library, checker, darwin, floor, environment):
    """Stage the compiler at `commit`, link it against the prefix and read its link map."""
    compiler = work / "compiler"
    source = stage_compiler(ROOT, commit, compiler)
    (evidence / "compiler-source.json").write_text(json.dumps(source, sort_keys=True) + "\n")
    rust = rust_toolchain_bin()
    link_map = work / "cli-link-map.txt"
    require(not link_map.exists(), f"choose a work directory without an earlier link map: {link_map}")
    cargo_environment = dict(cli_environment(environment, rust, floor),
                             QLEISLI_GMP_PREFIX=str(prefix), QLEISLI_GMP_RECEIPT=str(receipt.resolve()),
                             QLEISLI_LINK_MAP=str(link_map),
                             QLEISLI_PACKAGED_KERNEL_BYTES=str(checker["size"]),
                             QLEISLI_PACKAGED_KERNEL_SHA256=checker["sha256"])
    rustc = output([cargo_environment["RUSTC"], "--version", "--verbose"], env=cargo_environment)
    feature = paired_feature(tomllib.loads((compiler / "Cargo.toml").read_text()))
    require(feature is not None, "staged compiler lost its reviewed packaged-checker feature")
    run_logged([str(rust / "cargo"), "build", "--manifest-path", str(compiler / "Cargo.toml"),
                "--target-dir", str(compiler / "target"), "--locked", "--release", "--bin", "qleisli",
                "--features", feature], evidence / "rust-build.log", cwd=compiler, env=cargo_environment)
    text = link_map.read_text(errors="replace")
    archives = map_archives(text)
    require([Path(path).resolve() for path in archives] == [library],
            f"the CLI link map must name only the pinned GMP archive, found {archives}")
    # The whole map runs to megabytes; its digest is recorded and the GMP lines are kept.
    excerpt = evidence / "cli-link-map-gmp.txt"
    excerpt.write_text("".join(line for line in text.splitlines(keepends=True) if "libgmp" in line))
    built = compiler / "target/release/qleisli"
    record = dict(sha256=file_digest(built), size=built.stat().st_size,
                  link_map=dict(sha256=file_digest(link_map), size=link_map.stat().st_size,
                                gmp_archives=archives, gmp_archive_sha256=file_digest(library),
                                gmp_excerpt=dict(file=excerpt.name, sha256=file_digest(excerpt))),
                  gmp_mpz_symbols=defined_gmp_symbols(built, darwin), minimum_macos=check_image(built, darwin, floor))
    rust_record = dict(toolchain=RUST_TOOLCHAIN, rustc=rustc.strip().splitlines(),
                       tools={key: cargo_environment[key] for key in ("RUSTC", "CC", "AR")})
    return built, record, rust_record


def write_receipt(path, receipt, gmp_receipt, receipt_bytes):
    require(receipt_bytes == gmp_receipt.read_bytes(), "the GMP receipt changed during the build")
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


def build_pair(args, baselines, environment=os.environ):
    candidate = clean_candidate(ROOT)
    commit = candidate["commit"]
    darwin, floor, prefix, receipt_bytes, gmp = prepare(args, baselines, environment)
    library = prefix / "lib/libgmp.a"
    work, evidence = args.work.resolve(strict=True), args.evidence.resolve(strict=True)
    binary, lean, link, stock = build_checker(commit, work, evidence, library, darwin, floor, environment)
    checker = dict(install(binary, args.checker_output), **link,
                   gmp_mpz_symbols=defined_gmp_symbols(args.checker_output, darwin),
                   minimum_macos=check_image(args.checker_output, darwin, floor))
    if not darwin:
        checker["gmp_symbol_sizes"] = compare_symbol_sizes(args.checker_output, library, stock / "lib/libgmp.a")
    require(file_digest(stock / "lib/libgmp.a") == lean["stock_gmp_sha256"], "the runner's Lean toolchain changed")
    built, cli, rust = build_cli(commit, work, evidence, prefix, args.gmp_receipt, library, checker, darwin, floor,
                                environment)
    cli.update(install(built, args.cli_output))
    require(clean_candidate(ROOT) == candidate, "the paired source changed during the build")
    receipt = dict(format="qleisli.paired-native-build", version=1, target=args.target, source_commit=commit,
                   gmp=gmp, lean=lean, rust=rust, checker=checker, cli=cli)
    write_receipt(evidence / "paired-native-build.json", receipt, args.gmp_receipt, receipt_bytes)
    return receipt


def build_signed_cli(args, baselines, environment=os.environ):
    """Relink the CLI to a signed checker against the unsigned run's GMP bytes."""
    darwin, floor, prefix, receipt_bytes, gmp = prepare(args, baselines, environment)
    require(re.fullmatch(r"[0-9a-f]{40}", args.commit) and re.fullmatch(r"[0-9a-f]{64}", args.checker_sha256)
            and args.checker_size > 0, "supply the exact source commit and signed checker identity")
    work, evidence = args.work.resolve(strict=True), args.evidence.resolve(strict=True)
    checker = dict(sha256=args.checker_sha256, size=args.checker_size)
    _, cli, rust = build_cli(args.commit, work, evidence, prefix, args.gmp_receipt, prefix / "lib/libgmp.a", checker,
                             darwin, floor, environment)
    receipt = dict(format="qleisli.paired-cli-build", version=1, target=args.target, source_commit=args.commit,
                   gmp=gmp, rust=rust, checker=checker, cli=cli)
    write_receipt(evidence / "cli-build.json", receipt, args.gmp_receipt, receipt_bytes)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    pair = commands.add_parser("pair", help="build the checker and the CLI bound to it")
    single = commands.add_parser("cli", help="relink the CLI to an already signed checker")
    for command in (pair, single):
        command.add_argument("--target", required=True)
        command.add_argument("--gmp-prefix", type=Path, required=True)
        command.add_argument("--gmp-receipt", type=Path, required=True)
        command.add_argument("--work", type=Path, required=True,
                             help="scratch directory for the toolchain copy, compiler and link map")
        command.add_argument("--evidence", type=Path, required=True)
    pair.add_argument("--checker-output", type=Path, required=True)
    pair.add_argument("--cli-output", type=Path, required=True)
    single.add_argument("--commit", required=True)
    single.add_argument("--checker-sha256", required=True)
    single.add_argument("--checker-size", type=int, required=True)
    args = parser.parse_args()
    try:
        baselines = load_baselines()
        receipt = (build_pair if args.command == "pair" else build_signed_cli)(args, baselines)
        print(json.dumps(dict(target=receipt["target"], checker=receipt["checker"]["sha256"],
                              cli=receipt["cli"]["sha256"], gmp=receipt["gmp"]["library_sha256"]), sort_keys=True))
    except (BuildError, OSError, KeyError, TypeError, ValueError, json.JSONDecodeError,
            subprocess.SubprocessError) as error:
        parser.exit(1, f"paired native build failed: {error}\n")


if __name__ == "__main__":
    main()
