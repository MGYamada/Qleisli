#!/usr/bin/env python3
"""Rehearse the pinned source companion with the exact selected package binaries offline.

The opt-in qlirgo tests use fixture authorities. This records a source rehearsal
only. It cannot issue candidate, public, or registry qualification.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import pwd
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_pinned_gmp import host_target
from check_distribution import (clean_candidate, digest, extract_checked, git, require, verify_extracted_source)
from check_maintained_support import fetch_companion, support_pin, verify_locks
from check_qleisli_sources import PIN, file_digest
from check_qlirgo_support import TOOLS, WORKSPACES, capture_companion, test_workspace
from check_ratification_packet import json_object
from gmp_relink_probe import check_isolation, offline
from stage_qlirgo_support import NAME, rehearsal_version, support_files, verify_package

VERSION = rehearsal_version()
GNU = "x86_64-unknown-linux-gnu"
MUSL = "x86_64-unknown-linux-musl"
PROBES = (
    "doctor_and_nonempty_qrate_use_the_qualified_checker",
    "installed_cli::installed_cli_uses_only_the_acquired_pair",
    "installed_cli::cargo_install_uses_registry_records_without_a_build_binding",
    "doctor_and_nonempty_qrate_use_the_prebuilt_pair",
)


def check_images(args):
    pair = json_object(args.pair.read_bytes(), "paired build")
    require(pair.get("format") == "qleisli.paired-native-build" and type(pair.get("version")) is int
            and pair["version"] == 1 and pair.get("source_commit") == args.commit
            and pair.get("target") == args.target, "different native build, commit or target")
    images = {}
    for name, kind, expected in (("qleisli", "cli", args.cli_sha256),
                                 ("qleisli-kernel", "checker", args.kernel_sha256)):
        binary = args.payload / "bin" / name
        require(binary.is_file() and not binary.is_symlink() and os.access(binary, os.X_OK)
                and file_digest(binary) == expected == pair[kind]["sha256"],
                f"{name} does not match the extracted package and paired build")
        images[name] = expected
    require(args.legacy_kernel_sha256 != args.kernel_sha256
            and file_digest(args.legacy_kernel) == args.legacy_kernel_sha256,
            "wrong legacy control")
    return images


def capture(args):
    source = clean_candidate(args.root)
    require(source["commit"] == args.commit, "unexpected source checkout")
    files, record = support_files(args.root, args.commit)
    require(record["source_tree"] == source["tree"] and record["product_version"] == VERSION,
            f"expected the {VERSION} support tree")
    pin = support_pin(git(args.root, "--no-replace-objects", "show", f"{args.commit}:{PIN}"), VERSION)
    return files, source, pin


def companion(args, files, pin):
    archive = args.work / "target/package" / f"{NAME}-{VERSION}.crate"
    raw = archive.read_bytes()
    packaged = verify_package(raw, files, VERSION)
    linked, identities = capture_companion(args.work / "companion-git", pin["commit"],
                                           args.work / "support", VERSION, packaged["Cargo.lock"].data)
    verify_locks(identities, pin["locks"])
    require(all(item["original_lock_sha256"] == item["linked_lock_sha256"]
                for item in identities.values()), "local linkage changed a pinned source lock")
    return packaged, linked, identities, digest(raw)


def environment(args, home):
    work = args.work
    env = dict(HOME=str(home), TMPDIR=str(work / "tmp"), PATH=f"{args.rust_bin}:/usr/bin:/bin:/usr/sbin:/sbin",
               CARGO_HOME=str(work / "cargo"), CARGO_TARGET_DIR=str(work / "target"),
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_DEV_OPT_LEVEL="1", CARGO_INCREMENTAL="0",
               CARGO_BUILD_JOBS="3", RUST_TEST_THREADS="2", LC_ALL="C")
    if args.target == GNU:
        env["CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER"] = "musl-gcc"
    else:
        env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
    return env


def test_environment(args, home):
    return environment(args, home) | dict(CARGO_NET_OFFLINE="true", QLEISLI_SOURCE_ROOT=str(args.work / "support"),
                                           QLEISLI_KERNEL=str(args.payload / "bin/qleisli-kernel"))


def workspace_log(args, workspace):
    return args.evidence / f"{Path(workspace).name or 'qlirgo'}.log"


def prepare(args):
    files, _, pin = capture(args)
    check_images(args)
    work = args.work
    work.mkdir(mode=0o700)
    for name in ("tmp", "cargo", "home"):
        (work / name).mkdir(mode=0o700)
    env = environment(args, work / "home")
    fetch_companion(work, pin["commit"])
    extract_checked(files, work / "staged")
    subprocess.run(["cargo", "package", "--locked", "--no-verify"], cwd=work / "staged", env=env, check=True)
    packaged, linked, _, _ = companion(args, files, pin)
    extract_checked(packaged, work / "support")
    extract_checked(linked, work / "companion")
    for workspace in WORKSPACES:
        subprocess.run(["cargo", "fetch", "--locked"], cwd=work / "companion" / workspace, env=env, check=True)
    # The Unix process supervision tests invoke ps, which cannot run inside
    # the macOS network sandbox. Keep all developer tests mandatory before
    # the separately isolated installation, command and matrix probes.
    args.evidence.mkdir()
    tests = test_environment(args, work / "home")
    for workspace in WORKSPACES:
        test_workspace(work / "companion", workspace, work / "support", VERSION, tests,
                       args.target, workspace_log(args, workspace))
    verify_extracted_source(packaged, work / "support")
    verify_extracted_source(linked, work / "companion")
    manifest = preparation(args)
    (work / "prepared.json").write_text(json.dumps(manifest, sort_keys=True))
    return digest((work / "prepared.json").read_bytes())


def tool_ids(directory):
    return {name: file_digest(directory / name) for name in TOOLS}


def preparation(args):
    return dict(tools=tool_ids(args.work / "target/debug"),
                test_logs={name: file_digest(workspace_log(args, name)) for name in WORKSPACES},
                support_archive=file_digest(args.work / "target/package" / f"{NAME}-{VERSION}.crate"),
                paired_build=file_digest(args.pair), executables=check_images(args))


def probe_command(name, target):
    require(name in PROBES, "unlisted companion rehearsal")
    extra = ["--target", MUSL] if target == GNU and name == PROBES[-1] else []
    return ["cargo", "test", "--frozen", "--lib", *extra, f"qlirgo::qualification::tests::{name}",
            "--", "--exact", "--ignored", "--test-threads=1"]


def verify_probe(log, name):
    expected = f"test qlirgo::qualification::tests::{name} ... ok"
    require(log.splitlines().count(expected) == 1
            and len(re.findall(r"^test result: ok\. 1 passed; 0 failed; 0 ignored;", log, re.M)) == 1,
            f"expected one successful ignored test for {name}")


def validate_cli(records, binaries, kernel, kernel_sha, stdlib):
    doctor, created, checked, doctest = (records[name] for name in ("doctor", "new", "check", "doc-test"))
    rows = doctor["checks"]
    tools = {row["name"]: row["tool"] for row in rows}
    require(len(rows) == 4 and set(tools) == {*TOOLS[1:], "native_checker"}
            and all(row["status"] == "ready" for row in rows), "incomplete doctor probe")
    tools["qlirgo"] = doctor["tool"]
    for name, expected in binaries.items():
        info = tools[name]
        require(info["name"] == name and info["executable_sha256"] == "sha256:" + expected
                and info["version"] == info["qleisli_version"] == VERSION,
                f"unmatched {name} executable")
    require(created["name"] == "first" and "src/lib.qli" in created["created"]
            and checked["source_count"] == 1 and checked["qleisli_check"]["status"] == "passed"
            and checked["tool"] == doctest["tool"] == tools["qlirgo"], "expected a checked nonempty qrate")
    native = checked["native_decisions"]
    require(native["complete"] is True and native["checker_paths"] == [str(kernel)]
            and native["concrete_ir_roots"]["local"] == 1 and native["concrete_ir_roots"]["bundled"] > 0
            and native["requests_checked"] > 0 and native["count"] > 0, "missing matching native decisions")
    effective = checked["effective_std"]
    std = effective["std"]
    modules = [dict(name="std::" + Path(path).stem, sha256="sha256:" + value)
               for path, value in sorted(stdlib.items()) if path.startswith("stdlib/src/") and path.endswith(".qli")]
    require(effective == doctest["effective_std"] and effective["qleisli_version"] == std["version"] == VERSION
            and std["edition"] == "2026" and std["manifest_sha256"] == "sha256:" + stdlib["stdlib/Qlirgo.toml"]
            and modules and std["modules"] == modules, "different bundled standard library")
    require(doctest["checker_sha256"] == "sha256:" + kernel_sha
            and doctest["summary"] == dict(matched=1, selected=1, status="passed")
            and len(doctest["examples"]) == 1 and doctest["examples"][0]["verification"] == "passed",
            "expected the generated documentation example to pass with the selected checker")


def smoke_tools(args, directory, label, stdlib):
    """Exercise the real source-built programs separately from the trial harness."""
    prefix = args.work / label
    prefix.mkdir()
    kernel = args.payload / "bin/qleisli-kernel"
    ids = tool_ids(directory)
    env = dict(PATH=str(directory), HOME=str(prefix), TMPDIR=str(prefix), QLEISLI_KERNEL=str(kernel))
    results, logs = {}, {}
    for name, command in (("doctor", ["doctor"]), ("new", ["new", "first"]), ("check", ["check"]),
                          ("doc-test", ["doc", "--test"])):
        project = prefix / "first" if name in ("check", "doc-test") else prefix
        raw = subprocess.check_output([directory / "qlirgo", *command, "--format=json"],
                                      cwd=project, env=env, timeout=180)
        envelope = json_object(raw, name)
        require(envelope["format"] == "qlirgo.result" and envelope["version"] == 2
                and envelope["command"] == name and envelope["outcome"] == "ok" and not envelope["diagnostics"],
                f"unexpected {name} response")
        path = args.evidence / f"{label}-{name}.json"
        path.write_bytes(raw)
        logs[path.name] = digest(raw)
        results[name] = envelope["result"]
    validate_cli(results, ids, kernel, args.kernel_sha256, stdlib)
    require(tool_ids(directory) == ids, "source tools changed during the CLI run")
    return dict(tools=ids, logs=logs, source_sha256=file_digest(prefix / "first/src/lib.qli"))


def verify_trial_log(log, target, route, source, installed):
    """Check the pinned development harness's complete stage transcript."""
    require(route in ("crates_io", "prebuilt"), "unknown trial route")
    expected = [
        f"{VERSION} {target} {stage} {selected} three passes reviewed, synthetic only sha256:{image}"
        for stage, selected, image in (("candidate", "candidate", source),
                                       ("public", "candidate", source), ("pair", route, installed))
    ]
    require(log.splitlines() == expected, "incomplete or mismatched verifier trial")


def run_cli_trials(args, env, prebuilt):
    """Use the selected qlirgo to collect evidence and the example only to review it."""
    repo = args.work / "companion"
    target = args.work / "target"
    host = target / "debug"
    installed = Path(env["HOME"]) / "tracked-trial"
    installed.mkdir(mode=0o700)
    subprocess.run(["cargo", "build", "--frozen", "--example", "review_pair_trial"],
                   cwd=repo, env=env, check=True)
    # Build a separate tracked installation without replacing the images
    # captured before isolation. This exercises the route with local source.
    subprocess.run(["cargo", "install", "--locked", "--offline", "--debug", "--bins", "--path", ".",
                    "--target-dir", args.work / "tracked-target", "--root", installed],
                   cwd=repo, env=env, check=True)
    bundle = target / MUSL / "debug" if args.target == GNU else host
    reports = {}
    for route, triple, source, pair in (
            ("crates_io", args.target, host, installed / "bin"),
            ("prebuilt", prebuilt, bundle, bundle)):
        reviewer = source / "examples/review_pair_trial"
        inputs = dict(source_tools=tool_ids(source), pair_tools=tool_ids(pair),
                      reviewer_sha256=file_digest(reviewer))
        command = [sys.executable, "-B", "scripts/rehearse_qualification_trial.py",
                   "--bin-dir", source, "--target", triple, "--route", route]
        if route == "crates_io":
            command.extend(["--registry-bin", pair])
        path = args.evidence / f"trial-{route}.log"
        with path.open("xb") as log:
            subprocess.run(command, cwd=repo, env=env, stdout=log, check=True)
        verify_trial_log(path.read_text(), triple, route, inputs["source_tools"]["qlirgo"],
                         inputs["pair_tools"]["qlirgo"])
        require(inputs["source_tools"] == tool_ids(source) and inputs["pair_tools"] == tool_ids(pair)
                and inputs["reviewer_sha256"] == file_digest(reviewer), "trial executable changed")
        reports[route] = dict(target=triple, log_sha256=file_digest(path), **inputs)
    return reports


def run_probes(args, env, stdlib):
    directory = args.work / "companion"
    env = env | dict(QLIRGO_QUALIFICATION_TEST_PAIRED_PREFIX=str(args.payload),
                     QLIRGO_QUALIFICATION_TEST_WRONG_CHECKER=str(args.legacy_kernel))
    prebuilt = args.target
    if args.target == GNU:
        prebuilt = MUSL
        subprocess.run(["cargo", "build", "--frozen", "--bins", "--example", "review_pair_trial", "--target", MUSL],
                       cwd=directory, env=env, check=True)
    logs = {}
    for name in PROBES:
        print(f"Offline rehearsal of {name}", flush=True)
        path = args.evidence / (name.split("::")[-1] + ".log")
        with path.open("xb") as out:
            subprocess.run(probe_command(name, args.target), cwd=directory, env=env,
                           stdout=out, check=True)
        verify_probe(path.read_text(), name)
        logs[name] = file_digest(path)
    binaries = args.work / "target"
    if args.target == GNU:
        binaries /= MUSL
    direct = {args.target: smoke_tools(args, args.work / "target/debug", "host-cli", stdlib)}
    if args.target == GNU:
        direct[MUSL] = smoke_tools(args, binaries / "debug", "musl-cli", stdlib)
    return dict(prebuilt_target=prebuilt, source_cli=direct, probes=logs,
                cli_trials=run_cli_trials(args, env, prebuilt))


def rehearse(args, home):
    work = args.work
    env = test_environment(args, home)
    os.environ.clear()
    os.environ.update(env)
    tempfile.tempdir = env["TMPDIR"]
    rustc = subprocess.check_output(["rustc", "-vV"], text=True)
    require("release: 1.99.1" in rustc.splitlines() and f"host: {args.target}" in rustc.splitlines(),
            "unexpected native Rust toolchain")
    files, source, pin = capture(args)
    pair_sha = file_digest(args.pair)
    images = check_images(args)
    packaged, linked, identities, archive_sha = companion(args, files, pin)
    package, repo = work / "support", work / "companion"
    verify_extracted_source(packaged, package)
    verify_extracted_source(linked, repo)
    prepared = (work / "prepared.json").read_bytes()
    require(digest(prepared) == args.prepared_sha256
            and json_object(prepared, "preparation") == preparation(args),
            "changed inputs between developer tests and network isolation")
    for workspace in WORKSPACES:
        identities[workspace]["test_log_sha256"] = file_digest(workspace_log(args, workspace))
    tools = tool_ids(work / "target/debug")
    stdlib = {key: digest(item.data) for key, item in packaged.items() if key.startswith("stdlib/")}
    routes = run_probes(args, env, stdlib)
    with (args.evidence / "matrix.json").open("xb") as out:
        subprocess.run([sys.executable, "-B", "scripts/check_sparse_matrix_cutover.py",
                        "--compiler", args.payload / "bin/qleisli", "--compiler-sha256", args.cli_sha256,
                        "--candidate", args.payload / "bin/qleisli-kernel", "--candidate-sha256", args.kernel_sha256,
                        "--reference", args.legacy_kernel, "--reference-sha256", args.legacy_kernel_sha256],
                       cwd=args.root, stdout=out, check=True)
    verify_extracted_source(packaged, package)
    verify_extracted_source(linked, repo)
    require(check_images(args) == images and pair_sha == file_digest(args.pair)
            and tools == tool_ids(work / "target/debug") and clean_candidate(args.root) == source,
            "source or executable changed during offline rehearsal")
    require(archive_sha == file_digest(work / "target/package" / f"{NAME}-{VERSION}.crate"),
            "support archive changed during offline rehearsal")
    require(json_object(prepared, "preparation") == preparation(args),
            "developer inputs changed during isolated probes")
    record = dict(format="qleisli.offline-source-companion", version=1, product_version=VERSION,
                  source=source, target=args.target, rustc=rustc, pin=pin, network_control_denied=True,
                  workspace_tests="cargo-frozen-before-isolation", offline_checks=["probes", "source_cli", "matrix"],
                  packaged_executables=images, paired_build_sha256=pair_sha,
                  legacy_kernel_sha256=args.legacy_kernel_sha256, tools=tools, workspaces=identities,
                  support_package_sha256=archive_sha, routes=routes, authority="test-fixtures-only",
                  stdlib=stdlib,
                  matrix_sha256=file_digest(args.evidence / "matrix.json"))
    with (args.evidence / "receipt.json").open("x") as out:
        print(json.dumps(record, sort_keys=True, indent=2), file=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "pair", "payload", "legacy-kernel", "rust-bin"):
        parser.add_argument("--" + name, type=lambda x: Path(x).resolve(strict=True), required=True)
    for name in ("target", "commit", "cli-sha256", "kernel-sha256", "legacy-kernel-sha256"):
        parser.add_argument("--" + name, required=True)
    for name in ("work", "evidence"):
        parser.add_argument("--" + name, type=lambda x: Path(x).resolve(), required=True)
    parser.add_argument("--offline-control", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--prepared-sha256", help=argparse.SUPPRESS)
    args = parser.parse_args()
    require(args.target == host_target(), "use the native target")
    darwin = args.target.endswith("-darwin")
    if args.offline_control is None:
        prepared = prepare(args)
        offline(Path(__file__).resolve(), [*sys.argv[1:], "--prepared-sha256", prepared], darwin, sys.executable)
    else:
        check_isolation(args.offline_control, darwin)
        # qlirgo requires a private installation prefix with protected ancestors.
        with tempfile.TemporaryDirectory(prefix=".qlirgo-rehearsal-", dir=pwd.getpwuid(os.getuid()).pw_dir) as home:
            rehearse(args, home)


if __name__ == "__main__":
    main()
