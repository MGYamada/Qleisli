#!/usr/bin/env python3
"""Rehearse the retained Intel package and support crate under a macOS network sandbox.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import errno
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
from zipfile import ZipFile

from check_distribution import digest, extract_checked, git, require, verify_extracted_source
from check_maintained_support import RUST, build_workspace, fetch_companion, selected_pin, verify_locks
from check_qleisli_sources import file_digest
from check_qlirgo_support import TOOLS, capture_companion
from rehearse_macos_pkg import inventory, readback
from stage_qlirgo_support import ROOT, support_files, verify_package

SOURCE = "954dc0c26607abb280b384bc735ae03bea545a89"
PAIR = "f3e0b330b2eb6de3eed1b1d3687b4c751283b7bd"
VERSION = "0.3.2"
TARGET = "x86_64-apple-darwin"
PACKAGE = "qleisli-0.3.2-x86_64-apple-darwin-rehearsal.pkg"
PACKAGE_SHA = "28e2578af83575b3a1b58bfa1a90a1de74c4c44ed4aef19e4074b42d57c9d65e"
CRATE = "71b7c8e644fc983f26491635420b7169d714096639b7164c9991c78bdd3b073e"
INPUTS = {
    "intel": (48930639361, 16600565400, "7e0130c36b09908ffaecac3d37dcb2baf2d327e434d816b1c898beb8b72e9d25"),
    "support": (48928360184, 16597201954, "ecfaa656b385b2017b43e4399341dfefc02b99c0bbfeaa0ee7fd9b86c0320bf4"),
}
EXAMPLE_URL = "https://github.com/Qleisli/example.git"
EXAMPLE_TAG = "refs/tags/v0.1.0"
EXAMPLE_COMMIT = "8b176bc06de450383d666fc109b6ae024643430d4edc694d22bbd562eb5a96ad"
EXAMPLE_TAG_ID = "3b65825c624622347f3f3bc1271b354d6017c864361d4824143488dbc5fd316e"


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def verify_example_tag(directory):
    require(git(directory, "rev-parse", "--show-object-format=storage").strip() == b"sha256"
            and git(directory, "cat-file", "-t", EXAMPLE_TAG).strip() == b"tag"
            and git(directory, "rev-parse", EXAMPLE_TAG).strip().decode() == EXAMPLE_TAG_ID
            and git(directory, "rev-parse", f"{EXAMPLE_TAG}^{{commit}}").strip().decode() == EXAMPLE_COMMIT
            and not git(directory, "for-each-ref", "--format=%(contents:signature)", EXAMPLE_TAG).strip(),
            "the example tag must be the pinned unsigned SHA-256 object")


def stage_inputs(work):
    for name, (_, _, fingerprint) in INPUTS.items():
        require(file_digest(work / f"{name}.zip") == fingerprint, f"{name}: artifact SHA-256 mismatch")
    with ZipFile(work / "intel.zip") as bundle:
        report = json.loads(bundle.read("evidence/rehearsal.json"))
        paired = json.loads(bundle.read("evidence/paired-native-build.json"))
        compiler = json.loads(bundle.read("evidence/compiler-source.json"))
        context = dict(row.split("=", 1) for row in bundle.read("evidence/run-context.txt").decode().splitlines())
        package = bundle.read(f"output/{PACKAGE}")
    with ZipFile(work / "support.zip") as bundle:
        support_report = json.loads(bundle.read("maintained-support/report.json"))
        crate = bundle.read(f"maintained-support/package-target/package/qleisli-tooling-{VERSION}.crate")
    expected, identity = support_files(ROOT, SOURCE)
    pin = selected_pin(ROOT, VERSION)
    candidate = dict(clean=True, commit=SOURCE, tree=identity["source_tree"])
    require(context == dict(source_commit=SOURCE, workflow_commit=SOURCE,
                           run_id=str(INPUTS["intel"][0]), run_attempt="1"), "different Intel rehearsal run")
    require(support_report["candidate"] == candidate and compiler["source_tree"] == candidate["tree"]
            and compiler["source_commit"] == paired["source_commit"] == SOURCE
            and report["target"] == paired["target"] == TARGET and report["checkout_version"] == VERSION,
            "Intel and support artifacts must contain the same reviewed source")
    require(report["archive"] == dict(filename=PACKAGE, sha256=PACKAGE_SHA, size=len(package))
            and digest(package) == PACKAGE_SHA, "wrong Intel installer bytes")
    require(digest(crate) == support_report["support_package_sha256"] == CRATE
            and support_report["companion_commit"] == pin["commit"] == PAIR, "wrong support package or companion")
    require(report["payload"]["bin/qleisli"]["sha256"] == paired["cli"]["sha256"]
            and report["payload"]["bin/qleisli-kernel"]["sha256"] == paired["checker"]["sha256"],
            "package inventory differs from paired build")
    (work / PACKAGE).write_bytes(package)
    write(work / "evidence/installer.json", report)
    write(work / "evidence/paired-build.json", paired)
    return verify_package(crate, expected, VERSION), pin


def stage(work):
    evidence = work / "evidence"
    package, pin = stage_inputs(work)
    support, companion = work / "support", work / "companion"
    sources, locks = capture_companion(fetch_companion(work, PAIR), PAIR, support, VERSION, package["Cargo.lock"].data)
    verify_locks(locks, pin["locks"])
    extract_checked(package, support)
    extract_checked(sources, companion)
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "target"), MACOSX_DEPLOYMENT_TARGET="15.0")
    release = subprocess.check_output(["rustc", "-vV"], text=True, env=env).splitlines()
    require(f"release: {RUST}" in release and f"host: {TARGET}" in release, "wrong native toolchain")
    observed = build_workspace(companion, "companion", support, VERSION, TARGET, evidence, env, offline=False)
    metadata = json.loads((evidence / "companion.metadata.json").read_text())
    require(not any("gmp" in pkg["name"] or "mpfr" in pkg["name"] for pkg in metadata["packages"]),
            "the companion resolved a GMP or MPFR dependency")
    verify_extracted_source(package, support)
    verify_extracted_source(sources, companion)
    tools = {name: file_digest(work / "target/release" / name) for name in TOOLS}

    origin = work / "example-origin"
    git(work, "init", "--quiet", "--object-format=sha256", str(origin))
    git(origin, "-c", "protocol.version=2", "fetch", "--quiet", "--depth=1", "--no-tags",
        EXAMPLE_URL, f"{EXAMPLE_TAG}:{EXAMPLE_TAG}")
    verify_example_tag(origin)
    git_path = Path(shutil.which("git") or "").absolute()
    require(git_path.is_file(), "missing the staging Git executable")
    write(evidence / "inputs.json", dict(source=SOURCE, archive=PACKAGE_SHA, artifacts=INPUTS, support=CRATE,
          companion=PAIR, observed=observed, locks=locks, tools=tools, target=TARGET,
          git={"path": str(git_path), "sha256": file_digest(git_path)}))
    print("Verified both artifacts, the native companion build and the unsigned example tag.", flush=True)


def isolate(work):
    inputs = json.loads((work / "evidence/inputs.json").read_bytes())
    profile = work / "offline.sb"
    profile.write_text("(version 1)\n(allow default)\n(deny network*)\n")
    shutil.copy2(profile, work / "evidence" / profile.name)
    home, temporary = work / "offline-home", work / "offline-tmp"
    home.mkdir()
    temporary.mkdir()
    git_dir = Path(inputs["git"]["path"]).parent
    clean_env = dict(HOME=str(home), TMPDIR=str(temporary), LC_ALL="C",
                     PATH=f"{work / 'target/release'}:{git_dir}:/usr/bin:/bin:/usr/sbin:/sbin",
                     GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null",
                     GIT_COMMITTER_NAME="Offline rehearsal", GIT_COMMITTER_EMAIL="offline-rehearsal@example.invalid",
                     GIT_TERMINAL_PROMPT="0", CARGO_NET_OFFLINE="true", PYTHONDONTWRITEBYTECODE="1")
    # Prove that a listening endpoint is reachable before applying the policy.
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as control:
        control.bind(("127.0.0.1", 0))
        control.listen(2)
        address = control.getsockname()
        with socket.create_connection(address, timeout=2):
            accepted, _ = control.accept()
            accepted.close()
        subprocess.run(["/usr/bin/sandbox-exec", "-f", profile, sys.executable, "-B", __file__,
                        "offline", work, str(address[1])], env=clean_env, check=True, timeout=1600)


def verify_network(work, port):
    require(os.geteuid() != 0, "run the package and qrate without root privileges")
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=2):
            raise ValueError("sandbox allowed the live TCP control")
    except PermissionError as exc:
        require(exc.errno in (errno.EPERM, errno.EACCES), "TCP control did not receive an access denial")
        write(work / "evidence/network.json", dict(policy="deny network*", control="127.0.0.1",
              before_sandbox="connected", sandbox="permission-denied", errno=exc.errno, uid=os.geteuid()))


def offline(work, port):
    verify_network(work, port)
    evidence = work / "evidence"
    inputs = json.loads((evidence / "inputs.json").read_bytes())
    report = json.loads((evidence / "installer.json").read_bytes())
    binaries, package = work / "target/release", work / PACKAGE
    expanded = work / "expanded"
    require(file_digest(package) == PACKAGE_SHA
            and shutil.which("git") == inputs["git"]["path"]
            and file_digest(Path(inputs["git"]["path"])) == inputs["git"]["sha256"], "runtime input substitution")
    subprocess.run(["/usr/sbin/pkgutil", "--expand-full", package, expanded], check=True, timeout=180)
    payload = readback(expanded, report["payload"], report["identifier"], report["checkout_version"],
                       report["install_location"])
    cli, checker = payload / "bin/qleisli", payload / "bin/qleisli-kernel"
    for binary in (cli, checker):
        archs = subprocess.check_output(["/usr/bin/lipo", "-archs", binary], text=True).split()
        require(archs == ["x86_64"], f"unexpected Mach-O slices in {binary.name}")
    env = dict(os.environ, QLEISLI_KERNEL=str(checker))

    def verify_files():
        require(file_digest(package) == PACKAGE_SHA and inventory(payload) == report["payload"]
                and {name: file_digest(binaries / name) for name in TOOLS} == inputs["tools"], "runtime bytes changed")

    def exercise(label, argv, cwd, acceptable=(0,), timeout=300):
        result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=timeout)
        (evidence / f"{label}.stdout").write_bytes(result.stdout)
        (evidence / f"{label}.stderr").write_bytes(result.stderr)
        require(result.returncode in acceptable, f"{label}: unexpected exit {result.returncode}")
        return result

    verify_files()
    exercise("paired-checker", [sys.executable, "-B", ROOT / "scripts/check_paired_checker.py",
                                "--cli", cli, "--checker", checker], work)
    sparse = exercise("sparse-gates", [sys.executable, "-B", ROOT / "scripts/check_sparse_matrix_gates.py",
                                      "--cli", cli, "--kernel", checker], work, timeout=360)
    gates = json.loads(sparse.stdout)
    count = sum(len(item["modes"]) for case in gates["cases"].values() for item in case["decisions"].values())
    count += len(gates["outside_r3"]["decisions"])
    require(count == 83 and gates["kernel_sha256"] == file_digest(checker), "incomplete sparse gate probe")

    example = work / "example"
    exercise("clone", ["git", "-c", "core.hooksPath=/dev/null", "clone", "--quiet", "--no-local",
                       "--depth=1", "--branch", "v0.1.0", (work / "example-origin").as_uri(), example], work)
    verify_example_tag(example)

    def qrate(operation, *args, acceptable=(0,), timeout=300):
        process = exercise(operation, [binaries / "qlirgo", operation, *args, "--format=json"], example,
                           acceptable=acceptable, timeout=timeout)
        output = json.loads(process.stdout)
        require((output["format"], output["version"]) == ("qlirgo.result", 2), "unexpected qlirgo result format")
        if process.returncode == 0:
            require(output["outcome"] == "ok", f"{operation} failed")
        return output["result"], process.returncode

    doctor, _ = qrate("doctor")
    ready = [entry["name"] for entry in doctor["checks"] if entry["status"] == "ready"]
    require(len(ready) == len(doctor["checks"]) == 4, "incomplete qlirgo doctor")
    metadata, _ = qrate("metadata")
    require(metadata["qrate"] == dict(name="example", edition="2026", version="0.1.0"), "wrong qrate metadata")
    build, _ = qrate("build", timeout=360)
    native = build["native_decisions"]
    require(native["complete"] and native["requests_checked"] > 0 and native["checker_paths"] == [str(checker)]
            and build["qleisli_check"]["status"] == "passed", "qlirgo must use the packaged checker")
    docs, docs_exit = qrate("doc", "--test", acceptable=(0, 1), timeout=900)
    require(docs["summary"]["selected"] == 39 and docs["checker_sha256"] == "sha256:" + file_digest(checker),
            "documentation replay did not use the packaged checker for all 39 examples")
    verify_files()
    receipt = dict(source=SOURCE, target=TARGET, archive=PACKAGE_SHA, support=CRATE, companion=PAIR,
                   example_commit=EXAMPLE_COMMIT, tag=EXAMPLE_TAG_ID, tag_signature="unsigned",
                   doctor=ready, native_requests=native["requests_checked"], gates=count, input_id=build["input_id"],
                   docs=docs["summary"], docs_exit=docs_exit, kernel_sha256=file_digest(checker))
    write(evidence / "passed.json", receipt)
    print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    mode, directory, *args = sys.argv[1:]
    work = Path(directory).resolve(strict=True)
    if mode == "stage" and not args:
        stage(work)
    elif mode == "isolate" and not args:
        isolate(work)
    else:
        require(mode == "offline" and len(args) == 1, "expected stage, isolate or offline")
        offline(work, int(args[0]))
