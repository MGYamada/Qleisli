#!/usr/bin/env python3
"""Rehearse the v0.3.2 main Linux package and support crate on the original host class.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import io
import json
import os
import re
from pathlib import Path
import socket
import subprocess
import sys
from zipfile import ZipFile

import legacy_kernel
from check_distribution import digest, extract_checked, git, read_archive, require, verify_extracted_source
from check_maintained_support import RUST, build_workspace, fetch_companion, selected_pin, verify_locks
from check_qleisli_sources import file_digest, inventory
from check_qlirgo_support import TOOLS, capture_companion
from stage_qlirgo_support import ROOT, support_files, verify_package

SOURCE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
PAIR = "f3e0b330b2eb6de3eed1b1d3687b4c751283b7bd"
VERSION = "0.3.2"
TARGET = "x86_64-unknown-linux-gnu"
ARCHIVE = "7c061e384797cfaefef5f0e38895c58fdcbc815a899b8a8d21737454c5f03c01"
CRATE = "7a309f2b0107dd2e3ccb41538e50c8f618f4df06389b3963c59db88c0f87ca93"
INPUTS = {
    "linux": (49034120051, 16642951353, "fbb54750353a32b5bab6dc3d285f68e3d8d3a60456cce5d812f5c6ebeb549ba0"),
    "support": (49034071242, 16642348253, "05882eca635a4d24495d5de45262f2c548311279053243e0ea8ecc72e4aab581"),
}
EXAMPLE_URL = "https://github.com/Qleisli/example.git"
EXAMPLE_TAG = "refs/tags/v0.1.0"
EXAMPLE_COMMIT = "8b176bc06de450383d666fc109b6ae024643430d4edc694d22bbd562eb5a96ad"
EXAMPLE_TAG_ID = "3b65825c624622347f3f3bc1271b354d6017c864361d4824143488dbc5fd316e"


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def stage(work):
    evidence = work / "evidence"
    for name, (_, _, fingerprint) in INPUTS.items():
        require(file_digest(work / f"{name}.zip") == fingerprint, f"{name}: artifact SHA-256 mismatch")
    with ZipFile(work / "linux.zip") as bundle:
        report = json.loads(bundle.read("evidence/rehearsal.json"))
        legacy = json.loads(bundle.read("evidence/legacy-kernel.json"))
        archive = report["archive"]
        name = f"qleisli-{VERSION}-{TARGET}"
        require(archive["name"] == f"{name}.tar.gz", "wrong Linux package name")
        payload = bundle.read(f"output/{archive['name']}")
    with ZipFile(work / "support.zip") as bundle:
        support_report = json.loads(bundle.read("maintained-support/report.json"))
        crate = bundle.read(f"maintained-support/package-target/package/qleisli-tooling-{VERSION}.crate")
    expected, identity = support_files(ROOT, SOURCE)
    pin = selected_pin(ROOT, VERSION)
    candidate = dict(clean=True, commit=SOURCE, tree=identity["source_tree"])
    require(report["source"] == support_report["candidate"] == candidate and report["target"] == TARGET,
            "Linux and support artifacts must contain the same reviewed source")
    require(digest(payload) == archive["sha256"] == ARCHIVE and len(payload) == archive["size"],
            "wrong Linux payload bytes")
    require(digest(crate) == support_report["support_package_sha256"] == CRATE
            and support_report["companion_commit"] == pin["commit"] == PAIR, "wrong support package or companion")
    files = read_archive(io.BytesIO(payload), name)
    actual = {path: dict(mode=entry.mode, size=len(entry.data), sha256=digest(entry.data))
              for path, entry in files.items()}
    require(actual == report["native"]["files"], "Linux payload inventory differs")

    package = verify_package(crate, expected, VERSION)
    support, companion = work / "support", work / "companion"
    sources, locks = capture_companion(fetch_companion(work, PAIR), PAIR, support, VERSION, package["Cargo.lock"].data)
    verify_locks(locks, pin["locks"])
    extract_checked(files, work / "payload")
    extract_checked(package, support)
    extract_checked(sources, companion)
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "target"))
    release = subprocess.check_output(["rustc", "-vV"], text=True, env=env).splitlines()
    require(f"release: {RUST}" in release and f"host: {TARGET}" in release, "wrong native toolchain")
    observed = build_workspace(companion, "companion", support, VERSION, TARGET, evidence, env, offline=False)
    messages = subprocess.check_output(["cargo", "test", "--frozen", "--release", "--lib", "--no-run",
                                        "--message-format=json-render-diagnostics"], cwd=companion, env=env)
    qualification, = [Path(row["executable"]) for row in map(json.loads, messages.splitlines())
                      if row["reason"] == "compiler-artifact" and row["target"]["name"] == "qlirgo_tools"
                      and row["profile"]["test"] and row["executable"]]
    wrong = legacy_kernel.prepare(TARGET, work / "legacy")
    require(wrong == legacy | {"checker": wrong["checker"]}, "wrong v0.3.1 comparison checker")
    write(evidence / "legacy-kernel.json", legacy)
    metadata = json.loads((evidence / "companion.metadata.json").read_text())
    require(not any("gmp" in pkg["name"] or "mpfr" in pkg["name"] for pkg in metadata["packages"]),
            "the companion resolved a GMP or MPFR dependency")
    verify_extracted_source(package, support)
    verify_extracted_source(sources, companion)
    binaries = work / "target/release"
    tools = {name: file_digest(binaries / name) for name in TOOLS}

    origin = work / "example-origin"
    git(work, "init", "--quiet", "--object-format=sha256", str(origin))
    git(origin, "-c", "protocol.version=2", "fetch", "--quiet", "--depth=1", "--no-tags",
        EXAMPLE_URL, f"{EXAMPLE_TAG}:{EXAMPLE_TAG}")
    verify_example_tag(origin)
    write(evidence / "inputs.json", dict(candidate=candidate, archive=archive, payload=actual, artifacts=INPUTS,
          support=CRATE, companion=PAIR, observed=observed, locks=locks, tools=tools, target=TARGET,
          qualification=dict(path=str(qualification), sha256=file_digest(qualification))))
    print("Verified the distribution, support package, dependency locks and example tag.", flush=True)


def verify_example_tag(directory):
    require(git(directory, "rev-parse", "--show-object-format=storage").strip() == b"sha256"
            and git(directory, "cat-file", "-t", EXAMPLE_TAG).strip() == b"tag"
            and git(directory, "rev-parse", EXAMPLE_TAG).strip().decode() == EXAMPLE_TAG_ID
            and git(directory, "rev-parse", f"{EXAMPLE_TAG}^{{commit}}").strip().decode() == EXAMPLE_COMMIT
            and not git(directory, "for-each-ref", "--format=%(contents:signature)", EXAMPLE_TAG).strip(),
            "the example tag is not the pinned unsigned SHA-256 object")


def offline(work, original_namespace):
    namespace = os.readlink("/proc/self/ns/net")
    interfaces = [name for _, name in socket.if_nameindex()]
    require(namespace != original_namespace and interfaces == ["lo"] and os.geteuid() > 0,
            "expected an unprivileged, isolated Linux network namespace")
    evidence = work / "evidence"
    inputs = json.loads((evidence / "inputs.json").read_text())
    write(evidence / "network.json", dict(original=original_namespace, isolated=namespace,
          interfaces=interfaces, uid=os.geteuid()))
    binaries, payload = work / "target/release", work / "payload"
    kernel = payload / "bin/qleisli-kernel"
    wrong = work / "legacy/bin/qleisli-kernel"
    legacy = json.loads((evidence / "legacy-kernel.json").read_text())
    qualification = inputs["qualification"]
    test_binary = Path(qualification["path"])
    home, temp = work / "offline-home", work / "offline-tmp"
    home.mkdir()
    temp.mkdir()

    def verify_files():
        require(inventory(payload) == {path: entry["sha256"] for path, entry in inputs["payload"].items()},
                "the Qleisli payload changed")
        require({name: file_digest(binaries / name) for name in TOOLS} == inputs["tools"],
                "a companion executable changed")
        require(file_digest(test_binary) == qualification["sha256"]
                and file_digest(wrong) == legacy["checker_sha256"], "qualification tools changed")

    verify_files()
    run_env = dict(HOME=str(home), TMPDIR=str(temp), PATH=f"{binaries}:/usr/bin:/bin",
                   QLEISLI_KERNEL=str(kernel), LC_ALL="C", GIT_ALLOW_PROTOCOL="file",
                   GIT_TERMINAL_PROMPT="0", GIT_COMMITTER_NAME="Offline rehearsal",
                   GIT_COMMITTER_EMAIL="offline-rehearsal@example.invalid",
                   CARGO_NET_OFFLINE="true", PYTHONDONTWRITEBYTECODE="1")

    def exercise(label, argv, cwd, timeout=300, **overrides):
        trace = evidence / f"{label}.strace"
        command = ["/usr/bin/strace", "-f", "-qq", "-s", "512", "-e", "trace=execve,execveat,%network",
                   "-o", trace, *argv]
        result = subprocess.run(command, cwd=cwd, env=run_env | overrides, capture_output=True, timeout=timeout)
        (evidence / f"{label}.stdout").write_bytes(result.stdout)
        (evidence / f"{label}.stderr").write_bytes(result.stderr)
        calls = trace.read_text(errors="replace")
        require("socket(AF_INET," not in calls and "socket(AF_INET6," not in calls,
                f"{label}: attempted to create an IP socket")
        for tool in ("cargo", "rustup", "lake", "lean"):
            require(f'/{tool}"' not in calls, f"{label}: invoked {tool} at runtime")
        return result

    require(exercise("paired-checker", [sys.executable, "-B", ROOT / "scripts/check_paired_checker.py",
                                       "--cli", payload / "bin/qleisli", "--checker", kernel], work).returncode == 0,
            "paired checker first use or a refusal failed")
    protocol = exercise("legacy-contracts", [sys.executable, "-B", ROOT / "scripts/test_native_execution_protocol.py",
                                               "--kernel", kernel], work, timeout=360)
    summary = re.search(rb"VerificationRequest v1 finite/contract/caller/qmatch/coefficient checks: ([0-9]+) passed", protocol.stdout)
    require(protocol.returncode == 0 and summary is not None, "the packaged checker failed the legacy-inclusive native protocol")
    protocol_count = int(summary[1])
    require(protocol_count == 276, "incomplete protocol replay")

    group = "qlirgo::qualification::tests::"
    name = group + "doctor_and_nonempty_qrate_use_the_qualified_checker"
    pair = exercise("candidate-fixtures", [test_binary, name, "--exact", "--ignored"], work,
                    QLIRGO_QUALIFICATION_TEST_PAIRED_PREFIX=str(payload),
                    QLIRGO_QUALIFICATION_TEST_WRONG_CHECKER=str(wrong))
    require(pair.returncode == 0 and f"test {name} ... ok".encode() in pair.stdout,
            "the candidate route failed with the packaged pair")
    records = exercise("qualification-records", [test_binary, group], work)
    require(records.returncode == 0 and b"8 passed; 0 failed; 2 ignored" in records.stdout,
            "qualification record controls failed")

    example = work / "example"
    require(exercise("clone", ["git", "-c", "core.hooksPath=/dev/null", "clone", "--quiet", "--no-local",
                             "--depth=1", "--branch", "v0.1.0", (work / "example-origin").as_uri(), example],
                     work).returncode == 0, "offline example clone failed")
    verify_example_tag(example)

    def qrate(label, *args, code=0, timeout=300):
        result = exercise(label, [binaries / "qlirgo", *args, "--format=json"], example, timeout=timeout)
        require(result.returncode == code, f"{label}: unexpected exit {result.returncode}")
        report = json.loads(result.stdout)
        require((report["format"], report["version"]) == ("qlirgo.result", 2), "unexpected qlirgo report")
        if code == 0:
            require(report["outcome"] == "ok", f"{label}: {report['outcome']}")
        return report["result"]

    doctor = qrate("doctor", "doctor")
    ready = [row["name"] for row in doctor["checks"] if row["status"] == "ready"]
    require(len(ready) == 4 and len(doctor["checks"]) == len(ready), "incomplete qlirgo doctor")
    require(qrate("metadata", "metadata")["qrate"] == dict(name="example", edition="2026", version="0.1.0"),
            "wrong qrate metadata")
    checked = qrate("check", "check", timeout=360)
    build = qrate("build", "build", timeout=360)
    require(checked["native_decisions"] == build["native_decisions"] and checked["input_id"] == build["input_id"]
            and checked["qleisli_check"]["status"] == "passed", "check and build differ")
    require(build["input_id"] == "sha256:94f1dcdf4685e9bcf41b4e8b18567c6505e149d6b32a10bbbfbae416c474cba0",
            "unexpected example input identity")
    native = build["native_decisions"]
    require(native["complete"] and native["requests_checked"] == 15 and native["checker_paths"] == [str(kernel)]
            and build["qleisli_check"]["status"] == "passed", "the qrate did not pass through the packaged checker")

    docs = exercise("doc-test", [binaries / "qlirgo", "doc", "--test", "--format=json"], example, timeout=900)
    doc = json.loads(docs.stdout)["result"]
    require(docs.returncode == 0 and doc["summary"]["selected"] == doc["summary"]["matched"] == 39
            and len(doc["examples"]) == 39
            and all(row["verification"] == row["execution"] == "passed" and row["comparison"] == "matched"
                    for row in doc["examples"])
            and doc["checker_sha256"] == "sha256:" + file_digest(kernel),
            "the documentation replay did not run all 39 examples with the packaged checker")
    verify_files()
    receipt = dict(candidate=SOURCE, target=TARGET, archive=ARCHIVE, support=CRATE, companion=PAIR,
                   example_commit=EXAMPLE_COMMIT, tag=EXAMPLE_TAG_ID, tag_signature="unsigned",
                   doctor=ready, native_requests=native["requests_checked"], input_id=build["input_id"],
                   docs=doc["summary"], docs_exit=docs.returncode, kernel_sha256=file_digest(kernel),
                   packaged_protocol_checks=protocol_count, reviewed_legacy_checker_sha256=file_digest(wrong),
                   qualification_test=name, qualification_records="synthetic-fixtures")
    write(evidence / "passed.json", receipt)
    print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    mode, path, *args = sys.argv[1:]
    work = Path(path).resolve(strict=True)
    if mode == "stage" and not args:
        stage(work)
    else:
        require(mode == "offline" and len(args) == 1, "expected staging or an isolated runtime check")
        offline(work, args[0])
