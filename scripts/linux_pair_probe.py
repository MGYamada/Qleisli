"""One-off offline development rehearsal for the two fixed Actions artifacts."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
from zipfile import ZipFile

from check_distribution import digest, extract_checked, read_archive, require, verify_extracted_source
from check_installation import quickstart
from check_maintained_support import RUST, fetch_companion, selected_pin, verify_locks
from check_qleisli_sources import check_bundled_std, file_digest, inventory
from check_qlirgo_support import TOOLS, capture_companion, verify_resolution
from check_v031_first_use import EXECUTION, SOURCE
from stage_qlirgo_support import ROOT, support_files, verify_package
import legacy_kernel

BASE = "63f970e79a1a6228ed50289dde9d6a6ecf4c1120"
PAIR = "f3e0b330b2eb6de3eed1b1d3687b4c751283b7bd"
VERSION = "0.3.2"
GNU = "x86_64-unknown-linux-gnu"
MUSL = "x86_64-unknown-linux-musl"
ARCHIVE = "8a50ba8d5876720ea2250d4fd208aeb9f1e69d6633a22fb479b399bfdc57cde5"
CRATE = "75388c85c994bd22976569288588a2485e3833b3dd0693ef4e2a68944ffdb639"
INPUTS = {
    "linux": (48866658172, 16565922925, "df289ee4cb043ab7ed3b7b543919fd869df0d92dda53c0caf27833d652975e9f"),
    "support": (48837899841, 16552933201, "c393dfa228e59b5fd217be74f81f38228120855038cda1046d2e65afa314d725"),
}


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def stage(work, companion_git):
    inputs = {}
    for name, (run, artifact, expected) in INPUTS.items():
        path = work / f"{name}.zip"
        require(file_digest(path) == expected, f"wrong {name} artifact")
        inputs[name] = dict(run=run, artifact=artifact, sha256=expected)
    with ZipFile(work / "linux.zip") as bundle:
        receipt = json.loads(bundle.read("evidence/rehearsal.json"))
        legacy = json.loads(bundle.read("evidence/legacy-kernel.json"))
        archive = receipt["archive"]
        payload = bundle.read("output/" + archive["name"])
    require(receipt["target"] == GNU and receipt["product_version"] == VERSION
            and receipt["source"]["commit"] == BASE and receipt["source"]["clean"]
            and digest(payload) == archive["sha256"] == ARCHIVE and len(payload) == archive["size"],
            "incorrect Qleisli Linux package")
    files = read_archive(io.BytesIO(payload), f"qleisli-{VERSION}-{GNU}")
    actual = {name: dict(mode=f.mode, size=len(f.data), sha256=digest(f.data)) for name, f in files.items()}
    require(actual == receipt["native"]["files"], "Linux inventory mismatch")
    extract_checked(files, work / "upstream")
    with ZipFile(work / "support.zip") as bundle:
        report = json.loads(bundle.read("maintained-support/report.json"))
        crate = bundle.read(f"maintained-support/package-target/package/qleisli-tooling-{VERSION}.crate")
    expected, source = support_files(ROOT, BASE)
    pin = selected_pin(ROOT, VERSION)
    require(report["candidate"] == dict(clean=True, commit=BASE, tree=source["source_tree"])
            and source["source_tree"] == receipt["source"]["tree"]
            and pin["commit"] == report["companion_commit"] == PAIR
            and digest(crate) == report["support_package_sha256"] == CRATE, "wrong support package")
    package = verify_package(crate, expected, VERSION)
    sources, locks = capture_companion(companion_git, PAIR, work / "support", VERSION, package["Cargo.lock"].data)
    verify_locks(locks, pin["locks"])
    extract_checked(package, work / "support")
    extract_checked(sources, work / "companion")
    write(work / "evidence/inputs.json", dict(inputs=inputs, upstream=BASE, archive=archive, files=actual,
          support_package_sha256=CRATE, companion=PAIR, locks=locks, old_checker=legacy["checker_sha256"]))
    print("Verified the original Linux payload, support crate and four qlirgo locks", flush=True)
    return package, sources, legacy


def build(work, target):
    package, sources, legacy = stage(work, fetch_companion(work, PAIR))
    old = legacy_kernel.prepare(GNU, work / "legacy")
    require(old == (legacy | {"checker": old["checker"]}), "wrong v0.3.1 Linux checker")
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "target"))
    if target == MUSL:
        env["CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER"] = "musl-gcc"

    def cargo(*args, capture=False):
        return subprocess.run(["cargo", "+" + RUST, *args], check=True, cwd=work / "companion",
                              env=env, stdout=subprocess.PIPE if capture else None).stdout

    cargo("fetch", "--locked", "--target", target)
    meta = cargo("metadata", "--frozen", "--format-version=1", "--filter-platform", target, capture=True)
    verify_resolution(json.loads(meta), work / "support", VERSION)
    cargo("build", "--frozen", "--release", "--bins", "--target", target)
    messages = cargo("test", "--frozen", "--release", "--lib", "--target", target, "--no-run",
                     "--message-format=json-render-diagnostics", capture=True)
    test, = [Path(row["executable"]) for row in map(json.loads, messages.splitlines())
             if row["reason"] == "compiler-artifact" and row["target"]["name"] == "qlirgo_tools"
             and row["profile"]["test"] and row["executable"]]
    verify_extracted_source(package, work / "support")
    verify_extracted_source(sources, work / "companion")
    tools = work / "installed/bin"
    tools.mkdir(parents=True)
    for name in TOOLS:
        shutil.copy2(work / "target" / target / "release" / name, tools / name)
    (tools / "deps").mkdir()
    shutil.copy2(test, tools / "deps/probe")
    write(work / "evidence/build.json", dict(target=target, rust=RUST, tools=inventory(tools),
          metadata_sha256=digest(meta), run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
          workflow_commit=os.environ["GITHUB_SHA"], upstream_target=GNU))
    print("Built and checked", target, flush=True)


def offline(work, target, online):
    evidence = work / "evidence"
    net = os.readlink("/proc/self/ns/net")
    interfaces = [name for _, name in socket.if_nameindex()]
    require(net != online and interfaces == ["lo"] and os.geteuid() != 0, "isolation failed")
    network = dict(original=online, offline=net, interfaces=interfaces, uid=os.geteuid())
    write(evidence / "network.json", network)
    print("Offline network namespace:", network, flush=True)
    inputs = json.loads((evidence / "inputs.json").read_text())
    built = json.loads((evidence / "build.json").read_text())
    tools = work / "installed/bin"
    payload = (work / "upstream").rename(work / "relocated Qleisli")
    kernel = payload / "bin/qleisli-kernel"
    wrong = work / "legacy/bin/qleisli-kernel"

    def verify_files():
        require(built["target"] == target and inventory(tools) == built["tools"], "tool substitution")
        require(inventory(payload) == {k: v["sha256"] for k, v in inputs["files"].items()}
                and file_digest(wrong) == inputs["old_checker"], "upstream substitution")

    verify_files()
    fresh = work / "first-use"
    for name in ("home", "empty", "tmp"):
        (fresh / name).mkdir(parents=True)
    clean = dict(HOME=str(fresh / "home"), TMPDIR=str(fresh / "tmp"), PATH=str(fresh / "empty"), LC_ALL="C")

    def exercise(label, argv, **extra):
        trace = evidence / f"{label}.strace"
        result = subprocess.run(["/usr/bin/strace", "-f", "-qq", "-s", "512", "-e", "trace=execve,execveat,%network",
                                 "-o", trace, *argv], cwd=fresh, env=clean | extra, timeout=300, stdout=subprocess.PIPE)
        (evidence / f"{label}.log").write_bytes(result.stdout)
        result.check_returncode()
        calls = trace.read_text(errors="replace")
        require("execve(" in calls and not re.search(r"socket\(AF_INET6?[,)]", calls), f"{label}: IP socket")
        require(not re.search(r'execve\("([^"]*/)?(cargo|rustup|lean|lake|python[0-9.]*)"', calls),
                f"{label}: build tool during first use")
        print(f"{label} passed", flush=True)
        return result.stdout.decode()

    def invoke(label, command, *args, upstream=False):
        exe = payload / "bin/qleisli" if upstream else tools / "qlirgo"
        extra = {} if upstream or command == "new" else dict(QLEISLI_KERNEL=str(kernel))
        report = json.loads(exercise(label, [exe, command, *args, "--format=json"], **extra))
        require(report["outcome"] == "ok" and report["command"] == command
                and report["format"] == exe.name + ".result", f"{label} failed")
        if not upstream and command != "new":
            tool = report["result"]["tool"]
            require(tool["version"] == tool["qleisli_version"] == VERSION
                    and tool["executable_sha256"] == "sha256:" + built["tools"]["qlirgo"], "qlirgo mismatch")
        return report["result"]

    doctor = invoke("doctor", "doctor")
    require([(row["name"], row["status"]) for row in doctor["checks"]]
            == [(name, "ready") for name in (*TOOLS[1:], "native_checker")], "incomplete doctor")
    for row in doctor["checks"][:-1]:
        require(row["tool"]["executable_sha256"] == "sha256:" + built["tools"][row["name"]], "tool mismatch")
    invoke("new", "new", "hello")
    project = fresh / "hello"
    manifest = project / "Qlirgo.toml"
    std = work / "support/stdlib"
    observations = {}
    bell = quickstart(ROOT / "README.md")[1]
    for label in ("starter", "first-qubit", "bell"):
        if label == "first-qubit":
            main = (project / "src/lib.qli").rename(project / "src/main.qli")
            main.write_text(SOURCE)
        elif label == "bell":
            (project / "src/main.qli").write_text(bell)
        before = inventory(project)
        result = invoke(label, "check", "--manifest-path", manifest)
        effective = check_bundled_std(result, VERSION, inventory(std / "src"), file_digest(std / "Qlirgo.toml"), kernel)
        native = result["native_decisions"]
        require(result["source_count"] == 1 and native["concrete_ir_roots"]["local"] == 1
                and native["requests_checked"] > 0, f"{label}: no fresh local check")
        cli = invoke(label + "-cli", "check", project / "src", upstream=True)
        require(cli["checker_paths"] == [str(kernel)] and cli["native_decisions"]["complete"]
                and cli["native_decisions"]["requests_checked"] > 0, "CLI used a different checker")
        if label != "starter":
            outcome = invoke(label + "-run", "run", project / "src", upstream=True)
            if label == "first-qubit":
                require(outcome == EXECUTION, "wrong first qubit")
                allowed = {(True,)}
            else:
                allowed = {(False, False), (True, True)}
                rows = outcome["distribution"]
                require(outcome["coefficient_paradigm"] == "R_infty" and len(rows) == 2
                        and {tuple(row["bits"]) for row in rows} == allowed
                        and all(math.isclose(row["probability"], 0.5, abs_tol=1e-12, rel_tol=0)
                                for row in rows), "wrong Bell distribution")
            sampled = invoke(label + "-sample", "sample", project / "src", "--shots=8", "--seed=0", upstream=True)
            require(sampled["seed"] == "0" and len(sampled["shots"]) == 8
                    and all(tuple(shot["bits"]) in allowed for shot in sampled["shots"]), "invalid sample")
        require(inventory(project) == before, "project changed")
        observations[label] = dict(input_id=result["input_id"], requests=native["requests_checked"],
                                   std=effective["content_id"], source=before)
    test = tools / "deps/probe"
    module = "qlirgo::qualification::tests::"
    suffix = "qualified_checker" if target == GNU else "prebuilt_pair"
    name = module + "doctor_and_nonempty_qrate_use_the_" + suffix
    result = exercise("qualification", [test, name, "--exact", "--ignored"],
                      QLIRGO_QUALIFICATION_TEST_PAIRED_PREFIX=str(payload),
                      QLIRGO_QUALIFICATION_TEST_WRONG_CHECKER=str(wrong))
    require(f"test {name} ... ok" in result and "1 passed; 0 failed; 0 ignored" in result, "native test missing")
    units = exercise("records", [test, module])
    require("8 passed; 0 failed; 2 ignored" in units, "qualification regression count")
    print(result, units)
    verify_files()
    receipt = dict(upstream=BASE, companion=PAIR, target=target, archive_sha256=ARCHIVE,
                   kernel_sha256=file_digest(kernel), network=network, checks=observations,
                   qualification=name, cli_selection="explicit QLEISLI_KERNEL", qualification_records="synthetic")
    write(evidence / "passed.json", receipt)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    mode, directory, target, *args = sys.argv[1:]
    require(target in (GNU, MUSL), "unexpected Linux target")
    work = Path(directory).resolve()
    if mode == "build":
        build(work, target)
    else:
        require(mode == "offline" and len(args) == 1, "expected offline network check")
        offline(work, target, args[0])
