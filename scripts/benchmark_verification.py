#!/usr/bin/env python3
"""Measure existing small .qli clients, with an optional single-request baseline.

Build both binaries first; this harness deliberately does not build or simulate.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from collections import Counter
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import tempfile
import time

from check_input_corpus import check_manifest, current_project

ROOT = Path(__file__).resolve().parents[1]
STREAM_RECORD = ROOT / "tests/fixtures/verification_v031/native-stream-benchmark.json.gz"
STREAM_RECORD_SHA256 = "6cf80424a97d86e5706bb5912b69df8f751a0c257b0d23ba3ec39fa22805dc9b"
CASES = [
    ("bell", "corpus/quantum_katas/bell_measure", 2),
    ("classical_branch", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/authoring_sessions/dual-v028/attempt-02", 2),
    ("grover2", "corpus/quantum_katas/grover2", 2),
    ("qft2", "corpus/qualtran/qft2", 2),
    ("qpe3", "corpus/quantum_katas/qpe3", 4),
    ("add2", "corpus/qualtran/add2", 4),
    ("qaoa_path3", "corpus/pennylane_demos/qaoa_path_layer3", 3),
    ("negative_rotation", "corpus/pennylane_demos/rotation_both_negative", 1),
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def metadata(command, cwd=ROOT):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def selected_cases(manifest):
    by_project = {case["project"]: case for case in manifest["cases"]}
    selected = []
    for name, source, qubits in CASES:
        if source.startswith("corpus/"):
            project = current_project(by_project[source.removeprefix("corpus/")], ROOT / "corpus")
        else:
            project = ROOT / source
        selected.append((name, project, qubits))
    return selected


def source_hashes(cases, manifest):
    paths = {ROOT / name for name in [
        "Cargo.toml", "Cargo.lock", "stdlib/Qlirgo.toml", "corpus/Qargo.toml",
        "corpus/manifest.json", "lean-kernel/lakefile.toml",
        "lean-kernel/lean-toolchain", "lean-kernel/lake-manifest.json",
        "scripts/benchmark_verification.py", "scripts/check_input_corpus.py",
    ]}
    paths.update(ROOT / "corpus" / name for name in manifest.get("source_migrations", []))
    for directory, suffix in [("src", "*.rs"), ("stdlib", "*.qli"),
                              ("lean-kernel", "*.lean")]:
        paths.update(path for path in (ROOT / directory).rglob(suffix)
                     if ".lake" not in path.parts)
    for _, source, _ in cases:
        paths.update(source.rglob("*.qli"))
        paths.update(source.rglob("Qargo.toml"))
    return {str(path.relative_to(ROOT)): digest(path.read_bytes())
            for path in sorted(paths)}


def summary(samples):
    values = [sample["elapsed_ns"] / 1e6 for sample in samples]
    quartiles = statistics.quantiles(values, n=4, method="inclusive")
    return dict(count=len(values), median_ms=statistics.median(values),
                min_ms=min(values), max_ms=max(values),
                p25_ms=quartiles[0], p75_ms=quartiles[2])


def staged_sources(cases, retained, directory):
    inputs = {}
    for name, source, _ in cases:
        project = directory / name
        project.mkdir()
        expected = retained["cases"][name]["inputs_sha256"]
        for filename, expected_hash in expected.items():
            path = source / filename
            if filename == "Qlirgo.toml" and not path.exists():
                data = b'schema-version = 2\n\n[qrate]\nedition = "2026"\n'
            else:
                data = path.read_bytes()
            if name == "classical_branch" and filename == "main.qli":
                data = data.replace(b"use std::quantum::init0;", b"use std::state::init0;")
                data = data.replace(b"use std::quantum::x;", b"use std::gate::x;")
                data = data.replace(b"use std::quantum::h;\n", b"")
                data = data.replace(b"use std::observe::measure_z;\n", b"")
            if digest(data) != expected_hash:
                raise ValueError(f"benchmark input differs from the recorded source: {name}/{filename}")
            (project / filename).write_bytes(data)
        inputs[name] = project
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/release/qleisli")
    parser.add_argument("--kernel", type=Path,
                        default=ROOT / "lean-kernel/.lake/build/bin/qleisli-kernel")
    parser.add_argument("--stream-baseline", nargs=2, type=Path, metavar=("BINARY", "KERNEL"),
                        help="compare the stream build with the specified pre-stream CLI and checker")
    parser.add_argument("--warmups", type=int, default=3)
    parser.add_argument("--repeats", type=int, default=20)
    parser.add_argument("--record", type=Path, required=True)
    args = parser.parse_args()
    if args.repeats < 4 or args.warmups < 1:
        parser.error("use at least four measured repetitions and one warmup")
    binary, kernel = args.binary.resolve(), args.kernel.resolve()
    stored = gzip.decompress(STREAM_RECORD.read_bytes())
    if digest(stored) != STREAM_RECORD_SHA256:
        raise ValueError("the retained stream benchmark bytes differ")
    reference = json.loads(stored)
    retained = None
    if args.stream_baseline:
        retained = reference
        baseline_binary, baseline_kernel = (path.resolve() for path in args.stream_baseline)
        routes = {"baseline": (baseline_binary, baseline_kernel, True), "stream": (binary, kernel, True)}
        counted_routes = list(routes)
    else:
        routes = {"environment": (binary, kernel, False), "explicit": (binary, kernel, True)}
        counted_routes = ["explicit"]
    first_route, second_route = routes
    binaries = {str(p): digest(p.read_bytes()) for command, checker, _ in routes.values()
                for p in (command, checker)}
    manifest = check_manifest(ROOT / "corpus")
    cases = selected_cases(manifest)
    sources = source_hashes(cases, manifest)
    record = dict(
        status="running", started_utc=datetime.datetime.now(datetime.UTC).isoformat(),
        scope=("Small finite CLI clients with independently checked single and streamed requests"
               if retained else "Small finite CLI clients; both selections use the same native verifier"),
        environment=dict(platform=platform.platform(), machine=platform.machine(),
                         logical_cpus=os.cpu_count(), python=platform.python_version(),
                         rustc=metadata(["rustc", "--version"]),
                         cargo=metadata(["cargo", "--version"]),
                         lean=metadata(["lake", "env", "lean", "--version"], ROOT / "lean-kernel")),
        git_head=metadata(["git", "rev-parse", "HEAD"]),
        git_diff_sha256=digest(subprocess.check_output(["git", "diff", "--binary"], cwd=ROOT)),
        source_sha256=sources, binary_sha256=binaries,
        method=dict(warmups=args.warmups, repeats=args.repeats, case_order_seed=2903,
                    clock="time.perf_counter_ns", sequential=True,
                    route_order="alternates each repetition and case",
                    included="process launch, source loading/checking, transport, JSON output; emit-ir also writes and syncs a fresh file",
                    excluded="binary builds, warmups, output equality assertions, untimed invocation counter",
                    cache="warm OS caches; fresh CLI and kernel processes for each command",
                    controls="no concurrent jobs launched by the harness; no CPU pinning or control over external system load"),
        commands=dict(emit_ir=[str(binary), "emit-ir", "{source}", "--output={fresh_path}", "--format=json"],
                      verify_ir=[str(binary), "verify-ir", "{identical_artifact}", "--edition=2026", "--format=json"],
                      explicit_extra=[f"--lean-kernel={kernel}"],
                      route_selection={name: [str(cli), str(checker), explicit]
                                       for name, (cli, checker, explicit) in routes.items()},
                      cwd=str(ROOT)),
        cases=[],
    )
    try:
        with tempfile.TemporaryDirectory(prefix="qleisli-verification-benchmark-") as tmp:
            tmp = Path(tmp)
            inputs = staged_sources(cases, reference, tmp)
            input_hashes = {name: {p.name: digest(p.read_bytes()) for p in source.glob("*") if p.is_file()}
                            for name, source in inputs.items()}
            serial = 0
            artifacts = {}
            by_name = {}
            for name, source, qubits in cases:
                row = dict(name=name, source=source.relative_to(ROOT).as_posix(), qubits=qubits,
                           input_sha256=input_hashes[name],
                           samples={action: {route: [] for route in routes}
                                    for action in ["emit-ir", "verify-ir"]})
                record["cases"].append(row)
                by_name[name] = row

            def run(action, name, route, wrapper=None):
                nonlocal serial
                serial += 1
                row = by_name[name]
                cli, checker, explicit = routes[route]
                selected_kernel = wrapper if wrapper else checker
                output = tmp / f"output-{serial}.qirf"
                if action == "emit-ir":
                    command = [cli, action, inputs[name], f"--output={output}", "--format=json"]
                else:
                    command = [cli, action, artifacts[name], "--edition=2026", "--format=json"]
                if explicit:
                    command.append(f"--lean-kernel={selected_kernel}")
                trace = retained is not None and wrapper is not None
                started = time.perf_counter_ns()
                result = subprocess.run(list(map(str, command)), cwd=ROOT,
                                        env=os.environ | {"QLEISLI_KERNEL": str(selected_kernel),
                                                          "QLEISLI_VERIFICATION_TRACE": "1" if trace else "0"},
                                        capture_output=True, timeout=90)
                elapsed = time.perf_counter_ns() - started
                if result.returncode != 0 or (not trace and result.stderr):
                    raise RuntimeError((command, result.returncode, result.stdout, result.stderr))
                response = json.loads(result.stdout)
                expected_result = dict(
                    checker_path=str(selected_kernel.resolve()),
                    checker_identity="unpinned", request_checked=False,
                    ordinary_result_checked=False,
                    runtime_result_checked=False,
                    source_preservation_verified=False,
                    coefficient_paradigm="R_infty",
                )
                if action == "emit-ir":
                    expected_result["path"] = str(output)
                if response != dict(format="qleisli.result", version=1, command=action,
                                    outcome="ok", diagnostics=[], result=expected_result):
                    raise RuntimeError(response)
                if action == "emit-ir":
                    data = output.read_bytes()
                    if name not in artifacts:
                        artifacts[name] = tmp / f"{name}.qirf"
                        artifacts[name].write_bytes(data)
                        row["artifact_sha256"] = digest(data)
                        row["artifact_bytes"] = len(data)
                        if retained and row["artifact_sha256"] != retained["cases"][name]["artifact_sha256"]:
                            raise ValueError(f"emitted QIRF differs from the retained artifact: {name}")
                    if data != artifacts[name].read_bytes():
                        raise RuntimeError(f"emitted artifact changed: {name}/{route}")
                    output.unlink()
                if trace:
                    observed = json.loads(result.stderr)
                    if not observed["success"] or observed["omitted"] or observed["route"] != action:
                        raise ValueError(f"incomplete verification trace: {name}/{action}/{route}")
                    return observed["requests"]
                return elapsed

            rng = random.Random(2903)
            for action in ["emit-ir", "verify-ir"]:
                for iteration in range(-args.warmups, args.repeats):
                    names = list(by_name)
                    rng.shuffle(names)
                    for index, name in enumerate(names):
                        order = (first_route, second_route) if (iteration + index) % 2 else (second_route, first_route)
                        for position, route in enumerate(order):
                            elapsed = run(action, name, route)
                            if iteration >= 0:
                                by_name[name]["samples"][action][route].append(
                                    dict(iteration=iteration, pair_position=position, elapsed_ns=elapsed))
                    if iteration in [-1, args.repeats - 1]:
                        print(f"{action}: {'warmups' if iteration == -1 else 'measurements'} complete", flush=True)

            # A separate transparent wrapper counts real native launches. Its
            # extra shell/file cost is never included in the timing samples.
            counter = tmp / "native-calls.txt"
            wrapper = tmp / "count-kernel"
            for name, row in by_name.items():
                row["native_launches"] = {}
                row["summary"] = {}
                if retained:
                    row["requests_ordered_sha256"] = {}
                for action in ["emit-ir", "verify-ir"]:
                    launches, traces, counts = {}, {}, {}
                    for route in counted_routes:
                        _, checker, _ = routes[route]
                        wrapper.write_text("#!/bin/sh\n" +
                                           f"printf '%s\\n' \"$1\" >> {shlex.quote(str(counter))}\n" +
                                           f"exec {shlex.quote(str(checker))} \"$@\"\n")
                        wrapper.chmod(0o700)
                        counter.write_text("")
                        traces[route] = run(action, name, route, wrapper)
                        counts[route] = dict(Counter(counter.read_text().splitlines()))
                        launches[route] = sum(counts[route].values())
                    if retained:
                        expected = retained["cases"][name]["untimed"][action]
                        digests = [request["request_sha256"] for request in traces["stream"]]
                        if traces["baseline"] != traces["stream"] or digests != expected["requests_ordered_sha256"]:
                            raise ValueError(f"ordered native checks differ: {name}/{action}")
                        if counts != expected["launches"]:
                            raise ValueError(f"native launch count differs: {name}/{action}: {counts}")
                        row["requests_ordered_sha256"][action] = digests
                        row["native_launches"][action] = launches
                    else:
                        row["native_launches"][action] = launches["explicit"]
                    stats = {route: summary(row["samples"][action][route]) for route in routes}
                    stats[f"{second_route}_over_{first_route}"] = stats[second_route]["median_ms"] / stats[first_route]["median_ms"]
                    row["summary"][action] = stats
                row["all_emissions_byte_identical"] = True
            if source_hashes(cases, manifest) != sources or any(digest(Path(p).read_bytes()) != h for p, h in binaries.items()):
                raise RuntimeError("sources or binaries changed during measurement")
            record["status"] = "passed"
    except BaseException as error:
        record["status"] = "failed"
        record["error"] = repr(error)
        raise
    finally:
        record["finished_utc"] = datetime.datetime.now(datetime.UTC).isoformat()
        args.record.parent.mkdir(parents=True, exist_ok=True)
        args.record.write_text(json.dumps(record, indent=2) + "\n")
    for row in record["cases"]:
        stats = row["summary"]["emit-ir"]
        print(f"{row['name']}: {first_route} {stats[first_route]['median_ms']:.2f} ms, "
              f"{second_route} {stats[second_route]['median_ms']:.2f} ms; "
              f"{row['native_launches']['emit-ir']} native launches")


if __name__ == "__main__":
    main()
