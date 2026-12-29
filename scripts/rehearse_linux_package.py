#!/usr/bin/env python3
"""Assemble and rehearse a trusted paired Linux x86_64 release payload locally.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from dataclasses import asdict
import gzip
import io
import json
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import tarfile
import tempfile
import tomllib

import rust_notices
from audit_linux_native import TARGET, audit, file_record, inventory, read_policy, sha256
from audit_linux_runtime import RuntimeAudit, add_network_arguments, network_snapshot
from check_distribution import DistributionError, File, clean_candidate, digest, extract_checked, read_archive, require
from check_ratification_packet import PacketError, json_object, read_file
from check_v031_first_use import EXECUTION, PROJECT, SOURCE
from check_v032_wide_package import WIDE_VERSIONS, check as check_wide_phase
from maintain_release import PRODUCT_VERSION
from native_packet import parse_reply, verification_projection, verification_request

ROOT = Path(__file__).resolve().parents[1]
CLI = "bin/qleisli"
KERNEL = "bin/qleisli-kernel"
STD_MANIFEST = "stdlib/Qlirgo.toml"
REQUEST = "tests/fixtures/source_evidence_v031/main.qlr"
FIRST_USE_OPERATIONS = ("check", "run", "sample", "bell-check", "bell-run", "bell-sample")
LICENSES = ("share/licenses/Lean/LICENSE", "share/licenses/GMP/COPYINGv2",
            "share/licenses/GMP/COPYINGv3", "share/licenses/GMP/COPYING.LESSERv3")


def capture_payload(source, payload, cli_digest, kernel_digest):
    records, _ = inventory(payload)
    required = {CLI, KERNEL, rust_notices.PAYLOAD, *LICENSES, "share/licenses/Qleisli/LICENSE", "share/licenses/Qleisli/NOTICE"}
    require(required <= records.keys(), f"missing paired payload files: {sorted(required - records.keys())}")
    require(records[CLI]["sha256"] == cli_digest and records[KERNEL]["sha256"] == kernel_digest,
            "executable bytes differ from the trusted build inputs")
    files = {}
    for name, record in records.items():
        data = read_file(payload, name)
        require(len(data) == record["size"] and digest(data) == record["sha256"],
                f"payload changed during capture: {name}")
        files[name] = File(data, record["mode"])
    require(all(files[name].data for name in LICENSES), "empty Lean or GMP license text")
    notices = files[rust_notices.PAYLOAD]
    require(notices.mode == 0o644 and rust_notices.matches(source, notices.data),
            "Rust dependency notices differ from the locked source or have an invalid mode")
    for name in ("LICENSE", "NOTICE"):
        require(files[f"share/licenses/Qleisli/{name}"].data == read_file(source, name),
                f"Qleisli {name} differs from the recorded source")
    return files


def write_archive(path, prefix, files):
    with path.open("xb") as stream, gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as packed:
        with tarfile.open(fileobj=packed, mode="w") as archive:
            for name, item in sorted(files.items()):
                member = tarfile.TarInfo(f"{prefix}/{name}")
                member.mode = item.mode
                member.size = len(item.data)
                archive.addfile(member, io.BytesIO(item.data))


def probe_kernel(checker, version, captured_request, execute):
    require(len(captured_request) >= 16 and captured_request[:4] == b"QLR1", "missing retained QLR1 probe")
    budget, version_length, mode_length = struct.unpack_from("<3I", captured_request, 4)
    mode_start = 16 + version_length
    body_start = mode_start + mode_length
    mode = "--qirf-native"
    require(budget == 20_000_000 and body_start < len(captured_request)
            and captured_request[mode_start:body_start] == mode.encode("ascii"),
            "incompatible retained caller fixture")
    packet = verification_request(version, mode, captured_request[body_start:])
    result = execute("kernel", [checker, "--verify-request"], input=packet)
    reply = verification_projection(result.stdout, packet)
    parsed = parse_reply(reply, edition="2026", product=version, mode=mode, scope="caller")
    require(result.returncode == 0 and not result.stderr and parsed.claim == "accepted",
            f"kernel did not accept the caller fixture for Qleisli {version}")
    return asdict(parsed.context)


def first_use(payload, work, version, captured_request, runner, *, source=ROOT):
    for name in ("home", "tmp", "project/src", "alternate"):
        (work / name).mkdir(parents=True)
    project = work / "project"
    (project / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
    (project / "src" / "main.qli").write_text(SOURCE, encoding="utf-8")
    before = inventory(project)
    env = {"HOME": str(work / "home"), "XDG_CONFIG_HOME": str(work / "home" / ".config"),
           "TMPDIR": str(work / "tmp"), "PATH": str(payload / "bin"), "LC_ALL": "C"}
    def execute(scenario, command, *, environment=env, **options):
        return runner(scenario, command, cwd=work, env=environment, capture_output=True, timeout=90, **options)

    checker = payload / KERNEL
    context = probe_kernel(checker, version, captured_request, execute)

    def invoke(operation, target, *flags, scenario=None, environment=env):
        process = execute(scenario or operation, [payload / CLI, operation, target, "--format=json", *flags],
                          environment=environment)
        report = json_object(process.stdout, f"packaged Qleisli {operation}")
        require(report.get("format") == "qleisli.result" and type(report.get("version")) is int
                and report["version"] == 1 and report.get("command") == operation,
                f"unexpected {operation} response from the packaged CLI")
        return process.returncode, report

    def exercise(target, label, outcomes):
        def result(operation, *flags):
            status, report = invoke(operation, target, *flags, scenario=label + operation)
            require(status == 0 and report.get("outcome") == "ok" and type(report.get("result")) is dict,
                    f"{label}{operation} failed from the extracted package")
            return report["result"]

        checked = result("check")
        native = checked["native_decisions"]
        require(checked["checker_paths"] == [str(checker)] and native["complete"] is True
                and type(native["requests_checked"]) is int and native["requests_checked"] > 0,
                f"{label}check must complete nonempty native work with the packaged checker")
        run = result("run")
        if label == "bell-":
            rows = run["distribution"]
            require(run.get("coefficient_paradigm") == "R_infty" and len(rows) == 2
                    and {tuple(row["bits"]) for row in rows} == outcomes
                    and all(math.isclose(row["probability"], 0.5, rel_tol=0, abs_tol=1e-12) for row in rows),
                    "Bell run did not give the two correlated outcomes with equal probability")
        else:
            require(run == EXECUTION, "first-qubit run did not give the expected bit with default coefficients")
        observation = dict(native_requests=native["requests_checked"], observation=run)
        if version in WIDE_VERSIONS:
            sample = result("sample", "--shots=4", "--seed=7")
            require(sample.get("coefficient_paradigm") == "R_infty" and sample.get("seed") == "7"
                    and len(sample["shots"]) == 4
                    and all(tuple(shot["bits"]) in outcomes for shot in sample["shots"]),
                    f"unexpected {label}sample observations")
            observation["sample"] = sample
        return observation

    observations = exercise(project / "src", "", {(True,)})
    if version in WIDE_VERSIONS:
        bell = work / "bell"
        bell.mkdir()
        for name in ("Qlirgo.toml", "main.qli", "bell.qli"):
            (bell / name).write_bytes(read_file(source, f"examples/bell/{name}"))
        bell_before = inventory(bell)
        observations["bell"] = exercise(bell, "bell-", {(False, False), (True, True)})
        require(inventory(bell) == bell_before, "first use changed the Bell project")

    alternate = work / "alternate" / checker.name
    checker.rename(alternate)
    try:
        ambient = env | {"PATH": str(alternate.parent), "QLEISLI_KERNEL": str(alternate)}
        status, refusal = invoke("check", project / "src", scenario="missing-kernel", environment=ambient)
        require(status == 1 and refusal.get("outcome") == "error"
                and any("reinstall the matching package" in row.get("message", "")
                        for row in refusal["diagnostics"]),
                "missing packaged checker must refuse the ambient executable and explain the repair")
    finally:
        alternate.rename(checker)
    require(inventory(project) == before, "first use changed the project sources")
    return dict(kernel_context=context, missing_checker_refused=True, **observations)


def source_metadata(source):
    candidate = clean_candidate(source)
    version = tomllib.loads(read_file(source, "Cargo.toml").decode())["package"]["version"]
    require(type(version) is str and re.fullmatch(PRODUCT_VERSION, version), "invalid Qleisli product version")
    std_manifest = read_file(source, STD_MANIFEST)
    require(tomllib.loads(std_manifest.decode())["qrate"]["version"] == version,
            "bundled std manifest version differs from the Qleisli source")
    return dict(source=candidate, product_version=version, std_source_manifest_sha256=digest(std_manifest))


def audit_extracted_package(expanded, work, version, captured_request, raw_policy, baseline_digest, online_netns,
                            *, source=ROOT, wide_phase=False):
    native = audit(expanded, raw_policy, baseline_digest)
    reviewed_policy = read_policy(raw_policy, baseline_digest)
    runtime = RuntimeAudit(expanded, native, reviewed_policy, work, online_netns)
    observations = first_use(expanded, work / "first-use", version, captured_request, runtime, source=source)
    wide_result = {}
    if version in WIDE_VERSIONS or wide_phase:
        def run_wide(command, **options):
            return runtime(f"wide-phase-{len(runtime.operations):02d}", command, **options)

        wide_result["wide_phase"] = check_wide_phase(expanded, native["files"][CLI]["sha256"],
                                                   native["files"][KERNEL]["sha256"], version=version, runner=run_wide)
    runtime_report = runtime.report()
    checker_launch = dict(path=KERNEL, sha256=native["files"][KERNEL]["sha256"], location="payload")
    required = FIRST_USE_OPERATIONS if version in WIDE_VERSIONS else ("check",)
    for operation in required:
        require(checker_launch in runtime_report["operations"][operation]["executed"],
                f"observed {operation} must launch the packaged checker")
    require(inventory(expanded)[0] == native["files"], "first use changed the extracted package")
    runtime_key = "online_runtime" if online_netns is None else "offline_runtime"
    return {"native": native, "first_use": observations, runtime_key: runtime_report, **wide_result}


def development_digests(raw, commit):
    """Bind a hosted rehearsal to its preceding build, independently of the staged files."""
    pair = json_object(raw, "Linux paired native build")
    require(pair.get("format") == "qleisli.paired-native-build"
            and type(pair.get("version")) is int and pair["version"] == 1
            and pair.get("target") == TARGET and pair.get("source_commit") == commit
            and all(type(pair.get(key)) is dict and sha256(pair[key].get("sha256")) for key in ("cli", "checker")),
            "expected a paired Linux build receipt for this commit")
    return pair["cli"]["sha256"], pair["checker"]["sha256"]


def rehearse(source, payload, output_directory, raw_policy, baseline_digest, cli_digest, kernel_digest,
             *, online_netns, wide_phase=False, development_pair=None):
    network_snapshot(online_netns)
    source = source.resolve(strict=True)
    require(not payload.is_symlink(), "payload root must not be a symlink")
    payload = payload.resolve(strict=True)
    output_directory = output_directory.resolve(strict=True)
    require(output_directory.is_dir() and not output_directory.is_relative_to(source)
            and not output_directory.is_relative_to(payload), "output must be outside the source and staged payload")
    metadata = source_metadata(source)
    if development_pair is not None:
        require(online_netns is not None and baseline_digest is None and cli_digest is None and kernel_digest is None,
                "development rehearsal requires offline isolation and its own build and runner inputs")
        cli_digest, kernel_digest = development_digests(development_pair, metadata["source"]["commit"])
        # The policy describes this runner. Its digest is an observation only.
        baseline_digest = digest(raw_policy)
        metadata["development_pair_sha256"] = digest(development_pair)
        label = "qleisli.linux-development-package-rehearsal"
    else:
        require(all(sha256(value) for value in (baseline_digest, cli_digest, kernel_digest)),
                "supply the trusted policy, CLI and checker SHA-256 inputs")
        label = "qleisli.linux-online-package-rehearsal" if online_netns is None else "qleisli.linux-package-rehearsal"
    version = metadata["product_version"]
    captured_request = read_file(source, REQUEST)
    files = capture_payload(source, payload, cli_digest, kernel_digest)
    prefix = f"qleisli-{version}-{TARGET}"
    output = output_directory / f"{prefix}.tar.gz"
    require(not os.path.lexists(output), f"output already exists: {output}")
    with tempfile.TemporaryDirectory(prefix=".qleisli-linux-", dir=output_directory) as temporary:
        root = Path(temporary)
        compressed = root / output.name
        write_archive(compressed, prefix, files)
        archive_record, _ = file_record(compressed)
        expanded = root / prefix
        extract_checked(read_archive(compressed, prefix, expected=files), expanded)
        observations = audit_extracted_package(expanded, root, version, captured_request, raw_policy,
                                               baseline_digest, online_netns, source=source, wide_phase=wide_phase)
        require(file_record(compressed)[0] == archive_record, "rehearsal changed the archive")
        require(clean_candidate(source) == metadata["source"], "source changed during package rehearsal")
        os.link(compressed, output)
    return dict(format=label, version=1, target=TARGET, **metadata,
                archive=dict(name=output.name, sha256=archive_record["sha256"], size=archive_record["size"]),
                **observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=ROOT)
    parser.add_argument("--payload", required=True, type=Path)
    parser.add_argument("--output-directory", required=True, type=Path)
    parser.add_argument("--policy", required=True, type=Path)
    parser.add_argument("--policy-sha256")
    parser.add_argument("--cli-sha256")
    parser.add_argument("--checker-sha256")
    parser.add_argument("--development-pair", type=Path,
                        help="use this paired build receipt with the runner policy for development only")
    add_network_arguments(parser)
    parser.add_argument("--wide-phase", action="store_true", help="run wide-phase probes (automatic for supported wide-phase versions)")
    args = parser.parse_args()
    try:
        report = rehearse(args.source_root, args.payload, args.output_directory, args.policy.read_bytes(),
                          args.policy_sha256, args.cli_sha256, args.checker_sha256, online_netns=args.online_netns,
                          wide_phase=args.wide_phase,
                          development_pair=args.development_pair.read_bytes() if args.development_pair else None)
    except (DistributionError, PacketError, OSError, ValueError, KeyError, tarfile.TarError,
            subprocess.SubprocessError) as error:
        parser.exit(1, f"Linux package rehearsal failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
