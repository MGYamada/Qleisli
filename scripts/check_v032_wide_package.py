#!/usr/bin/env python3
"""Check selected phase execution and canonical wire admission in a paired wide-phase payload.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import argparse
from dataclasses import asdict
from functools import partial
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import stat
import struct
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import PROJECT, SOURCE as FIRST_QUBIT
from native_packet import envelope, parse_reply, verification_projection, verification_request
from stage_qlirgo_support import PAIRED_VERSIONS

VERSION = "0.3.2"
WIDE_VERSIONS = (VERSION, *PAIRED_VERSIONS)
LEGACY_VERSION = "0.3.1"
EDITION = "2026"
COEFFICIENT_MODE = "--coefficient-check"
LEGACY_WIRES = Path(__file__).resolve().parents[1] / "tests/fixtures/rinf_scalar"
SOURCE = """unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1, 66](q) }
unitary fn turn_back(q: Q<Bit>) -> Q<Bit> { adjoint(turn)(q) }
pub unitary fn undo(q: Q<Bit>) -> Q<Bit> {
    turn_back(ctrl q);
    q
}
"""
REFLECTED = b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"


def phase_request(numerator=1, exponent=66, inverse=1, proposal=REFLECTED, *, budget=20_000_000, product=VERSION):
    original = struct.pack("<BBII", 3, inverse, numerator, exponent) + proposal
    return verification_request(product, COEFFICIENT_MODE, envelope(EDITION, original), budget=budget)


def membership_request(wire, product=VERSION, *, tag=1):
    return verification_request(product, COEFFICIENT_MODE, envelope(EDITION, bytes([tag]) + wire))


def executable_hashes(payload):
    binaries = payload / "bin"
    require(stat.S_ISDIR(binaries.lstat().st_mode), "expected the installed bin directory")
    verified = {}
    for name in ("qleisli", "qleisli-kernel"):
        executable = binaries / name
        mode = executable.lstat().st_mode
        require(stat.S_ISREG(mode) and bool(mode & 0o111), f"expected installed executable bin/{name}")
        verified[name] = file_digest(executable)
    return verified


def inverse_options(source):
    return ["--entry=main::undo", f"--module=main={source}", "--ir-profile=hierarchy",
            "--paradigm=R_infty", "--format=json"]


def selected_inverse(cli, kernel, work, execute, *, version=VERSION):
    project = work / "project"
    (project / "src").mkdir(parents=True)
    manifest = project / "Qlirgo.toml"
    manifest.write_text(PROJECT, encoding="utf-8")
    source = project / "src/main.qli"
    source.write_text(SOURCE, encoding="utf-8")
    before = (file_digest(manifest), file_digest(source))
    options = inverse_options(source)
    results = {}
    for action, arguments in (("check", []), ("run", ["--basis=1"])):
        trace = action == "run"
        process = execute([cli, action, *options, *arguments], trace=trace)
        report = json_object(process.stdout, f"packaged selected {action}")
        require(process.returncode == 0 and (trace or not process.stderr)
                and report.get("format") == "qleisli.result" and type(report.get("version")) is int
                and report["version"] == 1 and report.get("command") == action
                and report.get("outcome") == "ok" and report.get("diagnostics") == [],
                f"packaged selected inverse {action} failed: {report}")
        result = report.get("result")
        require(isinstance(result, dict) and result.get("entry") == "main::undo"
                and result.get("ir_profile") == "hierarchy"
                and result.get("coefficient_paradigm") == "R_infty"
                and result.get("native_check_scope") == "selected-specialization"
                and result.get("execution_authority") == "checked-produced-ir",
                f"unexpected packaged selected {action} context")
        verification = result.get("verification")
        require(isinstance(verification, dict) and verification.get("source_control_checked") is True,
                f"packaged selected {action} requires native wide control verification")
        results[action] = result
        if trace:
            runtime_trace = json_object(process.stderr, "packaged exact phase verification trace")
            phase_identity = hashlib.sha256(phase_request(product=version)).hexdigest()
            require(runtime_trace.get("format") == "qleisli.verification-trace"
                    and runtime_trace.get("product") == version and runtime_trace.get("success") is True
                    and runtime_trace.get("omitted") == 0,
                    "packaged phase trace has the wrong product, status or coverage")
            checked = [entry for entry in runtime_trace["requests"]
                       if entry.get("request_sha256") == phase_identity
                       and entry.get("obligation") == COEFFICIENT_MODE
                       and entry.get("edition") == int(EDITION) and entry.get("scope") == "inspection"
                       and entry.get("decision") == "coefficient-checked" and entry.get("diagnostic") is None]
            require(len(checked) == 1, "packaged run did not check the exact Rust adjoint in the paired Lean checker")
    checked = results["check"]
    require(checked.get("checker_path") == str(kernel) and checked.get("request_checked") is True,
            "selected inverse did not check through the packaged native executable")
    amplitudes = results["run"].get("amplitudes")
    require(isinstance(amplitudes, list) and len(amplitudes) == 2 and amplitudes[0] == [0, 0]
            and isinstance(amplitudes[1], list) and len(amplitudes[1]) == 2
            and all(type(value) in (int, float) for value in amplitudes[1]),
            "unexpected amplitude shape for the packaged one-bit inverse")
    angle = math.tau / 2**66
    require(math.isclose(amplitudes[1][0], math.cos(angle), rel_tol=0.0, abs_tol=1e-14)
            and math.isclose(amplitudes[1][1], -math.sin(angle), rel_tol=1e-12),
            "packaged inverse amplitude differs from the independent phase value")
    require((file_digest(manifest), file_digest(source)) == before, "phase probe changed its input")
    return dict(source_sha256=before[1], manifest_sha256=before[0],
                scope=checked["native_check_scope"], source_control_checked=True, amplitudes=amplitudes,
                checked_phase_request_sha256=phase_identity)


def project_probe(cli, kernel, work, execute):
    project = work / "stream-project"
    (project / "src").mkdir(parents=True)
    (project / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
    (project / "src/main.qli").write_text(FIRST_QUBIT, encoding="utf-8")
    process = execute([cli, "check", project, "--format=json"])
    report = json_object(process.stdout, "packaged project check")
    require(process.returncode == 0 and not process.stderr
            and report.get("format") == "qleisli.result" and type(report.get("version")) is int
            and report["version"] == 1 and report.get("command") == "check" and report.get("outcome") == "ok"
            and report.get("diagnostics") == [], "packaged project did not pass compilation")
    result = report.get("result")
    require(isinstance(result, dict) and result.get("checker_paths") == [str(kernel)],
            "project compilation did not use the paired checker")
    native = result.get("native_decisions")
    require(isinstance(native, dict) and native.get("complete") is True
            and type(native.get("requests_checked")) is int and native["requests_checked"] > 0,
            "project compilation did not complete its native requests")
    return native


def coefficient_probes(kernel, execute, *, version=VERSION):
    reflected = f"{2**65 - 1} 66 -1 0"
    beyond_word = f"{2**130 + 1} 136 -1 0"
    cases = [
        ("legacy-eighth", 0, "1 3 1 0", 0, "coefficient-checked", ("R_3", "membership")),
        ("forward", 1, "1 66 1 0", 0, "coefficient-checked", ("R_infty", "membership")),
        ("noncanonical", 1, "01 66 1 0", 1, "error", ("format",)),
        ("exponent-capacity", 1, "1 1000001 1 0", 1, "error", ("limit",)),
        ("last-canonical-word", 1, f"{2**64 - 1} 66 1 0", 0, "coefficient-checked", ("R_infty", "membership")),
        ("first-canonical-wide", 1, f"{2**64 + 1} 66 1 0", 0, "coefficient-checked", ("R_infty", "membership")),
        ("reflected-65-bit", 1, reflected, 0, "coefficient-checked", ("R_infty", "membership")),
        ("signed-131-bit", 1, beyond_word, 0, "coefficient-checked", ("R_infty", "membership")),
        ("word-outside-r3", 0, "1 66 1 0", 1, "error", ("coefficient_domain",)),
        ("reflected-r3-word-limit", 0, reflected, 1, "error", ("limit",)),
    ]
    results = {}
    failures = []
    for name, tag, row, status, claim, result in cases:
        wire = f"rinfty-sparse-v1\n1\n{row}\n".encode("ascii")
        packet = membership_request(wire, product=version, tag=tag)
        process = execute([kernel, "--verify-request"], input=packet)
        try:
            reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                                product=version, mode=COEFFICIENT_MODE, scope="inspection")
        except ValueError as error:
            failures.append(f"{name}: {error}")
            continue
        if process.stderr:
            failures.append(f"{name}: checker wrote to stderr")
        elif (process.returncode, reply.claim, reply.payload) != (status, claim, result):
            failures.append(f"{name}: exit {process.returncode}, {reply.claim} {reply.payload}"
                            f" (expected exit {status}, {claim} {result})")
        else:
            results[name] = dict(request_sha256=hashlib.sha256(packet).hexdigest(), response=asdict(reply))
    require(not failures, "packaged coefficient probes failed\n" + "\n".join(failures))
    return results


def phase_probes(kernel, execute, *, version=VERSION):
    request = partial(phase_request, product=version)
    cases = (
        ("exact-adjoint", request(), None),
        ("changed-numerator", request(numerator=3), "format"),
        ("changed-direction", request(inverse=0), "format"),
        ("changed-result", request(proposal=REFLECTED.replace(b"-1 0", b"1 0")), "format"),
        ("malformed-direction", request(inverse=2), "format"),
        ("phase-work-capacity", request(budget=1), "limit"),
    )
    results = {}
    requests = []
    responses = []
    for name, packet, expected_error in cases:
        process = execute([kernel, "--verify-request"], input=packet)
        reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                            product=version, mode=COEFFICIENT_MODE, scope="inspection")
        require(not process.stderr and process.returncode == int(expected_error is not None)
                and reply.error == expected_error
                and (expected_error is not None or reply.payload == ("R_infty", "phase-computation")),
                f"packaged exact phase probe {name} returned {reply}")
        results[name] = dict(request_sha256=hashlib.sha256(packet).hexdigest(), response=asdict(reply))
        requests.append(struct.pack("<I", len(packet)) + packet)
        responses.append(struct.pack("<BI", process.returncode, len(process.stdout)) + process.stdout)

    # Repeat the accepted frame after errors to exercise fresh work and request identity.
    stream_input = b"".join([*requests, requests[0]])
    stream_output = b"".join([*responses, responses[0]])
    stream_command = [kernel, "--verify-request-stream"]
    streamed = execute(stream_command, input=stream_input)
    require((streamed.returncode, streamed.stdout, streamed.stderr) == (0, stream_output, b""),
            "packaged stream changed the decision, request binding or order for an exact phase frame")
    truncated = execute(stream_command, input=stream_input + requests[0][:-1])
    require((truncated.returncode, truncated.stdout, truncated.stderr) == (2, stream_output, b""),
            "packaged stream produced a decision for a truncated request")
    stream = dict(frames=len(cases) + 1, reply_sha256=hashlib.sha256(stream_output).hexdigest(),
                  truncated_frame_refused=True)
    return results, stream


def compatibility_reply(kernel, packet, product, expected, execute):
    process = execute([kernel, "--verify-request"], input=packet)
    reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                        product=product, mode=COEFFICIENT_MODE, scope="inspection")
    refusal = len(expected) == 1
    require(not process.stderr and process.returncode == int(refusal)
            and reply.claim == ("error" if refusal else "coefficient-checked")
            and reply.payload == expected,
            f"{kernel}: expected {expected} for {product}, got exit {process.returncode} and {reply}")
    return dict(request_sha256=hashlib.sha256(packet).hexdigest(), response=asdict(reply))


def mixed_checker_refusals(payload, legacy, work, execute, *, version=VERSION):
    mixed = work / "mixed"
    shutil.copytree(payload, mixed, symlinks=True)
    cli = mixed / "bin/qleisli"
    shutil.copy2(legacy, mixed / "bin/qleisli-kernel")
    fallback = payload / "bin"
    source = work / "project/src/main.qli"
    refusals = {}
    for action, flags in (("check", []), ("run", ["--basis=1"])):
        process = execute([cli, action, *inverse_options(source), *flags], trace=True,
                          overrides={"PATH": str(fallback), "QLEISLI_KERNEL": str(fallback / "qleisli-kernel")})
        report = json_object(process.stdout, f"mixed checker {action}")
        diagnostics = report.get("diagnostics")
        require(process.returncode == 1 and report.get("format") == "qleisli.result"
                and type(report.get("version")) is int and report["version"] == 1
                and report.get("command") == action and report.get("outcome") == "error"
                and "result" in report and report["result"] is None
                and isinstance(diagnostics, list) and len(diagnostics) == 1,
                f"mixed checker did not return the expected {action} refusal")
        diagnostic = diagnostics[0]
        message = diagnostic.get("message") if isinstance(diagnostic, dict) else None
        require(isinstance(message, str) and diagnostic.get("code") == "kernel"
                and "cannot use the bundled Lean checker" in message and "reinstall the matching package" in message
                and ("file length differs from the packaged checker" in message
                     or "SHA-256 differs from the packaged checker" in message),
                f"mixed checker {action} did not report the packaged checker identity mismatch")
        trace = json_object(process.stderr, f"mixed checker {action} trace")
        require(trace.get("format") == "qleisli.verification-trace"
                and type(trace.get("version")) is int and trace["version"] == 1
                and trace.get("product") == version and trace.get("success") is False
                and trace.get("requests") == [] and trace.get("omitted") == 0,
                f"mixed checker {action} did not fail before native verification")
        refusals[action] = dict(code="kernel", message=message, native_requests=0)
    return refusals


def compatibility_probes(payload, kernel, legacy, work, execute, *, version=VERSION):
    wires = {path.name: path.read_bytes() for path in sorted(LEGACY_WIRES.glob("*.wire"))}
    require(wires, "historical scalar corpus is empty")
    readers = {}
    for product, reader in ((LEGACY_VERSION, legacy), (version, kernel)):
        retained = {}
        for name, wire in wires.items():
            admission = compatibility_reply(reader, membership_request(wire, product), product,
                                            ("R_infty", "membership"), execute)
            retained[name] = dict(wire_sha256=hashlib.sha256(wire).hexdigest(), **admission)
        outside_r3 = membership_request(b"rinfty-sparse-v1\n1\n1 4 1 0\n", product, tag=0)
        r3_refusal = compatibility_reply(reader, outside_r3, product, ("coefficient_domain",), execute)
        other = version if product == LEGACY_VERSION else LEGACY_VERSION
        wrong_version = compatibility_reply(reader, phase_request(product=other), other, ("version",), execute)
        expected_wide = ("limit",) if product == LEGACY_VERSION else ("R_infty", "membership")
        wide = compatibility_reply(reader, membership_request(REFLECTED, product), product, expected_wide, execute)
        readers[product] = dict(retained=retained, r3_domain_refusal=r3_refusal, reflected_phase=wide,
                                wrong_product=wrong_version)
    # What each reader was seen to admit: every retained word wire, and the wide key only in the selected wide release.
    observed = {product: ["word_u64", *(["wide_gmp"] if reader["reflected_phase"]["response"]["claim"]
                                        == "coefficient-checked" else [])]
                for product, reader in readers.items()}
    require(observed == {LEGACY_VERSION: ["word_u64"], version: ["word_u64", "wide_gmp"]},
            f"unexpected observed read profiles: {observed}")
    return dict(legacy_kernel_sha256=file_digest(legacy), native_protocol="qleisli.native-result 4",
                wire_profile="rinfty-sparse-v1", observed_read_profiles=observed, readers=readers,
                mixed_checker=mixed_checker_refusals(payload, legacy, work, execute, version=version))


def check(payload, cli_digest, kernel_digest, *, version=VERSION, legacy=None, runner=subprocess.run):
    require(version in WIDE_VERSIONS, "unsupported packaged wide-phase version")
    payload = payload.resolve(strict=True)
    expected = {"qleisli": cli_digest, "qleisli-kernel": kernel_digest}
    require(all(re.fullmatch(r"[0-9a-f]{64}", value) for value in expected.values()),
            "supply the externally recorded executable SHA-256 hashes")
    require(executable_hashes(payload) == expected, "paired executables differ from the expected bytes")
    cli, kernel = payload / "bin/qleisli", payload / "bin/qleisli-kernel"
    if legacy is not None:
        legacy_path, legacy_digest = legacy
        legacy_path = legacy_path.resolve(strict=True)
        require(re.fullmatch(r"[0-9a-f]{64}", legacy_digest) and legacy_path.is_file()
                and file_digest(legacy_path) == legacy_digest,
                "v0.3.1 checker differs from the externally recorded bytes")
    with tempfile.TemporaryDirectory(prefix="qleisli-packaged-wide-phase-") as temporary:
        work = Path(temporary).resolve()
        home, tmp = work / "home", work / "tmp"
        home.mkdir()
        tmp.mkdir()
        env = dict(HOME=str(home), XDG_CONFIG_HOME=str(home / ".config"), TMPDIR=str(tmp),
                   PATH=str(payload / "bin"), LC_ALL="C")

        def execute(command, *, trace=False, overrides=None, **options):
            process_env = env | {"QLEISLI_VERIFICATION_TRACE": "1"} if trace else env
            if overrides is not None:
                process_env = process_env | overrides
            return runner(command, cwd=work, env=process_env, capture_output=True, timeout=90, **options)

        project = project_probe(cli, kernel, work, execute)
        inverse = selected_inverse(cli, kernel, work, execute, version=version)
        coefficients = coefficient_probes(kernel, execute, version=version)
        checked_phases, phase_stream = phase_probes(kernel, execute, version=version)
        if legacy is not None:
            compatibility = compatibility_probes(payload, kernel, legacy_path, work, execute, version=version)
            require(compatibility["legacy_kernel_sha256"] == legacy_digest,
                    "v0.3.1 checker changed during the probes")
    require(executable_hashes(payload) == expected, "paired executables changed during the probes")
    report = dict(format="qleisli.packaged-wide-phase-preflight", version=1, product_version=version,
                  edition=EDITION, executables=expected, project_native_decisions=project,
                  selected_inverse=inverse, coefficients=coefficients,
                  checked_phases=checked_phases, phase_stream=phase_stream)
    if legacy is not None:
        report["legacy_compatibility"] = compatibility
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product-version", choices=WIDE_VERSIONS, default=VERSION)
    parser.add_argument("--payload", type=Path, required=True)
    parser.add_argument("--cli-sha256", required=True)
    parser.add_argument("--kernel-sha256", required=True)
    parser.add_argument("--legacy-kernel", type=Path, help="published 0.3.1 checker for the compatibility matrix")
    parser.add_argument("--legacy-kernel-sha256", help="independently verified hash of the published 0.3.1 checker")
    args = parser.parse_args()
    if (args.legacy_kernel is None) != (args.legacy_kernel_sha256 is None):
        parser.error("--legacy-kernel and --legacy-kernel-sha256 must be supplied together")
    legacy = (args.legacy_kernel, args.legacy_kernel_sha256) if args.legacy_kernel is not None else None
    try:
        report = check(args.payload, args.cli_sha256, args.kernel_sha256,
                       version=args.product_version, legacy=legacy)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"paired wide phase preflight failed: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
