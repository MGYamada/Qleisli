#!/usr/bin/env python3
"""Check selected phase execution and canonical wire admission in a paired 0.3.2 payload.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import argparse
from dataclasses import asdict
import hashlib
import json
import math
from pathlib import Path
import re
import stat
import struct
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import PROJECT, SOURCE as FIRST_QUBIT
from native_packet import envelope, parse_reply, verification_projection, verification_request

VERSION = "0.3.2"
EDITION = "2026"
COEFFICIENT_MODE = "--coefficient-check"
SOURCE = """unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1, 66](q) }
unitary fn turn_back(q: Q<Bit>) -> Q<Bit> { adjoint(turn)(q) }
pub unitary fn undo(q: Q<Bit>) -> Q<Bit> {
    turn_back(ctrl q);
    q
}
"""
REFLECTED = b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"


def phase_request(numerator=1, exponent=66, inverse=1, proposal=REFLECTED, *, budget=20_000_000):
    original = struct.pack("<BBII", 3, inverse, numerator, exponent) + proposal
    return verification_request(VERSION, COEFFICIENT_MODE, envelope(EDITION, original), budget=budget)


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


def selected_inverse(cli, kernel, work, execute):
    project = work / "project"
    (project / "src").mkdir(parents=True)
    manifest = project / "Qlirgo.toml"
    manifest.write_text(PROJECT, encoding="utf-8")
    source = project / "src/main.qli"
    source.write_text(SOURCE, encoding="utf-8")
    before = (file_digest(manifest), file_digest(source))
    options = ["--entry=main::undo", f"--module=main={source}", "--ir-profile=hierarchy",
               "--paradigm=R_infty", "--format=json"]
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
            phase_identity = hashlib.sha256(phase_request()).hexdigest()
            require(runtime_trace.get("format") == "qleisli.verification-trace"
                    and runtime_trace.get("product") == VERSION and runtime_trace.get("success") is True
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


def coefficient_probes(kernel, execute):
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
        packet = verification_request(VERSION, COEFFICIENT_MODE, envelope(EDITION, bytes([tag]) + wire))
        process = execute([kernel, "--verify-request"], input=packet)
        try:
            reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                                product=VERSION, mode=COEFFICIENT_MODE, scope="inspection")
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


def phase_probes(kernel, execute):
    cases = (
        ("exact-adjoint", phase_request(), None),
        ("changed-numerator", phase_request(numerator=3), "format"),
        ("changed-direction", phase_request(inverse=0), "format"),
        ("changed-result", phase_request(proposal=REFLECTED.replace(b"-1 0", b"1 0")), "format"),
        ("malformed-direction", phase_request(inverse=2), "format"),
        ("phase-work-capacity", phase_request(budget=1), "limit"),
    )
    results = {}
    requests = []
    responses = []
    for name, packet, expected_error in cases:
        process = execute([kernel, "--verify-request"], input=packet)
        reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                            product=VERSION, mode=COEFFICIENT_MODE, scope="inspection")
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


def check(payload, cli_digest, kernel_digest, *, runner=subprocess.run):
    payload = payload.resolve(strict=True)
    expected = {"qleisli": cli_digest, "qleisli-kernel": kernel_digest}
    require(all(re.fullmatch(r"[0-9a-f]{64}", value) for value in expected.values()),
            "supply the externally recorded executable SHA-256 hashes")
    require(executable_hashes(payload) == expected, "paired executables differ from the expected bytes")
    cli, kernel = payload / "bin/qleisli", payload / "bin/qleisli-kernel"
    with tempfile.TemporaryDirectory(prefix="qleisli-packaged-wide-phase-") as temporary:
        work = Path(temporary).resolve()
        home, tmp = work / "home", work / "tmp"
        home.mkdir()
        tmp.mkdir()
        env = dict(HOME=str(home), XDG_CONFIG_HOME=str(home / ".config"), TMPDIR=str(tmp),
                   PATH=str(payload / "bin"), LC_ALL="C")

        def execute(command, *, trace=False, **options):
            process_env = env | {"QLEISLI_VERIFICATION_TRACE": "1"} if trace else env
            return runner(command, cwd=work, env=process_env, capture_output=True, timeout=90, **options)

        project = project_probe(cli, kernel, work, execute)
        inverse = selected_inverse(cli, kernel, work, execute)
        coefficients = coefficient_probes(kernel, execute)
        checked_phases, phase_stream = phase_probes(kernel, execute)
    require(executable_hashes(payload) == expected, "paired executables changed during the probes")
    return dict(format="qleisli.packaged-wide-phase-preflight", version=1, product_version=VERSION,
                edition=EDITION, executables=expected, project_native_decisions=project,
                selected_inverse=inverse, coefficients=coefficients,
                checked_phases=checked_phases, phase_stream=phase_stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payload", type=Path, required=True)
    parser.add_argument("--cli-sha256", required=True)
    parser.add_argument("--kernel-sha256", required=True)
    args = parser.parse_args()
    try:
        report = check(args.payload, args.cli_sha256, args.kernel_sha256)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"paired wide phase preflight failed: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
