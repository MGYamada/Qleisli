#!/usr/bin/env python3
"""Time the wide R∞ limits of a paired 0.3.2 payload for the profile decision D4 (#823).

Each workload sits at a limit of the provisional wide profile, and at one step past it:

- the largest one-term wire (256 KiB of dense digits at the exponent limit) and
  one byte more, through the checker's R∞ membership frame (tag 1), which reads
  wide only after the word reader refuses with capacity;
- the adjoint of phase[1, k] at the largest k whose reflected key fits the wire,
  and at k + 1, through the phase-computation frame (tag 3);
- the CLI's selected `check` of a controlled adjoint at both exponents, which
  sends the R∞ control request with its wide step, and its `run`, which encodes
  the adjoint and checks it as a phase computation at k and refuses with `limit`
  at k + 1, where the Lean control check still accepts.

Every workload runs in a fresh process the given number of times and must reach
the same decision each time. The report records wall-clock seconds and sets no
threshold: sealing the profile is the maintainer's decision.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import struct
import subprocess
import sys
import tempfile
import time

from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import PROJECT
from check_v032_wide_package import COEFFICIENT_MODE, EDITION, VERSION, executable_hashes, inverse_options
from native_packet import envelope, parse_reply, verification_projection, verification_request

MAX_WIRE_BYTES = 256 * 1024
MAX_EXPONENT = 1_000_000
HEADER = b"rinfty-sparse-v1\n1\n"
# The largest k whose adjoint key 2^(k-1) - 1 fits the wire; adjoint_cap() derives it.
ADJOINT_CAP = 870_718
SOURCE = """unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ phase[1, {exponent}](q) }}
unitary fn turn_back(q: Q<Bit>) -> Q<Bit> {{ adjoint(turn)(q) }}
pub unitary fn undo(q: Q<Bit>) -> Q<Bit> {{
    turn_back(ctrl q);
    q
}}
"""
CAPACITY_MESSAGE = "wide execution phase exceeded its capacity"
TIMEOUT = 300

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def adjoint_wire(exponent):
    """The CLI's proposal for adjoint(phase[1, exponent]): -e^(2πi(2^(exponent-1) - 1)/2^exponent)."""
    return HEADER + f"{(1 << (exponent - 1)) - 1} {exponent} -1 0\n".encode("ascii")


def adjoint_cap():
    # 2^(k-1) - 1 has floor((k-1) log10 2) + 1 digits; the row adds the exponent and " -1 0".
    def estimate(exponent):
        digits = (exponent - 1) * 30103 // 100000 + 1
        return len(HEADER) + digits + len(f" {exponent} -1 0\n")
    low, high = 2, MAX_EXPONENT
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if estimate(middle) <= MAX_WIRE_BYTES else (low, middle - 1)
    exponent = low
    # The estimate's rounding is corrected against the exact bytes.
    while len(adjoint_wire(exponent)) > MAX_WIRE_BYTES:
        exponent -= 1
    while len(adjoint_wire(exponent + 1)) <= MAX_WIRE_BYTES:
        exponent += 1
    return exponent


def largest_wire(extra=0):
    row_tail = f" {MAX_EXPONENT} 1 0\n".encode("ascii")
    digits = MAX_WIRE_BYTES - len(HEADER) - len(row_tail) + extra
    # 10^digits - 1 is odd and below 2^(MAX_EXPONENT - 1), so the row is canonical.
    return HEADER + b"9" * digits + row_tail


def checker_workloads(cap):
    accepted = (0, "coefficient-checked")
    limit = (1, "error", ("limit",))
    return [
        ("membership-largest-wire", bytes([1]) + largest_wire(), (*accepted, ("R_infty", "membership"))),
        ("membership-one-byte-over", bytes([1]) + largest_wire(1), limit),
        ("phase-computation-at-cap", struct.pack("<BBII", 3, 1, 1, cap) + adjoint_wire(cap),
         (*accepted, ("R_infty", "phase-computation"))),
        ("phase-computation-past-cap", struct.pack("<BBII", 3, 1, 1, cap + 1) + adjoint_wire(cap + 1), limit),
    ]


def cli_workloads(cap):
    return [
        ("control-check-at-cap", "check", cap, "ok"),
        ("adjoint-run-at-cap", "run", cap, "ok"),
        ("control-check-past-cap", "check", cap + 1, "ok"),
        ("adjoint-run-past-cap", "run", cap + 1, "limit"),
    ]


def timed(execute, command, *, data=None, trace=False):
    start = time.perf_counter()
    process = execute(command, input=data, trace=trace)
    return process, time.perf_counter() - start


def summary(seconds):
    rounded = [round(value, 6) for value in seconds]
    return dict(seconds=rounded, median_seconds=round(statistics.median(seconds), 6))


def measure_checker(kernel, name, original, expected, repetitions, execute):
    packet = verification_request(VERSION, COEFFICIENT_MODE, envelope(EDITION, original))
    seconds = []
    for _ in range(repetitions):
        process, elapsed = timed(execute, [kernel, "--verify-request"], data=packet)
        reply = parse_reply(verification_projection(process.stdout, packet), edition=EDITION,
                            product=VERSION, mode=COEFFICIENT_MODE, scope="inspection")
        require(not process.stderr and (process.returncode, reply.claim, reply.payload) == expected,
                f"{name}: exit {process.returncode}, {reply.claim} {reply.payload} (expected {expected})")
        seconds.append(elapsed)
    return dict(frame=original[0], original_bytes=len(original),
                request_sha256=hashlib.sha256(packet).hexdigest(),
                decision=dict(exit=expected[0], claim=expected[1], payload=list(expected[2])), **summary(seconds))


def cli_decision(name, action, process, expected):
    report = json_object(process.stdout, name)
    diagnostics = report.get("diagnostics")
    if expected == "ok":
        result = report.get("result")
        require(process.returncode == 0 and report.get("command") == action and report.get("outcome") == "ok"
                and diagnostics == [] and isinstance(result, dict)
                and result.get("coefficient_paradigm") == "R_infty"
                and (result.get("verification") or {}).get("source_control_checked") is True,
                f"{name}: expected a checked {action}, got exit {process.returncode} and {report}")
        return dict(exit=0, outcome="ok", source_control_checked=True)
    require(process.returncode == 1 and report.get("command") == action and report.get("outcome") == "error"
            and isinstance(diagnostics, list) and len(diagnostics) == 1
            and diagnostics[0].get("code") == expected and diagnostics[0].get("message") == CAPACITY_MESSAGE,
            f"{name}: expected the {expected} refusal, got exit {process.returncode} and {report}")
    return dict(exit=1, outcome="error", diagnostic=dict(code=expected, message=CAPACITY_MESSAGE))


def measure_cli(cli, work, name, action, exponent, expected, repetitions, execute):
    project = work / name
    (project / "src").mkdir(parents=True)
    (project / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
    source = project / "src/main.qli"
    source.write_text(SOURCE.format(exponent=exponent), encoding="utf-8")
    command = [cli, action, *inverse_options(source), *(["--basis=1"] if action == "run" else [])]
    seconds, decisions = [], []
    for _ in range(repetitions):
        process, elapsed = timed(execute, command)
        require(not process.stderr, f"{name}: the CLI wrote to stderr")
        decisions.append(cli_decision(name, action, process, expected))
        seconds.append(elapsed)
    entry = dict(command=action, exponent=exponent, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                 decision=decisions[0], **summary(seconds))
    if action == "run" and expected == "ok":
        # One untimed traced run shows the encoded adjoint passed the checker's tag-3 frame.
        process = execute(command, input=None, trace=True)
        trace = json_object(process.stderr, f"{name} trace")
        checked = [request for request in trace.get("requests", [])
                   if request.get("obligation") == COEFFICIENT_MODE and request.get("scope") == "inspection"
                   and request.get("decision") == "coefficient-checked"]
        require(process.returncode == 0 and trace.get("success") is True and len(checked) == 1,
                f"{name}: the run did not check its adjoint in the paired checker")
        entry["checked_phase_request_sha256"] = checked[0].get("request_sha256")
    return entry


def check(payload, cli_digest, kernel_digest, *, repetitions=5, runner=subprocess.run):
    require(repetitions >= 1, "measure each workload at least once")
    payload = payload.resolve(strict=True)
    expected = {"qleisli": cli_digest, "qleisli-kernel": kernel_digest}
    require(all(re.fullmatch(r"[0-9a-f]{64}", value) for value in expected.values()),
            "supply the externally recorded executable SHA-256 hashes")
    require(executable_hashes(payload) == expected, "paired executables differ from the expected bytes")
    cap = adjoint_cap()
    require(cap == ADJOINT_CAP, f"the adjoint exponent cap moved to {cap}")
    cli, kernel = payload / "bin/qleisli", payload / "bin/qleisli-kernel"
    workloads = {}
    with tempfile.TemporaryDirectory(prefix="qleisli-wide-limits-") as temporary:
        work = Path(temporary).resolve()
        home, tmp = work / "home", work / "tmp"
        home.mkdir()
        tmp.mkdir()
        env = dict(HOME=str(home), XDG_CONFIG_HOME=str(home / ".config"), TMPDIR=str(tmp),
                   PATH=str(payload / "bin"), LC_ALL="C")

        def execute(command, *, input, trace=False):
            process_env = env | {"QLEISLI_VERIFICATION_TRACE": "1"} if trace else env
            return runner(command, input=input, cwd=work, env=process_env, capture_output=True, timeout=TIMEOUT)

        for name, original, decision in checker_workloads(cap):
            workloads[name] = measure_checker(kernel, name, original, decision, repetitions, execute)
        for name, action, exponent, decision in cli_workloads(cap):
            workloads[name] = measure_cli(cli, work, name, action, exponent, decision, repetitions, execute)
    require(executable_hashes(payload) == expected, "paired executables changed during the measurement")
    return dict(format="qleisli.wide-limit-timings", version=1, product_version=VERSION, edition=EDITION,
                host=dict(system=platform.system(), machine=platform.machine(), release=platform.release(),
                          cpus=os.cpu_count(), python=platform.python_version()),
                executables=expected, repetitions=repetitions,
                limits=dict(max_wire_bytes=MAX_WIRE_BYTES, max_exponent=MAX_EXPONENT, adjoint_exponent_cap=cap),
                workloads=workloads)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--payload", type=Path, required=True, help="directory holding bin/qleisli and bin/qleisli-kernel")
    parser.add_argument("--cli-sha256", required=True)
    parser.add_argument("--kernel-sha256", required=True)
    parser.add_argument("--repetitions", type=int, default=5)
    args = parser.parse_args(argv)
    try:
        report = check(args.payload, args.cli_sha256, args.kernel_sha256, repetitions=args.repetitions)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"wide limit timings: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
