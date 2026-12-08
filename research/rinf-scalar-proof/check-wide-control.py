"""Replay the actual selected-source control request in the wide Lean evaluator.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from native_packet import envelope

SOURCE = ROOT / "tests/fixtures/authoring_sessions/rinf-control-sectors-v031/attempt-01/main.qli"
MODE = b"--hierarchy-coefficient-check"
ZERO = b"rinfty-sparse-v1\n0\n"
ONE = b"rinfty-sparse-v1\n1\n0 0 1 0\n"


def matrix(last):
    return b"1\n2 2\n" + b"".join(str(len(entry)).encode() + b"\n" + entry
                                     for entry in (ONE, ZERO, ZERO, last))


def run(binary, args, source=None):
    return subprocess.run([binary, *args], input=source, capture_output=True, timeout=45)


def exact(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label} gave {actual!r}, expected {expected!r}")


def split_request(packet):
    exact(packet[:4], b"QLR1", "request header")
    _, version, mode = struct.unpack_from("<3I", packet, 4)
    inner = 16 + version + mode
    exact(packet[16 + version:inner], MODE, "native obligation")
    exact(packet[inner:inner + 4], b"QLV3", "original packet header")
    edition, scope, original, view, caller, indices = struct.unpack_from("<6I", packet, inner + 4)
    exact((edition, scope, caller, indices), (2026, 1, 0, 0), "execution scope")
    start = inner + 28
    exact(len(packet), start + original + view, "request length")
    return packet[:inner], packet[start:start + original], packet[start + original:]


def capture(cli, kernel, work, source, baseline_error):
    main = work / "main.qli"
    main.write_text(source, encoding="utf-8")
    raw = work / "request.bin"
    wrapper = work / "record-request"
    wrapper.write_text(
        f"#!{sys.executable}\n"
        "from pathlib import Path\n"
        "import subprocess, sys\n"
        "data = sys.stdin.buffer.read()\n"
        f"Path({str(raw)!r}).write_bytes(data)\n"
        f"result = subprocess.run([{str(kernel)!r}, *sys.argv[1:]], input=data)\n"
        "sys.exit(result.returncode)\n",
        encoding="utf-8",
    )
    wrapper.chmod(0o700)
    result = run(cli, ["--format=json", "check", "--entry=main::route", f"--module=main={main}",
                       "--ir-profile=hierarchy", "--paradigm=R_infty", f"--lean-kernel={wrapper}"])
    report = json.loads(result.stdout)
    exact(result.returncode == 0, baseline_error is None, "production checker exit status")
    if baseline_error is None:
        exact(report["result"]["verification"]["source_control_checked"], True, "native control check")
    else:
        exact(report["diagnostics"][0]["code"], baseline_error, "production checker diagnostic")
    return raw.read_bytes()


def replay(cli, kernel, probe, work):
    (work / "Qargo.toml").write_bytes((ROOT / "tests/Qargo.toml").read_bytes())
    source = SOURCE.read_text(encoding="utf-8")
    backward = source.replace("unitary fn turn", "unitary fn phase_gate").replace(
        "pub unitary fn route", "unitary fn turn(q: Q<Bit>) -> Q<Bit> { adjoint(phase_gate)(q) }\n\n"
        "pub unitary fn route")
    cancellation = backward.replace("adjoint(phase_gate)(q)", "adjoint(phase_gate)(phase_gate(q))")
    replies = [
        (source.replace("1,4", "1,66"), None, matrix(b"rinfty-sparse-v1\n1\n1 66 1 0\n")),
        (backward.replace("1,4", "1,65"), None,
         matrix(b"rinfty-sparse-v1\n1\n18446744073709551615 65 -1 0\n")),
        (backward.replace("1,4", "1,66"), "limit",
         matrix(b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n")),
        (cancellation.replace("1,4", "1,66"), "limit", matrix(ONE)),
    ]
    packets = []
    for index, (program, baseline, expected) in enumerate(replies):
        packet = capture(cli, kernel, work, program, baseline)
        result = run(probe, [], packet)
        exact((result.returncode, result.stdout, result.stderr), (0, expected, b""), f"wide control {index}")
        packets.append(packet)

    bad = capture(cli, kernel, work, source.replace("phase[1,4](q)", "h(q)"), "contract")
    _, _, wrong_view = split_request(packets[0])
    outer, original, view = split_request(packet)
    if wrong_view == view:
        raise ValueError("The cross-request execution view must differ")
    controls = [(bad, b"contract\n"),
                (packet[:4] + struct.pack("<I", 1) + packet[8:], b"limit\n"),
                (outer + envelope("2026", original, wrong_view), b"decoded_view\n"),
                (packet[:-1], b"format\n")]
    for invalid, diagnostic in controls:
        rejected = run(probe, [], invalid)
        exact((rejected.returncode, rejected.stdout, rejected.stderr),
              (1, b"", diagnostic), "wide control refusal")
    print(json.dumps({"matched_original_control_matrices": len(replies), "typed_refusals": len(controls),
                      "request_sha256": [hashlib.sha256(packet).hexdigest() for packet in packets]}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("qleisli", "kernel", "wide_control_probe"):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="qleisli-wide-control-") as output:
        replay(args.qleisli.resolve(strict=True), args.kernel.resolve(strict=True),
               args.wide_control_probe.resolve(strict=True), Path(output))


if __name__ == "__main__":
    main()
