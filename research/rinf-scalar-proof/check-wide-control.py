"""Replay the actual selected-source control request in the wide Lean evaluator.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from native_packet import envelope, parse_reply, verification_projection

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


def selected(cli, kernel, main, action, error, paradigm="R_infty"):
    arguments = ["--format=json", action, "--entry=main::route", f"--module=main={main}",
                 "--ir-profile=hierarchy", f"--paradigm={paradigm}", f"--lean-kernel={kernel}"]
    if action == "run":
        arguments.append("--basis=1")
    completed = run(cli, arguments)
    report = json.loads(completed.stdout)
    exact(completed.returncode == 0, error is None, f"{action} exit status")
    if error is not None:
        exact(report["diagnostics"][0]["code"], error, f"{action} diagnostic")
        return None
    result = report["result"]
    exact(result["verification"]["source_control_checked"], True, "native control check")
    exact(result["coefficient_paradigm"], paradigm, "coefficient paradigm")
    return result


def capture(cli, kernel, work, source, baseline_error, paradigm="R_infty"):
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
    selected(cli, wrapper, main, "check", baseline_error, paradigm)
    return raw.read_bytes()


def native_reply(kernel, packet):
    reply = run(kernel, ["--verify-request"], packet)
    exact(reply.stderr, b"", "native diagnostics")
    projected = verification_projection(reply.stdout, packet)
    parsed = parse_reply(projected, edition="2026", product="0.3.2", mode=MODE.decode(), scope="execution")
    exact(reply.returncode, int(parsed.error is not None), "native exit status")
    return parsed


def replay(cli, kernel, probe, work):
    (work / "Qlirgo.toml").write_bytes((ROOT / "tests/Qargo.toml").read_bytes())
    source = SOURCE.read_text(encoding="utf-8")
    backward = source.replace("unitary fn turn", "unitary fn phase_gate").replace(
        "pub unitary fn route", "unitary fn turn(q: Q<Bit>) -> Q<Bit> { adjoint(phase_gate)(q) }\n\n"
        "pub unitary fn route")
    cancellation = backward.replace("adjoint(phase_gate)(q)", "adjoint(phase_gate)(phase_gate(q))")
    replies = [
        (source.replace("1,4", "1,66"), None, matrix(b"rinfty-sparse-v1\n1\n1 66 1 0\n"), math.tau / 2**66),
        (backward.replace("1,4", "1,65"), None,
         matrix(b"rinfty-sparse-v1\n1\n18446744073709551615 65 -1 0\n"), -math.tau / 2**65),
        (backward.replace("1,4", "1,66"), "limit",
         matrix(b"rinfty-sparse-v1\n1\n36893488147419103231 66 -1 0\n"), -math.tau / 2**66),
        (cancellation.replace("1,4", "1,66"), "limit", matrix(ONE), 0.0),
    ]
    packets = []
    main = work / "main.qli"
    for index, (program, baseline, expected, phase) in enumerate(replies):
        packet = capture(cli, kernel, work, program, baseline)
        result = run(probe, ["--report-matrices"], packet)
        exact((result.returncode, result.stdout, result.stderr), (0, expected, b""), f"wide control {index}")
        packets.append(packet)
        exact(native_reply(probe, packet).payload[:2], ("R_infty", "1"), "native wide control reply")
        selected(cli, probe, main, "check", None)
        result = selected(cli, probe, main, "run", None)
        zero, (real, imaginary) = result["amplitudes"]
        exact((zero, real), ([0.0, 0.0], 1.0), "selected execution basis state")
        if not math.isclose(imaginary, phase, rel_tol=1e-12):
            raise ValueError(f"Selected execution returned {imaginary}, expected {phase}")

    bad = capture(cli, kernel, work, source.replace("phase[1,4](q)", "h(q)"), "contract")
    selected(cli, probe, main, "check", "contract")
    _, _, wrong_view = split_request(packets[0])
    outer, original, view = split_request(packet)
    if wrong_view == view:
        raise ValueError("The cross-request execution view must differ")
    controls = [(bad, b"contract\n"),
                (packet[:4] + struct.pack("<I", 1) + packet[8:], b"limit\n"),
                (outer + envelope("2026", original, wrong_view), b"decoded_view\n"),
                (packet[:-1], b"format\n")]
    for invalid, diagnostic in controls:
        rejected = run(probe, ["--report-matrices"], invalid)
        exact((rejected.returncode, rejected.stdout, rejected.stderr),
              (1, b"", diagnostic), "wide control refusal")
        exact(native_reply(probe, invalid).error, diagnostic.decode().strip(), "native wide control refusal")
    for exponent, refusal in ((3, None), (4, "coefficient_domain")):
        retained = capture(cli, kernel, work, source.replace("1,4", f"1,{exponent}"), refusal, "R_3")
        old, new = (run(executable, ["--verify-request"], retained) for executable in (kernel, probe))
        exact((new.returncode, new.stdout, new.stderr), (old.returncode, old.stdout, old.stderr),
              "retained R_3 reply")
        selected(cli, probe, main, "check", refusal, "R_3")
    print(json.dumps({"matched_original_control_matrices": len(replies), "typed_refusals": len(controls),
                      "cli_checks": len(replies), "cli_runs": len(replies), "retained_r3_replies": 2,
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
