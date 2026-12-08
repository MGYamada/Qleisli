"""Replay the package's coefficient controls and the retained protocol behavior.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

from pathlib import Path
import subprocess
import sys

PROOF = Path(__file__).resolve().parent
sys.path.insert(0, str(PROOF.parents[1] / "scripts"))

from check_v032_wide_package import coefficient_probes
from native_packet import envelope, parse_reply, verification_projection, verification_request

PROBE = PROOF / "WideCoefficientProbe.lean"
MODE = "--coefficient-check"
EIGHTH = b"rinfty-sparse-v1\n1\n1 3 1 0\n"
FORWARD = b"rinfty-sparse-v1\n1\n1 66 1 0\n"


def execute(command, *, input):
    return subprocess.run(["lean", "-DwarningAsError=true", "--run", *command],
                          input=input, capture_output=True, timeout=30)


def parse_result(result, packet):
    return parse_reply(verification_projection(result.stdout, packet), edition="2026",
                       product="0.3.2", mode=MODE, scope="inspection")


def check_refusal(packet, expected):
    result = execute([PROBE, "--verify-request"], input=packet)
    reply = parse_result(result, packet)
    if (result.returncode, result.stderr, reply.error) != (1, b"", expected):
        raise ValueError(f"expected {expected} refusal, got {result}")


def main():
    cases = coefficient_probes(PROBE, execute)
    inclusion = b"\x02" + len(EIGHTH).to_bytes(4, "little") + EIGHTH
    retained = (
        (b"\x00" + EIGHTH, 0, "coefficient-checked", ("R_3", "membership")),
        (b"\x00" + FORWARD, 1, "error", ("coefficient_domain",)),
        (inclusion + EIGHTH, 0, "coefficient-checked", ("R_infty", "R_3-inclusion")),
        (inclusion + FORWARD, 1, "error", ("contract",)),
    )
    for body, status, claim, payload in retained:
        packet = verification_request("0.3.2", MODE, envelope("2026", body))
        result = execute([PROBE, "--verify-request"], input=packet)
        original = execute([PROBE, "--verify-retained-request"], input=packet)
        reply = parse_result(result, packet)
        if (result.returncode, reply.claim, reply.payload) != (status, claim, payload):
            raise ValueError(f"unexpected retained outcome for {body!r}: {reply}")
        if (result.returncode, result.stdout, result.stderr) != (original.returncode, original.stdout, b""):
            raise ValueError(f"changed the retained coefficient response for {body!r}")
    wide = envelope("2026", b"\x01" + FORWARD)
    check_refusal(verification_request("0.3.1", MODE, wide), "version")
    check_refusal(verification_request("0.3.2", MODE, wide, budget=1), "limit")
    check_refusal(verification_request(
        "0.3.2", MODE, envelope("2026", b"\x01" + FORWARD, graph=b"x")), "format")
    oversized = envelope("2026", b"\x01" + b"1" * (256 * 1024 + 1))
    check_refusal(verification_request("0.3.2", MODE, oversized), "limit")
    print(f"Checked {len(cases)} coefficient controls, {len(retained)} retained replies and 4 protocol refusals.")


if __name__ == "__main__":
    main()
