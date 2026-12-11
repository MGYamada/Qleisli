#!/usr/bin/env python3
"""Compare ordinary and paired CLI builds on checked phase programs (#823).

Each case runs `qleisli run` on a one-bit program that applies phase[j, k] or its
adjoint under control, across the escalation boundary. Both builds must give
the same result and submit the exact additional phase request only for an
adjoint key beyond u64.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import PROJECT
from check_v032_wide_package import COEFFICIENT_MODE, phase_request

# (j, k, inverse): word keys on both sides of the boundary, wide adjoints, exponent extremes.
CASES = (
    (1, 65, True), (1, 66, True), (2, 66, True), (2, 67, True), (1, 66, False), (5, 3, True), (5, 3, False),
    (7, 64, True), (2**31, 96, True), (2**31, 97, True), (2**31 + 1, 97, True), (2**32 - 1, 70, True),
    (2**32 - 1, 70, False), (0, 1069, True), (3, 1069, False), (1, 1069, True),
)
# Report fields that name the executable or checker that produced them.
ROUTE_FIELDS = ("checker_path", "checker_paths", "verification")


def expected_phase(j, k, inverse):
    if not inverse or j == 0:
        return None
    trailing = (j & -j).bit_length() - 1
    exponent = k - trailing
    if exponent <= 65:
        return None
    reflected = (1 << (exponent - 1)) - (j >> trailing)
    wire = f"rinfty-sparse-v1\n1\n{reflected} {exponent} -1 0\n".encode("ascii")
    return hashlib.sha256(phase_request(numerator=j, exponent=k, proposal=wire)).hexdigest()


def program(j, k, inverse):
    call = "turn_back" if inverse else "turn"
    return (f"unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ phase[{j}, {k}](q) }}\n"
            "unitary fn turn_back(q: Q<Bit>) -> Q<Bit> { adjoint(turn)(q) }\n"
            "pub unitary fn undo(q: Q<Bit>) -> Q<Bit> {\n"
            f"    {call}(ctrl q);\n    q\n}}\n")


def phase_checks(trace, digest, label):
    """Check the exact inspection request the execution sent, if any."""
    require(trace.get("format") == "qleisli.verification-trace"
            and trace.get("success") is True and trace.get("omitted") == 0,
            "incomplete verification trace")
    checks = [entry for entry in trace["requests"]
              if entry.get("obligation") == COEFFICIENT_MODE and entry.get("scope") == "inspection"]
    require(len(checks) == int(digest is not None)
            and all(entry.get("request_sha256") == digest and entry.get("decision") == "coefficient-checked"
                    and entry.get("diagnostic") is None for entry in checks),
            f"{label}: the exact phase request was missing, substituted or refused")
    return len(checks)


def outcome(process, label):
    report = json_object(process.stdout, label)
    require(report.get("format") == "qleisli.result" and report.get("command") == "run", f"{label}: not a run report")
    ok = report.get("outcome") == "ok"
    require(ok == (process.returncode == 0), f"{label}: exit status and outcome disagree")
    result = report.get("result") if ok else None
    if ok:
        require(isinstance(result, dict) and isinstance(result.get("amplitudes"), list), f"{label}: no amplitudes")
        result = {key: value for key, value in result.items() if key not in ROUTE_FIELDS}
    return ok, result, report.get("diagnostics")


def compare(source_cli, checker, payload, runner=subprocess.run):
    paired_cli = payload / "bin/qleisli"
    rows = []
    with tempfile.TemporaryDirectory(prefix="qleisli-wide-differential-") as temporary:
        work = Path(temporary).resolve()
        home = work / "home"
        home.mkdir()
        env = dict(HOME=str(home), XDG_CONFIG_HOME=str(home / ".config"), TMPDIR=str(work), LC_ALL="C",
                   PATH="/usr/bin:/bin", QLEISLI_VERIFICATION_TRACE="1")
        for j, k, inverse in CASES:
            project = work / f"case-{j}-{k}-{int(inverse)}"
            (project / "src").mkdir(parents=True)
            (project / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
            source = project / "src/main.qli"
            source.write_text(program(j, k, inverse), encoding="utf-8")
            options = ["run", "--entry=main::undo", f"--module=main={source}", "--ir-profile=hierarchy",
                       "--paradigm=R_infty", "--format=json", "--basis=1"]
            label = f"phase[{j}, {k}] inverse={inverse}"
            plain = runner([str(source_cli), *options, f"--lean-kernel={checker}"], cwd=project, env=env,
                           capture_output=True, timeout=90)
            paired = runner([str(paired_cli), *options], cwd=project, env=env, capture_output=True, timeout=90)
            plain_ok, plain_result, plain_diagnostics = outcome(plain, f"source {label}")
            paired_ok, paired_result, paired_diagnostics = outcome(paired, f"paired {label}")
            require(plain_ok, f"the source build refused {label}: {plain_diagnostics}")
            require(paired_ok, f"the paired build refused {label}: {paired_diagnostics}")
            require(paired_result == plain_result, f"the paired build's result differs for {label}")
            digest = expected_phase(j, k, inverse)
            counts = {route: phase_checks(json_object(run.stderr, f"{route} {label} trace"), digest, f"{route} {label}")
                      for route, run in (("source", plain), ("paired", paired))}
            rows.append(dict(j=j, k=k, inverse=inverse, phase_checks=counts,
                             checked_phase_request_sha256=digest, amplitudes=paired_result["amplitudes"]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cli", type=Path, required=True, help="qleisli built without packaging features")
    parser.add_argument("--checker", type=Path, required=True, help="explicit checker for the source CLI")
    parser.add_argument("--payload", type=Path, required=True, help="paired bin/qleisli and bin/qleisli-kernel")
    args = parser.parse_args()
    try:
        source_cli, checker = args.source_cli.resolve(strict=True), args.checker.resolve(strict=True)
        payload = args.payload.resolve(strict=True)
        executables = {path: file_digest(path) for path in (source_cli, checker, payload / "bin/qleisli",
                                                              payload / "bin/qleisli-kernel")}
        rows = compare(source_cli, checker, payload)
        require(all(file_digest(path) == sha for path, sha in executables.items()), "an executable changed")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"wide differential failed: {error}\n")
    print(json.dumps(dict(format="qleisli.wide-differential", version=2, cases=rows,
                          executables={str(path): sha for path, sha in executables.items()}), sort_keys=True))


if __name__ == "__main__":
    main()
