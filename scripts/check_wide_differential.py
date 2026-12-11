#!/usr/bin/env python3
"""Check ordinary CLI phase execution and optionally compare a paired build (#823).

Each case runs `qleisli run` on a one-bit program that applies phase[j, k] or its
adjoint under control, across the escalation boundary. Each build submits the
exact additional phase request only for an adjoint key beyond u64. A supplied
paired build must also give the same result as the ordinary CLI.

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
    requests = trace.get("requests")
    require(trace.get("format") == "qleisli.verification-trace" and trace.get("version") == 1
            and trace.get("success") is True and trace.get("omitted") == 0
            and isinstance(requests, list) and all(isinstance(entry, dict) for entry in requests),
            f"{label}: incomplete verification trace")
    checks = [entry for entry in requests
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


def compare(source_cli, checker, payload=None, runner=subprocess.run):
    routes = {"source": [str(source_cli), f"--lean-kernel={checker}"]}
    if payload is not None:
        routes["paired"] = [str(payload / "bin/qleisli")]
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
            digest = expected_phase(j, k, inverse)
            results, counts = {}, {}
            for route, (cli, *checker_option) in routes.items():
                run = runner([cli, *options, *checker_option], cwd=project, env=env, capture_output=True, timeout=90)
                ok, result, diagnostics = outcome(run, f"{route} {label}")
                require(ok, f"the {route} build refused {label}: {diagnostics}")
                results[route] = result
                trace = json_object(run.stderr, f"{route} {label} trace")
                counts[route] = phase_checks(trace, digest, f"{route} {label}")
            source_result = results["source"]
            require(results.get("paired", source_result) == source_result,
                    f"the paired build's result differs for {label}")
            rows.append(dict(j=j, k=k, inverse=inverse, phase_checks=counts,
                             checked_phase_request_sha256=digest, amplitudes=source_result["amplitudes"]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cli", type=Path, required=True, help="qleisli built without packaging features")
    parser.add_argument("--checker", type=Path, required=True, help="explicit checker for the source CLI")
    parser.add_argument("--payload", type=Path, help="optionally compare with paired bin/qleisli and bin/qleisli-kernel")
    args = parser.parse_args()
    try:
        source_cli, checker = args.source_cli.resolve(strict=True), args.checker.resolve(strict=True)
        paths = [source_cli, checker]
        payload = args.payload.resolve(strict=True) if args.payload is not None else None
        if payload is not None:
            paths.extend([payload / "bin/qleisli", payload / "bin/qleisli-kernel"])
        executables = {path: file_digest(path) for path in paths}
        rows = compare(source_cli, checker, payload)
        require(all(file_digest(path) == sha for path, sha in executables.items()), "an executable changed")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"wide differential failed: {error}\n")
    print(json.dumps(dict(format="qleisli.wide-differential", version=2, cases=rows,
                          executables={str(path): sha for path, sha in executables.items()}), sort_keys=True))


if __name__ == "__main__":
    main()
