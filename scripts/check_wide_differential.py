#!/usr/bin/env python3
"""Compare a default CLI with the paired wide-rinf-gmp CLI on phase programs (#823).

Each case runs `qleisli run` on a one-bit program that applies phase[j, k] or its
adjoint under control, across the escalation boundary. The default build takes every
amplitude from the word path. The wide build must give the same report result and
amplitudes, and must send a phase computation to its bundled checker exactly for the
adjoint keys beyond u64 (k - tz(j) > 65).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import json_object
from check_release_ready import require
from check_v031_first_use import PROJECT

COEFFICIENT_MODE = "--coefficient-check"
# (j, k, inverse): word keys on both sides of the boundary, wide adjoints, exponent extremes.
CASES = (
    (1, 65, True), (1, 66, True), (2, 66, True), (2, 67, True), (1, 66, False), (5, 3, True), (5, 3, False),
    (7, 64, True), (2**31, 96, True), (2**31, 97, True), (2**31 + 1, 97, True), (2**32 - 1, 70, True),
    (2**32 - 1, 70, False), (0, 1069, True), (3, 1069, False), (1, 1069, True),
)
# Report fields that name the executable or checker that produced them.
ROUTE_FIELDS = ("checker_path", "checker_paths", "verification")


def wide_key(j, k, inverse):
    """Mirror of execution.rs requires_wide_check."""
    return inverse and j != 0 and k - ((j & -j).bit_length() - 1) > 65


def program(j, k, inverse):
    call = "turn_back" if inverse else "turn"
    return (f"unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ phase[{j}, {k}](q) }}\n"
            "unitary fn turn_back(q: Q<Bit>) -> Q<Bit> { adjoint(turn)(q) }\n"
            "pub unitary fn undo(q: Q<Bit>) -> Q<Bit> {\n"
            f"    {call}(ctrl q);\n    q\n}}\n")


def phase_checks(trace):
    """Coefficient checks the execution itself sent (inspection scope)."""
    require(trace.get("format") == "qleisli.verification-trace" and trace.get("omitted") == 0,
            "incomplete verification trace")
    return sum(1 for entry in trace["requests"]
               if entry.get("obligation") == COEFFICIENT_MODE and entry.get("scope") == "inspection")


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


def compare(default_cli, checker, payload, runner=subprocess.run):
    wide_cli = payload / "bin/qleisli"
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
            plain = runner([str(default_cli), *options, f"--lean-kernel={checker}"], cwd=project, env=env,
                           capture_output=True, timeout=90)
            wide = runner([str(wide_cli), *options], cwd=project, env=env, capture_output=True, timeout=90)
            plain_ok, plain_result, plain_diagnostics = outcome(plain, f"default {label}")
            wide_ok, wide_result, wide_diagnostics = outcome(wide, f"wide {label}")
            expected = wide_key(j, k, inverse)
            require(plain_ok, f"the default build refused {label}: {plain_diagnostics}")
            require(phase_checks(json_object(plain.stderr, f"default {label} trace")) == 0,
                    f"the default build sent a phase computation for {label}")
            require(wide_ok, f"the wide build refused {label}: {wide_diagnostics}")
            require(wide_result == plain_result, f"the wide build's result differs for {label}")
            checks = phase_checks(json_object(wide.stderr, f"wide {label} trace"))
            require(checks == int(expected),
                    f"the wide build sent {checks} phase computations for {label}, expected {int(expected)}")
            rows.append(dict(j=j, k=k, inverse=inverse, wide_key=expected, phase_checks=checks,
                             amplitudes=wide_result["amplitudes"]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--default-cli", type=Path, required=True, help="qleisli built without features")
    parser.add_argument("--checker", type=Path, required=True, help="explicit checker for the default CLI")
    parser.add_argument("--payload", type=Path, required=True, help="paired bin/qleisli and bin/qleisli-kernel")
    args = parser.parse_args()
    try:
        default_cli, checker = args.default_cli.resolve(strict=True), args.checker.resolve(strict=True)
        payload = args.payload.resolve(strict=True)
        executables = {path: file_digest(path) for path in (default_cli, checker, payload / "bin/qleisli",
                                                              payload / "bin/qleisli-kernel")}
        rows = compare(default_cli, checker, payload)
        require(all(file_digest(path) == sha for path, sha in executables.items()), "an executable changed")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"wide differential failed: {error}\n")
    print(json.dumps(dict(format="qleisli.wide-differential", version=1, cases=rows,
                          executables={str(path): sha for path, sha in executables.items()}), sort_keys=True))


if __name__ == "__main__":
    main()
