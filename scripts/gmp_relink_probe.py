"""Observe a recipient's modified GMP in both pinned executables.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import errno
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

from build_pinned_gmp import file_digest, require
from check_paired_checker import smoke
import check_v032_wide_package as wide
from stage_qlirgo_support import PAIRED_VERSIONS


def verify_marker(name, normal, traced):
    marker = f"QL-D12:{name}:mpz_init"
    calls = traced.stderr.decode().splitlines().count(marker)
    require(calls > 0, f"{name}: no calls into the modified GMP")
    require(traced.stderr == ((marker + "\n") * calls).encode(), f"{name}: unexpected diagnostics")
    require(normal.returncode == traced.returncode == 0 and not normal.stderr
            and normal.stdout == traced.stdout, f"{name}: trace changed the result")
    return dict(marker=marker, count=calls, stdout_sha256=hashlib.sha256(traced.stdout).hexdigest(),
                stderr_sha256=hashlib.sha256(traced.stderr).hexdigest())


def exercise(directory, original, expected, results, *, version):
    """Install only the pair in a fresh directory and exercise it outside the checkout."""
    require(version in wide.WIDE_VERSIONS, "unknown relink version")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        payload = root / "recipient"
        shutil.copytree(directory, payload)
        cli, kernel = payload / "bin/qleisli", payload / "bin/qleisli-kernel"
        require(wide.executable_hashes(payload) == expected, "relocation changed the pair")
        selection = smoke(cli, kernel, require_bound_identity=version in PAIRED_VERSIONS)
        phases = wide.check(payload, expected[cli.name], expected[kernel.name], version=version)
        require(phases["project_native_decisions"]["requests_checked"] > 0
                and phases["checked_phases"]["exact-adjoint"]["response"]["claim"] == "coefficient-checked",
                "missing wide-phase evidence")
        receipt = results / "wide.json"
        receipt.write_text(json.dumps(phases, indent=2, sort_keys=True) + "\n")
        home = root / "home"
        home.mkdir()
        env = dict(HOME=str(home), TMPDIR=str(root), PATH=str(payload / "bin"), LC_ALL="C")

        def execute(command, *, trace=False, overrides=None, **options):
            flags = {"QLEISLI_VERIFICATION_TRACE": "1"} if trace else {}
            return subprocess.run(command, cwd=root, env=env | flags | (overrides or {}),
                                  capture_output=True, timeout=120, **options)

        wide.selected_inverse(cli, kernel, root, execute, version=version)
        mixed = wide.mixed_checker_refusals(payload, original, root, execute, version=version)
        require(all(mixed[op]["native_requests"] == 0 for op in ("run", "check")),
                "mixed checker received a request")
        packet = wide.phase_request(product=version)
        switch = {"QL_D12_TRACE": "1"}
        control = execute([original, "--verify-request"], input=packet, overrides=switch)
        probe = execute([kernel, "--verify-request"], input=packet, overrides=switch)
        invoke = [cli, "run", *wide.inverse_options(root / "project/src/main.qli"), "--basis=1"]
        normal = execute(invoke)
        traced = execute(invoke, overrides=switch)
        calls = {kernel.name: verify_marker(kernel.name, control, probe),
                 cli.name: verify_marker(cli.name, normal, traced)}
        require(json.loads(normal.stdout)["outcome"] == "ok" and wide.executable_hashes(payload) == expected,
                "invalid CLI result or modified test installation")
        return dict(selection=selection, modified_calls=calls, mixed_checker=mixed,
                    wide_sha256=file_digest(receipt), executables=expected)


def isolation_command(script, argv, port, darwin, python):
    """Enter an offline build and test process. Never run the candidate as root."""
    command = [python, "-I", "-B", script, *argv, "--offline-control", str(port)]
    if darwin:
        return ["/usr/bin/sandbox-exec", "-p", "(version 1)(allow default)(deny network*)", *command]
    return ["sudo", "--non-interactive", "unshare", "--net", "--", "setpriv",
            "--reuid", str(os.getuid()), "--regid", str(os.getgid()), "--init-groups",
            "--no-new-privs", "--", *command]


def offline(script, argv, darwin, python):
    with socket.create_server(("127.0.0.1", 0)) as listener:
        addr = listener.getsockname()
        with socket.create_connection(addr, timeout=5), listener.accept()[0]:
            pass
        subprocess.run(isolation_command(script, argv, addr[1], darwin, python), check=True)


def check_isolation(port, darwin):
    require(os.getuid() != 0, "recipient checks must run unprivileged")
    if not darwin:
        require([name for _, name in socket.if_nameindex()] == ["lo"], "expected an isolated network namespace")
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=5):
            raise RuntimeError("offline probe reached the parent listener")
    except PermissionError:
        require(darwin, "unexpected socket permission failure on Linux")
    except OSError as error:
        require(not darwin and error.errno in (errno.ENETUNREACH, errno.EHOSTUNREACH),
                f"unexpected isolation result: {error}")
