"""Untrusted host adapters to the Rust CLI and native Lean acceptance gate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import warnings

__version__ = "0.3.2"
__all__ = ["Client", "Program", "QleisliError"]


class QleisliError(RuntimeError):
    def __init__(self, diagnostics, *, exit_code=1):
        self.diagnostics = diagnostics
        self.exit_code = exit_code
        super().__init__("; ".join(d["message"] for d in diagnostics))


def _error(code, message):
    return QleisliError([{"code": code, "severity": "error", "message": message,
                          "primary": None, "related": []}])


def _checked_edition(value):
    if type(value) is not str or value != "2026":
        raise ValueError('edition must explicitly select the supported constitutional regime: "2026"')
    return value


def _document(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate response field")
            result[key] = value
        return result

    def invalid_constant(value):
        raise ValueError("non-JSON response constant: " + value)

    def finite_number(value):
        number = float(value)
        if not math.isfinite(number):
            raise ValueError("response number exceeds finite host range")
        return number

    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid_constant,
                      parse_float=finite_number)


def _bytes(value, limit):
    if not isinstance(value, (str, bytes)):
        raise TypeError("expected source text or bytes")
    # Bound strings before their worst-case UTF-8 allocation, then bound bytes.
    if len(value) > limit:
        raise _error("limit", "input byte limit exceeded")
    data = value.encode("utf-8") if isinstance(value, str) else value
    if len(data) > limit:
        raise _error("limit", "input byte limit exceeded")
    return data


def _validate_result(action, result, shots, seed):
    if not isinstance(result, dict):
        raise ValueError("missing result object")
    if action.startswith("emit-"):
        if not isinstance(result["text"], str):
            raise ValueError("missing emission text")
    elif action == "check":
        flags = ("request_checked", "ordinary_result_checked", "runtime_result_checked")
        if (not isinstance(result["checker_path"], str) or not result["checker_path"]
                or result["checker_identity"] not in ("unpinned", "package-bound-sha256-v1")
                or result["source_preservation_verified"] is not False
                or any(type(result[key]) is not bool for key in flags)
                or ("source_body_scope" in result and not isinstance(result["source_body_scope"], str))):
            raise ValueError("invalid checker report")
    else:
        rows = result["shots" if action == "sample" else "distribution"]
        if not isinstance(rows, list):
            raise ValueError("missing result rows")
        for row in rows:
            if not isinstance(row["bits"], list) or any(type(bit) is not bool for bit in row["bits"]):
                raise ValueError("invalid output bits")
            if action == "run":
                p = row["probability"]
                if type(p) not in (int, float) or not 0 <= p <= 1:
                    raise ValueError("invalid outcome probability")
            elif type(row["execution_steps"]) is not int or row["execution_steps"] < 0:
                raise ValueError("invalid shot execution steps")
        if action == "sample" and (result["rng"] != "splitmix64-v1" or result["seed"] != str(seed)
                or len(rows) != shots or type(result["execution_steps"]) is not int
                or result["execution_steps"] != sum(row["execution_steps"] for row in rows)):
            raise ValueError("invalid sample report")


def _finish_process(process):
    """Stop the owned POSIX session, including the checker's separate group.

    This contains ordinary descendants, not a program deliberately escaping
    its session. Windows retains direct-child cleanup pending a job-object API.
    """
    stopped = set()
    try:
        if os.name == "posix":
            deadline = time.monotonic() + 2
            ps = shutil.which("ps", path=os.defpath)
            if ps is None or not os.path.isabs(ps):
                raise OSError("system ps is unavailable for process cleanup")
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise OSError("connection descendants did not stop")
                listing = subprocess.run([ps, "-e", "-o", "pid=", "-o", "stat="],
                    capture_output=True, text=True, check=True, timeout=remaining)
                members = []
                for line in listing.stdout.splitlines():
                    try:
                        pid_text, state = line.split()
                        pid = int(pid_text)
                        if pid <= 0:
                            raise ValueError("expected a positive PID")
                    except ValueError as error:
                        raise OSError("ps returned an invalid PID/status row") from error
                    try:
                        if os.getsid(pid) == process.pid:
                            members.append((pid, state))
                    except ProcessLookupError:
                        pass
                    except PermissionError:
                        # A process belonging to another user is not ours.
                        pass
                # communicate() may have reaped the leader. If that PID now
                # exists again, its session is new and must not be signalled.
                if process.returncode is not None and any(pid == process.pid for pid, _ in members):
                    break
                for pid, _ in members:
                    try:
                        if os.getsid(pid) == process.pid:
                            os.kill(pid, signal.SIGSTOP)
                            stopped.add(pid)
                    except ProcessLookupError:
                        pass
                # Re-scan after stopping every member. A child can start its
                # own group or fork before receiving STOP, but not after it.
                if all(state.startswith(("T", "Z")) for _, state in members):
                    break
    finally:
        for pid in stopped:
            try:
                if os.getsid(pid) == process.pid:
                    os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        process.kill()
        process.wait()


class Client:
    def __init__(self, executable=None, *, edition, timeout=60, lean_kernel=None):
        self._edition = _checked_edition(edition)
        if not isinstance(timeout, (int, float)) or not math.isfinite(timeout) or timeout <= 0:
            raise ValueError("timeout must be finite and positive")
        self.timeout = timeout
        self.lean_kernel = None if lean_kernel is None else os.fsdecode(os.fspath(lean_kernel))
        if self.lean_kernel is not None and (not self.lean_kernel or "\0" in self.lean_kernel):
            raise ValueError("lean_kernel must be a nonempty executable path")
        configured = executable if executable is not None else os.environ.get("QLEISLI_BIN", "qleisli")
        selected = os.fsdecode(configured)
        if not selected or "\0" in selected:
            raise ValueError("executable must be a nonempty path or name")
        if not os.path.dirname(selected):
            warnings.warn(
                "A bare Qleisli executable name uses PATH. Select an explicit path to a trusted installation.",
                RuntimeWarning, stacklevel=2,
            )
            selected = shutil.which(selected)
        self._executable = os.path.abspath(selected) if selected is not None else None

    @property
    def edition(self):
        return self._edition

    @property
    def executable(self):
        if self._executable is None:
            raise _error("connection", "Qleisli executable was not found when the client was created")
        return self._executable

    def _process(self, args, data=None):
        try:
            with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, start_new_session=os.name == "posix") as process:
                try:
                    stdout, stderr = process.communicate(data, timeout=self.timeout)
                    return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)
                finally:
                    _finish_process(process)
        except subprocess.TimeoutExpired as e:
            raise _error("limit", "connection process timed out") from e
        except (OSError, subprocess.SubprocessError) as e:
            raise _error("connection", str(e)) from e

    def _call(self, action, format, *, edition, data=None, path="-", shots=None, seed=None):
        selected = _checked_edition(edition)
        if selected != self.edition:
            raise _error("edition", "program edition disagrees with the selected client")
        args = [self.executable, "interop", action, os.fspath(path), f"--input={format}"]
        if format == "qli":
            args.append(f"--expect-edition={selected}")
        elif format in ("qasm", "qirf"):
            args.append(f"--edition={selected}")
        else:
            raise ValueError("unknown connection input format")
        if self.lean_kernel is not None:
            args.append(f"--lean-kernel={self.lean_kernel}")
        if action == "sample":
            if type(shots) is not int or not 1 <= shots <= 1_000_000:
                raise ValueError("shots must be an integer in 1..1000000")
            if type(seed) is not int or not 0 <= seed <= 2**64 - 1:
                raise ValueError("seed must be an integer in 0..2**64-1")
            args.extend([f"--shots={shots}", f"--seed={seed}"])
        result = self._process(args, data)
        try:
            document = _document(result.stdout)
            if (document["format"] != "qleisli.result" or type(document["version"]) is not int
                    or document["version"] != 1
                    or document["command"] != f"interop {action}"
                    or document["outcome"] != ("ok" if result.returncode == 0 else "error")
                    or not isinstance(document["diagnostics"], list)):
                raise ValueError("unexpected result envelope")
            if result.returncode:
                if not document["diagnostics"] or document["result"] is not None:
                    raise ValueError("inconsistent failure envelope")
                if any(not isinstance(d["code"], str) or not isinstance(d["message"], str)
                       for d in document["diagnostics"]):
                    raise ValueError("invalid connection diagnostic")
                raise QleisliError(document["diagnostics"], exit_code=result.returncode)
            if document["diagnostics"]:
                raise ValueError("inconsistent success envelope")
            _validate_result(action, document["result"], shots, seed)
            return document["result"]
        except (ValueError, KeyError, TypeError, UnicodeError, RecursionError) as e:
            raise _error("connection", "invalid Rust connection response") from e

    def from_openqasm(self, source):
        return self._from_openqasm(source, self.edition)

    def _from_openqasm(self, source, edition):
        data = self._call("emit-ir", "qasm", edition=edition, data=_bytes(source, 1 << 20))["text"]
        return Program(self, data.encode("utf-8"), edition)

    def from_ir(self, artifact):
        edition = self.edition
        data = _bytes(artifact, 16 << 20)
        self._call("check", "qirf", edition=edition, data=data)
        return Program(self, data, edition)

    def compile_project(self, path):
        edition = self.edition
        data = self._call("emit-ir", "qli", edition=edition, path=Path(path).resolve())["text"]
        return Program(self, data.encode("utf-8"), edition)

    def from_qir(self, source):
        edition = _checked_edition(self.edition)
        data = _bytes(source, 1 << 20)
        # Use this installation's reader, without adding the caller's cwd to
        # the child's import path. Keep the environment's optional PyQIR extra.
        result = self._process([sys.executable, "-P", str(Path(__file__).with_name("_qir.py").resolve())], data)
        try:
            document = _document(result.stdout)
            if result.returncode:
                raise _error(document["code"], document["message"])
            qasm = document["qasm"]
            if not isinstance(qasm, str):
                raise ValueError("invalid reader output")
        except (ValueError, KeyError, TypeError, UnicodeError, RecursionError) as e:
            raise _error("qir", "QIR reader failed or returned an invalid response") from e
        return self._from_openqasm(qasm, edition)


@dataclass(frozen=True)
class Program:
    client: Client
    artifact: bytes
    edition: str

    def __post_init__(self):
        _checked_edition(self.edition)

    def _call(self, action, **kwargs):
        return self.client._call(action, "qirf", edition=self.edition,
                                 data=_bytes(self.artifact, 16 << 20), **kwargs)

    def check(self):
        return self._call("check")

    def run(self):
        return self._call("run")

    def sample(self, *, shots, seed):
        return self._call("sample", shots=shots, seed=seed)

    def to_openqasm(self):
        return self._call("emit-qasm")["text"]

    def to_qir(self):
        return self._call("emit-qir")["text"]
