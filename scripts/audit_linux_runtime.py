"""Observe native files during a trusted package's first use.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess

from audit_linux_native import ELF_MAGIC, EXECUTABLES, file_record
from check_distribution import require

NETNS = re.compile(r"net:\[[0-9]+\]")
EXEC = re.compile(r'execve\("(/[^"\\]+)", .*\)')
MMAP = re.compile(r"mmap\([^,]+, [^,]+, ([^,]+), ([^,]+), (.+), [^,]+\)")
FILE_DESCRIPTOR = re.compile(r"[0-9]+<(/[^<>\\]+)>")


def add_network_arguments(parser):
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--online-netns", help="original /proc/self/ns/net before entering the offline namespace")
    mode.add_argument("--online-first-use", action="store_true",
                      help="record a separate first-use run on a networked host")


def offline_network(online_netns):
    current = os.readlink("/proc/self/ns/net")
    require(NETNS.fullmatch(online_netns) and NETNS.fullmatch(current) and current != online_netns,
            "run inside a fresh network namespace and supply the original namespace")
    interfaces = sorted(name for _, name in socket.if_nameindex())
    require(interfaces == ["lo"], f"offline namespace must have only loopback: {interfaces}")
    return dict(original_namespace=online_netns, rehearsal_namespace=current, interfaces=interfaces)


def network_snapshot(online_netns):
    if online_netns is not None:
        return offline_network(online_netns)
    current = os.readlink("/proc/self/ns/net")
    interfaces = sorted(name for _, name in socket.if_nameindex())
    require(NETNS.fullmatch(current) and any(name != "lo" for name in interfaces),
            "online first use requires a host network interface beyond loopback")
    return dict(rehearsal_namespace=current, interfaces=interfaces)


def trace_paths(rows):
    executed, mapped = set(), set()
    for row in rows:
        if row.startswith(("--- ", "+++ ")):
            continue
        require("\n" not in row and re.fullmatch(r"[\x20-\x7e]+", row),
                f"cannot read strace output: {row!r}")
        call, separator, result = row.rpartition(" = ")
        # strace aligns return values after the closing parenthesis.
        call = call.rstrip()
        require(separator and call.endswith(")"), f"incomplete syscall trace: {row!r}")
        if result.startswith("-1 "):
            continue
        if call.startswith(("execve(", "execveat(")):
            match = EXEC.fullmatch(call)
            require(result == "0" and match, f"cannot identify executed file: {row!r}")
            executed.add(match[1])
        else:
            match = MMAP.fullmatch(call)
            require(re.fullmatch(r"0x[0-9a-f]+", result) and match, f"cannot read memory mapping: {row!r}")
            protection, flags, descriptor = match.groups()
            if "PROT_EXEC" in protection.split("|") and "MAP_ANONYMOUS" not in flags.split("|"):
                file = FILE_DESCRIPTOR.fullmatch(descriptor)
                require(file, f"cannot identify file mapped executable: {row!r}")
                mapped.add(file[1])
    return executed, mapped


class RuntimeAudit:
    def __init__(self, payload, startup, policy, work, online_netns):
        self.strace = shutil.which("strace")
        require(self.strace, "strace with --kill-on-exit is required to audit first use")
        self.strace = Path(self.strace).resolve(strict=True)
        self.network = network_snapshot(online_netns)
        self.network_before = online_netns
        self.payload = payload
        self.work = work
        self.operations = {}
        self.executables = {str(payload / name) for name in EXECUTABLES}
        self.identities = {entry["path"]: dict(entry, location="os-baseline")
                           for entry in policy["os_libraries"].values()}
        self.identities.update({str(payload / name): dict(path=name, sha256=startup["files"][name]["sha256"],
                                                         location="payload")
                                for name in startup["declared_images"]})

    def bind(self, path):
        require(path in self.identities, f"runtime native file is outside the payload and reviewed OS baseline: {path}")
        identity = self.identities[path]
        file = Path(path)
        require(file.resolve(strict=True) == file, f"runtime file no longer has its observed path: {path}")
        record, magic = file_record(file)
        require(magic == ELF_MAGIC and record["sha256"] == identity["sha256"],
                f"runtime file bytes differ from the reviewed identity: {path}")
        return identity

    def __call__(self, operation, command, **options):
        require(operation not in self.operations, f"repeated first-use operation: {operation}")
        require(network_snapshot(self.network_before) == self.network, "first-use network namespace changed")
        trace = self.work / f"trace-{operation}"
        result = subprocess.run([self.strace, "--kill-on-exit", "-qq", "-ff", "-yy", "-s", "4096",
                                 "-e", "trace=execve,execveat,mmap", "-o", trace, "--", *command], **options)
        executed, mapped = set(), set()
        for log in sorted(trace.parent.glob(f"{trace.name}.*")):
            ran, loaded = trace_paths(log.read_text(encoding="ascii").splitlines())
            executed.update(ran)
            mapped.update(loaded)
        require(str(command[0]) in executed and mapped, f"incomplete native runtime observation for {operation}")
        require(executed <= self.executables, f"unexpected subprocess executable for {operation}: "
                f"{sorted(executed - self.executables)}")
        self.operations[operation] = dict(executed=[self.bind(path) for path in sorted(executed)],
                                          mapped=[self.bind(path) for path in sorted(mapped)])
        return result

    def report(self):
        require(network_snapshot(self.network_before) == self.network, "first-use network namespace changed")
        mode = "online" if self.network_before is None else "offline"
        return dict(format=f"qleisli.linux-{mode}-runtime-observation", version=1, network=self.network,
                    operations=dict(self.operations))
