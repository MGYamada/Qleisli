"""Observe only the paired Mac processes launched by these first-use checks.

Discard stacks, addresses and PIDs. Match the OS images in the two independent
inventories to the active platform before retaining names, UUIDs and edges.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import ctypes
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import tempfile
import time
from uuid import UUID

from audit_macos_native import DYLD, audit, os_name
from check_release_ready import require
from rehearse_macos_pkg import CHECKER, CLI, first_use
from v034_companion import encode, pin
from v034_transfer import digest

DIRECT = (DYLD, "/usr/lib/libSystem.B.dylib", "/usr/lib/libc++.dylib", "/usr/lib/libiconv.2.dylib")
SYSTEM = {"PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "LC_ALL": "C"}


def system_path(path):
    require(os_name(path) and path.startswith("/usr/lib/") and (path == DYLD or path.endswith(".dylib")),
            "unexpected non-system runtime dependency")
    return path


def command(*args, timeout=30):
    return subprocess.check_output(args, timeout=timeout, env=SYSTEM, text=True, stderr=subprocess.PIPE)


def uuid(value):
    return str(UUID(value)).upper()


def mappings(text, program):
    rows, totals = {}, []
    for line in (s.strip() for s in text.splitlines()):
        if not line.startswith("__TEXT "):
            continue
        match = re.fullmatch(r"__TEXT\s+([\da-fA-F]+)-[\da-fA-F]+\s+.*\bSM=\S+\s+(.+)", line)
        if match is None:
            totals.append(line.split()[-1])
            continue
        path = match[2]
        if path != str(program):
            system_path(path)
        require(path not in rows and int(match[1], 16) > 0, "ambiguous text image")
        rows[path] = int(match[1], 16)
    require(totals == [str(len(rows))] and str(program) in rows, "incomplete text map")
    return rows


def executable_spelling(path, program):
    # sample may redact intermediate components of the process image.
    # Only vmmap and proc_pidpath supply the actual executable path.
    if path == str(program):
        return True
    if str(program).startswith("/Users/"):
        return path == "/Users/*/" + program.name
    if not re.fullmatch(r"/Library/Qleisli/[0-9]+\.[0-9]+\.[0-9]+/bin", str(program.parent)):
        return False
    return (program.name in {Path(CLI).name, Path(CHECKER).name}
            and path in {"/Library/Qleisli/*/" + program.name, "/Library/*/" + program.name})


def correlate(text, program, expected_id, mapped):
    blocks = text.split("Binary Images:\n")
    require(len(blocks) == 2, "missing native image section")
    result = {}
    for line in blocks[-1].strip().splitlines():
        match = re.fullmatch(r"\s*0x([a-fA-F0-9]+)\s+-\s+0x[a-fA-F0-9]+\s+.+<([a-fA-F0-9-]{36})>\s+(/.*)",
                             line.rstrip())
        require(match, "unrecognised sampled image")
        identifier, path = uuid(match[2]), match[3]
        # A redacted spelling still requires the same mapped start address
        # and the LC_UUID of the installed architecture.
        if executable_spelling(path, program):
            path = str(program)
            require(identifier == expected_id, "wrong executable UUID")
        else:
            system_path(path)
        require(path not in result and path in mapped and int(match[1], 16) == mapped[path],
                "sample and text mapping disagree")
        result[path] = identifier
    require(set(mapped) == set(result) and {str(program), DYLD, DIRECT[1]} <= set(result),
            "incomplete native image set")
    return result


def process_path(api, pid):
    data = ctypes.create_string_buffer(4096)
    if api.proc_pidpath(pid, data, len(data)) <= 0:
        return None
    return Path(os.fsdecode(data.value))


def children(api, parent):
    if parent.poll() is not None:
        return []
    found = (ctypes.c_int * 32)()
    length = api.proc_listchildpids(parent.pid, found, ctypes.sizeof(found))
    require(0 <= length < ctypes.sizeof(found), "could not bind the paired checker process")
    return [pid for pid in found if pid > 0]


def observe(api, parent, pid, binary, work):
    def check():
        require(parent.poll() is None and (pid == parent.pid or pid in children(api, parent))
                and process_path(api, pid) == binary, "expected a live paired image")
    check()
    identities = command("/usr/bin/dwarfdump", "--uuid", binary).splitlines()
    require(len(identities) == 1 and identities[0].endswith(f" ({platform.machine()}) {binary}"),
            "wrong Mach-O slice")
    identity = uuid(identities[0].split()[1])
    check()
    regions = mappings(command("/usr/bin/vmmap", "-w", str(pid)), binary)
    check()
    report = work / (binary.name + ".sample")
    command("/usr/bin/sample", str(pid), "1", "10", "-file", report)
    check()
    return correlate(report.read_text(), binary, identity, regions)


def capture(prefix, argv, options):
    cli, checker = prefix / CLI, prefix / CHECKER
    env = options["env"]
    require(argv[0] == cli and argv[1] in ("check", "run", "sample")
            and set(env) == {"PATH", "TMPDIR", "LC_ALL", "HOME"} and env["PATH"] == str(prefix / "bin"),
            "unexpected first-use command or environment")
    api = ctypes.CDLL("/usr/lib/libproc.dylib")
    api.proc_pidpath.argtypes = api.proc_listchildpids.argtypes = (ctypes.c_int, ctypes.c_void_p, ctypes.c_int)
    observations, workers_seen = {}, set()
    with tempfile.TemporaryDirectory(prefix="first-use-") as folder, subprocess.Popen(
            argv, cwd=options["cwd"], env=env, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            deadline = time.monotonic() + 25
            while proc.poll() is None and time.monotonic() < deadline:
                workers = [pid for pid in children(api, proc)
                           if pid not in workers_seen and process_path(api, pid) == checker]
                if not workers:
                    time.sleep(0.001)
                    continue
                workers_seen.update(workers)
                if len(workers_seen) == 1:
                    # The CLI closes the initial framing probe immediately.
                    continue
                # Pause only our own CLI. A one-shot context probe will exit
                # while the request stream worker remains waiting for a frame.
                proc.send_signal(signal.SIGSTOP)
                try:
                    time.sleep(0.15)
                    live = [pid for pid in children(api, proc) if pid in workers and process_path(api, pid) == checker]
                    if not live:
                        continue
                    require(len(live) == 1, "ambiguous stream worker")
                    child = live[0]
                    observations[CHECKER] = observe(api, proc, child, checker, Path(folder))
                    observations[CLI] = observe(api, proc, proc.pid, cli, Path(folder))
                    require(child in children(api, proc) and process_path(api, child) == checker,
                            "worker changed during observation")
                    break
                finally:
                    if proc.poll() is None:
                        proc.send_signal(signal.SIGCONT)
        finally:
            try:
                stdout, stderr = proc.communicate(timeout=90)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.communicate()
                raise
    require(observations and proc.returncode == 0 and not stderr, f"first-use probe failed for {argv[1]}: status {proc.returncode}, "
            f"{len(workers_seen)} checkers seen, {len(observations)} image sets, {len(stderr)} diagnostic bytes")
    normal = subprocess.run(argv, **options)
    require(normal.returncode == 0 and not normal.stderr and normal.stdout == stdout,
            "unobserved first use disagrees with observed execution")
    example = Path(argv[2]).relative_to(options["cwd"]).parts
    require(example in (("first-qubit", "src"), ("bell",)), "unexpected first-use input")
    return normal, dict(operation=argv[1], example=example[0], stdout_sha256=pin(stdout),
                        distinct_checker_processes=len(workers_seen), images=observations)


def dependency_rows(text, expected, machine):
    result = {}
    item = None
    for line in text.splitlines():
        if not line.strip():
            continue
        heading = re.fullmatch(r"(/.*) \[(\S+)\]:", line)
        if heading:
            name, arch = heading.groups()
            require(name in expected, "unselected system image")
            item = None
            if arch.startswith(machine):
                item = {"arch": arch, "dependencies": []}
                result.setdefault(name, []).append(item)
            continue
        if item is None:
            continue
        row = line.strip()
        if row in ("-uuid:", "-linked_dylibs:", "-dependents:") or row.startswith("attributes "):
            continue
        if "/" not in row:
            require("uuid" not in item, "unexpected dyld report")
            item["uuid"] = uuid(row)
            continue
        flags, _, rest = row.partition("/")
        path, attributes = "/" + rest, flags.strip()
        require(os_name(path), "non-platform dependency of an OS image")
        item["dependencies"].append(dict(attributes=attributes, path=path))
    require(set(result) == set(expected), "unresolved system image")
    return result


def resolve_system(observed):
    images = {}
    pending = {system_path(name) for name in observed} | set(DIRECT)
    while pending:
        require(len(images) + len(pending) <= 512, "unexpected system dependency count")
        batch = sorted(pending)[:100]
        raw = command("/usr/bin/xcrun", "dyld_info", "-uuid", "-dependents", *batch, timeout=90)
        parsed = dependency_rows(raw, batch, platform.machine())
        pending.difference_update(batch)
        for name, choices in parsed.items():
            selected = [entry for entry in choices if name not in observed or entry["uuid"] == observed[name]]
            require(len(selected) == 1, "ambiguous or unverified platform image: " + name)
            images[name] = selected[0]
            for edge in selected[0]["dependencies"]:
                # Unloaded weak and lazy OS edges can refer to absent optional images.
                path = edge["path"]
                edge["observed"] = path in observed
                optional = any(k in edge["attributes"] for k in ("weak", "lazy", "delay"))
                if path not in images and (path in observed or not optional):
                    pending.add(path)
        pending.difference_update(images)
    return images


def audit_first_use(prefix, target):
    baseline = encode(dict(format="qleisli.macos-native-baseline", version=1, target=target, gmp=None,
                           minimum_macos="15.0", os_libraries=list(DIRECT)))
    static = audit(prefix, baseline, digest(baseline))
    observations = []
    def runner(argv, **kwargs):
        proc, row = capture(prefix, argv, kwargs)
        observations.append(row)
        return proc
    operations = first_use(prefix, runner=runner)
    pairs = {(row["example"], row["operation"]) for row in observations}
    require(len(observations) == 6 and pairs == {(e, op) for e in ("first-qubit", "bell")
                                                  for op in ("check", "run", "sample")}, "incomplete first use")
    os_images = {}
    for row in observations:
        for rel, actual in row["images"].items():
            app = str(prefix / rel)
            for path, identifier in actual.items():
                if path != app:
                    require(os_images.setdefault(path, identifier) == identifier, "OS image changed")
            available = set(actual.values())
            require(len(available) == len(actual), "duplicate mapped image identity")
    closure = resolve_system(os_images)
    for row in observations:
        for rel, actual in row["images"].items():
            for edge in static["images"][rel]["dependencies"]:
                require(closure[edge["resolved"]]["uuid"] in actual.values(), "declared OS library not observed")
    return dict(first_use=operations, native=static, observed=observations, os_libraries=closure)
