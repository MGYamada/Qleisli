"""Verify the installed draft images on a clean native macOS runner.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time

from audit_macos_native import audit
from check_distribution import digest, require
from check_qleisli_sources import file_digest
from check_v032_draft import PACKAGES, SOURCE, api, install_mac, save
from notarize_macos_package import OFFLINE_PROFILE, verify_network_isolation
from rehearse_linux_package import REQUEST, probe_kernel
from rehearse_macos_pkg import inventory

BASELINES = {
    "aarch64-apple-darwin": "f131023429b79462daac141e4c5d256ee01520422acadcc57ebdca44dad78595",
    "x86_64-apple-darwin": "7877e7d1016f0482de6909811f748ac1c370c89d69d7c223ee1ea35a35f17416",
}
ARCH = {"aarch64-apple-darwin": "arm64", "x86_64-apple-darwin": "x86_64"}
OPERATIONS = ("bin/qleisli", "bin/qleisli-kernel")
QASM = b'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit q;\nbit c;\nreset q;\nc = measure q;\n'


def acquire(work, target):
    ident, name, size, sha, _, _ = PACKAGES[target]
    release = json.loads(api("releases/480758404"))
    require(release["id"] == 480758404 and release["target_commitish"] == SOURCE and release["draft"] is True
            and release["tag_name"] == "v0.3.2" and release["published_at"] is None, "wrong draft")
    asset, = [x for x in release["assets"] if x["id"] == ident]
    require(asset["name"] == name and asset["state"] == "uploaded" and asset["size"] == size
            and asset["digest"] == "sha256:" + sha, "unexpected draft asset")
    sums = api("releases/assets/876170992", download=True)
    require(digest(sums) == "a982840e5a1252b18e832381a174adc275baa5e2b61dc74c118f0e82291ce19e"
            and f"{sha}  {name}".encode() in sums.splitlines(), "wrong checksums")
    pkg = api(f"releases/assets/{ident}", download=True)
    require(len(pkg) == size and digest(pkg) == sha, "archive mismatch")
    with (work / name).open("xb") as f:
        f.write(pkg)


def image_name(path, program):
    if path == str(program):
        return "bin/" + program.name
    require(path.startswith("/usr/lib/") and path == os.path.normpath(path) and
            (path == "/usr/lib/dyld" or path.endswith(".dylib")), "unexpected runtime path")
    return path


def executable_start(text, program):
    # Correlate the executable only. Never infer an arbitrary library path from its UUID.
    starts = []
    for row in text.splitlines():
        entry = re.match(r"^__TEXT\s+([0-9a-fA-F]+)-[0-9a-fA-F]+\s+.*\sSM=\S+\s+(.+)$", row.strip())
        if entry and entry.group(2) == str(program):
            starts.append(int(entry.group(1), 16))
    require(len(starts) == 1 and starts[0] > 0, "missing or ambiguous installed executable mapping")
    return starts[0]


def sample_images(text, program, binary_uuid, mapped_start):
    lines = text.split("Binary Images:\n", 1)[1].strip().splitlines()
    paths = {}
    for row in lines:
        if not row.strip():
            continue
        match = re.search(r"<([0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12})> (.+)$", row)
        require(match is not None, "unparsed binary image")
        uuid, path = match.groups()
        # sample may redact the executable's path, including under /Library.
        # Match its LC_UUID and the load address of the exact vmmap path in this PID.
        if uuid.upper() == binary_uuid:
            start = re.match(r"^\s*0x([0-9a-fA-F]+)\s+-", row)
            require(start and int(start.group(1), 16) == mapped_start, "executable mapping differs")
            path = "bin/" + program.name
        else:
            path = image_name(path, program)
        require(path not in paths, "duplicate sampled image")
        paths[path] = uuid.upper()
    require(paths.get("bin/" + program.name) == binary_uuid, "sampled executable UUID changed")
    return paths


def mapped_images(text, program):
    paths, totals = [], []
    for row in text.splitlines():
        row = row.strip()
        if not row.startswith("__TEXT "):
            continue
        if re.match(r"__TEXT\s+[0-9A-Fa-f]+-[0-9A-Fa-f]+\s+", row):
            match = re.search(r"\sSM=\S+\s+(.*)$", row)
            require(match is not None, "unparsed text mapping")
            paths.append(image_name(match.group(1), program))
        else:
            totals.append(row)
    require(len(totals) == 1 and totals[0].split()[-1] == str(len(paths)), "vmmap count mismatch")
    require(len(paths) == len(set(paths)) and "bin/" + program.name in paths, "incomplete text mappings")
    return sorted(paths)


def normalized_rows(mapped, sampled, exe):
    """Retain only OS image names and the reviewed executable, even on a format mismatch."""
    def safe(path):
        if path == str(exe) or (path == "/Users/*/" + exe.name and str(exe).startswith("/Users/")):
            return "bin/" + exe.name
        if re.fullmatch(r"/usr/lib/[a-zA-Z0-9._+/-]+", path) and os.path.normpath(path) == path:
            return path
        return "[unrecognized]"

    regions = []
    for line in mapped.splitlines():
        if line.strip().startswith("__TEXT "):
            suffix = re.search(r"\sSM=\S+\s+(.*)$", line.strip())
            if suffix:
                regions.append(safe(suffix.group(1)))
    images = []
    for line in sampled.split("Binary Images:")[-1].splitlines():
        match = re.search(r"<([a-fA-F0-9-]{36})>\s+(.+)$", line.strip())
        if match:
            images.append([safe(match.group(2)), match.group(1).upper()])
    return dict(text_regions=regions, binary_images=images)


def inspect_process(command, data, root, arch, diagnostics):
    exe = Path(command[0])
    progress = diagnostics["bin/" + exe.name] = {"step": "uuid"}
    uuid = subprocess.check_output(["/usr/bin/dwarfdump", "--uuid", exe], text=True, timeout=30).splitlines()
    require(len(uuid) == 1 and uuid[0].endswith(f" ({arch}) {exe}"), "expected one native image")
    env = dict(HOME=str(root), TMPDIR=str(root), LC_ALL="C", PATH=str(exe.parent))
    with subprocess.Popen(["/usr/bin/sandbox-exec", "-p", OFFLINE_PROFILE, *command], cwd=root,
                          env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            time.sleep(4)
            require(child.poll() is None, "expected a running process before vmmap")
            progress["step"] = "vmmap"
            mapped = subprocess.check_output(["/usr/bin/vmmap", "-w", str(child.pid)], cwd=root,
                                             timeout=45, text=True)
            require(child.poll() is None, "expected a running process before sample")
            progress["step"] = "sample"
            report = root / (exe.name + ".sample")
            subprocess.run(["/usr/bin/sample", str(child.pid), "1", "10", "-file", report],
                           cwd=root, timeout=60, check=True, capture_output=True)
            require(child.poll() is None, "process exited during sampling")
            sampled = report.read_text()
            progress.update(step="parse", **normalized_rows(mapped, sampled, exe))
            mappings = mapped_images(mapped, exe)
            start = executable_start(mapped, exe)
            images = sample_images(sampled, exe, uuid[0].split()[1].upper(), start)
            require(sorted(images) == mappings, "tools disagree on loaded images")
            require({"/usr/lib/dyld", "/usr/lib/libSystem.B.dylib"} <= images.keys(), "missing runtime")
            progress["step"] = "response"
            stdout, stderr = child.communicate(data, timeout=90)
            require(child.returncode == 0 and not stderr, "process failed after observation")
            progress["step"] = "observed"
            return subprocess.CompletedProcess(command, child.returncode, stdout, stderr), dict(
                sample=images, vmmap=mappings, executable_address_matched=True)
        finally:
            if child.poll() is None:
                child.kill()


def observe(payload, target, repo, diagnostics):
    _, _, _, sha, cli, kernel = PACKAGES[target]
    require("GH_TOKEN" not in os.environ and ARCH[target] == platform.machine(), "wrong environment")
    policy = dict(format="qleisli.macos-native-baseline", version=1, target=target, minimum_macos="15.0",
                  gmp=None, os_libraries=["/usr/lib/dyld", "/usr/lib/libSystem.B.dylib",
                                          "/usr/lib/libc++.dylib", "/usr/lib/libiconv.2.dylib"])
    before = inventory(payload)
    require([before[p]["sha256"] for p in OPERATIONS] == [cli, kernel], "different signed pair")
    graph = audit(payload, json.dumps(policy).encode(), BASELINES[target])
    network = verify_network_isolation()
    observations = {}
    with tempfile.TemporaryDirectory() as work:
        def probe(_, command, *, input):
            proc, observations[OPERATIONS[1]] = inspect_process(command, input, Path(work), ARCH[target], diagnostics)
            return proc

        context = probe_kernel(payload / OPERATIONS[1], "0.3.2", (repo / REQUEST).read_bytes(), probe)
        command = [payload / OPERATIONS[0], "interop", "check", "-", "--input=qasm", "--edition=2026"]
        res, observations[OPERATIONS[0]] = inspect_process(command, QASM, Path(work), ARCH[target], diagnostics)
        response = json.loads(res.stdout)
        require(response["outcome"] == "ok" and not response["diagnostics"] and
                response["result"]["checker_path"] == str(payload / OPERATIONS[1]), "unexpected interop reply")
    require(inventory(payload) == before, "payload changed")
    return dict(source=SOURCE, target=target, package_sha256=sha, static=graph, network=network,
                version=platform.mac_ver()[0], arch=platform.machine(), observations=observations, kernel=context,
                build=subprocess.check_output(["/usr/bin/sw_vers", "-buildVersion"], text=True).strip(),
                scope="Input-wait snapshots only. OS services and transient loads outside observation.")


if __name__ == "__main__":
    action, folder, target = sys.argv[1:]
    work = Path(folder).resolve(strict=True)
    require(target in ARCH and platform.machine() == ARCH[target] and
            platform.mac_ver()[0].startswith("15."), "expected native macOS 15")
    if action == "acquire":
        acquire(work, target)
    else:
        require(action == "install" and "GH_TOKEN" not in os.environ, "invalid operation")
        pkg = work / PACKAGES[target][1]
        require(file_digest(pkg) == PACKAGES[target][3], "archive changed")
        prefix = install_mac(work, target, pkg)
        diagnostics = {}
        try:
            result = observe(prefix, target, Path.cwd(), diagnostics)
        except Exception as error:
            save(work / "images.json", dict(source=SOURCE, target=target, package_sha256=PACKAGES[target][3],
                                            failure=type(error).__name__, partial=diagnostics))
            raise
        save(work / "images.json", result)
