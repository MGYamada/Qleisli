#!/usr/bin/env python3
"""Exercise the GNU candidate and source qlirgo on three independent test runners.

Synthetic acquisition, issuance and time authority. No promotion, registry,
installer binding or official qualification. Never export the executable files.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import contextlib
import fcntl
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import measure_v033_companion as measure
import v033_pair_fixture as fx
import verify_v033_acquisition as acq
from audit_linux_native import file_record, inventory, read_policy
from audit_linux_runtime import network_snapshot, trace_paths
from check_distribution import read_archive, extract_checked, require
from v033_pair_fixture import enc, put, sha

CASES = ("online", "fresh_offline", "replay")
ARCHIVES = dict(upstream_asset="upstream.archive", companion_asset="companion.archive", support_crate="support.crate")
CHANNELS = ("receipt", "doctor", "check")


def original_zip(blob):
    require(len(blob) == 43429367 and sha(blob) == fx.UPSTREAM_ZIP, "unexpected build ZIP")
    with ZipFile(io.BytesIO(blob)) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate ZIP entry")
        policy = z.read("evidence/ubuntu-baseline.json")
        read_policy(policy, fx.BASELINE)
        asset = z.read("output/qleisli-0.3.3-x86_64-unknown-linux-gnu.tar.gz")
        require(measure.identity(asset) == fx.INPUTS["upstream_asset"], "unexpected package")
        return asset, policy


def files(folder, mode, outputs):
    for field in CHANNELS:
        name = mode.replace("_", "-") + "-" + field + ".json"
        put(folder / name, outputs[field].encode())


def evidence(mode, prior, snap, rev, info):
    require(prior["context"] == info and prior["case"] == mode and prior["authority"] is False,
            "different workflow, case or authority")
    received = prior["strings"]
    control = prior["control"]
    receipt = json.loads(received["receipt"])
    result = prior["observation"]
    require(control["pass"]["kind"] == mode and sha(enc(control)) == result["control_sha256"],
            "unexpected control")
    require(result["receipt_sha256"] == sha(received["receipt"].encode()), "changed receipt")
    op = {"replay": control["pass"]["issued_sha256"]} if mode == "replay" else mode
    require(set(received) == set(CHANNELS) and receipt["run"] == op, "wrong result channels or run")
    require(all(receipt[k + "_sha256"] == sha(received[k].encode()) for k in ("doctor", "check")),
            "changed first-use results")
    require(receipt["subject"]["input_id"] == sha(enc(snap)) and
            receipt["revocations_sha256"] == sha(enc(rev)), "different snapshot or revocations")
    require(control["environment_id"] == receipt["environment_id"] and
            receipt["acquired_at"] == control["acquired_at"] <= receipt["verified_at"] < snap["expires_at"],
            "trial environment or timestamp")
    require(prior["offline_before_unpack"] == (mode != "online") and
            (prior["network"]["interfaces"] == ["lo"]) == (mode != "online"), "wrong network state")
    require(result["trial_only"] is True and result["release_authority"] is False and
            prior["preparation_sha256"] == fx.PREPARATION, "wrong experiment scope")
    return dict(environment_id=receipt["environment_id"], acquired_at=receipt["acquired_at"],
                verified_at=receipt["verified_at"], receipt_sha256=result["receipt_sha256"])


def examine(work, snap, rev, request, *, accept=True):
    reviewer = work / "target/release/examples/review_pair_trial"
    require(measure.tool_identity(reviewer) == fx.REVIEWER, "different reviewer")
    dest = work / "review"
    body = enc(dict(**fx.common(snap, rev), schema=1, product_version="0.3.3", review=request))
    (dest / "review.json").write_bytes(body)
    result = subprocess.run([reviewer, dest, sha(body)], cwd=dest, timeout=90, capture_output=True,
                            env=dict(PATH=str(work / "empty"), HOME=str(work / "home"), LC_ALL="C"))
    if accept:
        require(result.returncode == 0 and not result.stderr, "review refused: " + result.stderr.decode()[:256])
    else:
        require(result.returncode != 0 and not result.stdout and result.stderr, "altered evidence accepted")
    return result.stdout


def draft(work, state, snap, rev, info):
    review = work / "review"
    review.mkdir()
    for name in ("snapshot", "compatibility", "revocations"):
        shutil.copyfile(state / (name + ".json"), review / (name + ".json"))
    inputs = {}
    for first in CASES[:2]:
        raw = acq.bounded(work / "incoming" / first / "result.json")
        row = json.loads(raw)
        require(enc(row) == raw, "review input encoding")
        inputs[first] = evidence(first, row, snap, rev, info)
        files(review, first, row["strings"])
    request = dict(kind="draft", **inputs, issued_at=int(time.time()))
    issued = examine(work, snap, rev, request)
    require(issued == examine(work, snap, rev, request), "draft was not repeatable")
    put(review / "issued.json", issued)
    put(state / "issued.json", issued)
    put(work / "draft-review.json", enc(request))
    return issued


def select(args, info):
    work = args.work
    require(sha((ROOT / "release/v0.3.3-requirements.json").read_bytes()) == fx.CRITERIA and
            sha((ROOT / "release/v0.3.3-requirements-approval.json").read_bytes()) == fx.APPROVAL,
            "wrong requirements or approval")
    packet = fx.verify_seed(acq.bounded(work / "input/seed.json"), args.pin, info)
    snap, rev = packet["snapshot"], packet["revocations"]
    for name in ("pass", "empty", "observation"):
        (work / name).mkdir(mode=0o700)
    state = work / "pass/records"
    state.mkdir()
    for name, obj in (("snapshot", snap), ("compatibility", fx.COMPATIBLE), ("revocations", rev)):
        put(state / (name + ".json"), enc(obj))
    measured = measure.measure(args, prepare_only=True)
    require(sha(enc(measured)) == fx.PREPARATION and measured["executables"] ==
            {k: snap["executables"][k] for k in measure.TOOLS}, "source companion differs from the two prior builds")
    put(work / "measured.json", enc(measured))
    package, policy = original_zip((work / "archive.zip").read_bytes())
    put(work / "policy-gnu.json", policy)
    put(state / "upstream.archive", package)
    put(state / "companion.archive", (work / "source-tools.tar").read_bytes())
    with ZipFile(work / "support.zip") as z:
        put(state / "support.crate", z.read("maintained-support/package-target/package/" + measure.CRATE))
    issuer = {k: packet[k] for k in ("policy", "signature", "public")}
    if args.case == "replay":
        issued = draft(work, state, snap, rev, info)
        issuer = fx.disposable(snap, rev, issued)
        require(issuer["public"] != packet["public"], "expected a separate disposable replay key")
    cert = work / "acquisition"
    cert.mkdir()
    pin = put(cert / "policy.json", enc(issuer["policy"]))
    put(cert / "issuer.pub", issuer["public"].encode("ascii"))
    put(cert / "test.sig", issuer["signature"].encode("ascii"))
    inputs = SimpleNamespace(policy=cert / "policy.json", policy_sha256=pin, key=cert / "issuer.pub",
                             signature=cert / "test.sig", records=state, upstream=state / "upstream.archive",
                             companion=state / "companion.archive", support=state / "support.crate")
    observed = acq.verify(inputs)
    require(observed["source_commit"] == fx.SOURCE and observed["requirements_sha256"] == fx.CRITERIA and
            observed["format"] == "qleisli.v033-acquisition-input" and observed["os_abi"] == fx.ABI,
            "different acquisition")
    # Exercise the candidate entry point separately before disconnecting.
    cmd = [sys.executable, "-B", args.product / "scripts/verify_v033_acquisition.py"]
    for name, value in vars(inputs).items():
        cmd.extend(["--" + name.replace("_", "-"), value])
    got = subprocess.run(cmd, cwd=work, capture_output=True, check=True, timeout=90,
                         env=dict(HOME=str(work / "home"), PATH="/usr/bin:/bin", LC_ALL="C"))
    verified = json.loads(got.stdout)
    require(verified["acquired_at"] >= observed["acquired_at"] and
            observed | {"acquired_at": verified["acquired_at"]} == verified, "candidate entry point mismatch")
    put(cert / "checked.json", enc(verified))
    put(cert / "binding.json", enc(issuer))
    print("Acquired three pinned inputs with disposable fixture trust", args.case, args.pin)

TOOLS = ("qlilint", "qlifmt", "qlidoc")
SLOT = re.compile(r"^/proc/[1-9]\d*/fd/[1-9]\d*$")
SNAPSHOT = "/memfd:qlirgo-tool (deleted)"


def exited(proc):
    # The kernel can revoke access to /proc/<pid>/fd before removing the PID.
    # A live process with inaccessible observations remains an error.
    for _ in range(5):
        try:
            row = (proc / "stat").read_text().rsplit(") ", 1)[-1]
        except (FileNotFoundError, ProcessLookupError):
            return True
        if row.split()[0] in ("X", "Z"):
            return True
        time.sleep(0.001)
    return False


def sample(tracer_pid, executable, held, stack):
    """Observe only direct, known qlirgo children of our tracer."""
    children = Path(f"/proc/{tracer_pid}/task/{tracer_pid}/children")
    try:
        roots = children.read_text().split()
    except (FileNotFoundError, ProcessLookupError):
        return
    for pid in roots:
        proc = Path("/proc") / pid
        try:
            if os.readlink(proc / "exe") != str(executable):
                continue
            names = list((proc / "fd").iterdir())
        except (FileNotFoundError, ProcessLookupError):
            continue
        except PermissionError:
            if exited(proc):
                continue
            raise
        for slot in names:
            if slot.name in {"0", "1", "2"}:
                continue
            try:
                if os.readlink(slot) != SNAPSHOT:
                    continue
                st = slot.stat()
                key = (st.st_dev, st.st_ino)
                if key not in held:
                    require(len(held) < 3, "unexpected extra snapshots")
                    fd = os.open(slot, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
                    stack.callback(os.close, fd)
                    item = os.fstat(fd)
                    if (item.st_dev, item.st_ino) != key or os.readlink(f"/proc/self/fd/{fd}") != SNAPSHOT:
                        continue
                    held[key] = (fd, {})
                fd, seen = held[key]
                seals = fcntl.F_SEAL_SEAL | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_WRITE
                if fcntl.fcntl(fd, fcntl.F_GET_SEALS) & seals != seals:
                    continue
                before = time.time_ns() // 1000
                current = slot.stat()
                if (current.st_dev, current.st_ino) == key:
                    window = seen.setdefault(str(slot), [time.time_ns() // 1000, before])
                    window[1] = before
            except (FileNotFoundError, ProcessLookupError):
                continue
            except PermissionError:
                if exited(proc):
                    break
                raise


def observe(command, area, env, executable):
    with contextlib.ExitStack() as stack:
        out, err = [stack.enter_context(tempfile.TemporaryFile(dir=area)) for _ in range(2)]
        deadline = time.monotonic() + 120
        held = {}
        with subprocess.Popen(command, cwd=area, env=env, stdout=out, stderr=err) as tracer:
            try:
                while tracer.poll() is None:
                    require(time.monotonic() < deadline, "trace timeout")
                    sample(tracer.pid, executable, held, stack)
                    time.sleep(0.0005)
            finally:
                if tracer.poll() is None:
                    tracer.kill()
        captures = []
        for fd, windows in held.values():
            size = os.fstat(fd).st_size
            require(windows and 0 < size <= 24 << 20, "unsealed or oversized snapshot")
            data = os.pread(fd, size, 0)
            require(len(data) == size and data[:4] == b"\x7fELF", "unexpected snapshot contents")
            captures.append((windows, measure.identity(data)))
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(command, tracer.returncode, out.read(), err.read()), captures


def match_sealed(events, captures, executable, allowed, expected):
    require(len(events) == len(captures) == (3 if expected else 0),
            "incomplete sealed tool observations " + str((len(events), len(captures), expected)))
    matched = {}
    for name, (stamp, path, call) in zip(TOOLS, sorted(events)):
        require(SLOT.fullmatch(path) and
                call.startswith(f'execve("{path}", ["{path}", "--version", "--format=json"], '),
                "unexpected descriptor launch")
        identity = allowed[str(executable.with_name(name))]
        seen = [periods[path] for periods, obj in captures if obj == identity and path in periods]
        require(len(seen) == 1 and seen[0][0] < stamp < seen[0][1],
                "missing sealed image across execve: " + str((name, stamp, seen)))
        matched[name] = dict(image=identity, sealed_from_us=seen[0][0], exec_us=stamp, sealed_until_us=seen[0][1])
    return matched


def timed(lines):
    output, events = [], []
    for line in lines:
        raw, row = line.split(maxsplit=1)
        require(re.fullmatch(r"[0-9]+\.[0-9]{6}", raw), "missing strace timestamp")
        if row.startswith('execve("/proc/') and row.endswith(" = 0"):
            events.append((int(raw.replace(".", "")), row.split('"', 2)[1], row))
        output.append(row)
    return output, events


def image_id(path):
    row, magic = file_record(path)
    require(magic == b"\x7fELF" and row["mode"] == 0o755 and path.resolve(strict=True) == path,
            "unexpected installed image")
    return dict(bytes=row["size"], sha256="sha256:" + row["sha256"])


def inspect_command(area, label, command, env, allowed, libraries, *, ok=True):
    output = area / ("trace-" + label)
    tracer = Path(shutil.which("strace")).resolve(strict=True)
    p, captures = observe([tracer, "--kill-on-exit", "-ttt", "-ff", "-qq", "-yy", "-s", "4096", "-e",
                        "trace=execve,execveat,mmap,socket,connect", "-o", output, "--", *command],
                          area, env, command[0])
    ran, mapped, events = set(), set(), []
    for path in sorted(area.glob(output.name + ".*")):
        lines, launches = timed(path.read_text(encoding="ascii").splitlines())
        events.extend(launches)
        calls = [x for x in lines if x.startswith(("socket(", "connect("))]
        require(all("AF_INET" not in x for x in calls), "unexpected IP socket or connect")
        ex, libs = trace_paths([r for r in lines if not r.startswith(("socket(", "connect("))])
        ran.update(ex)
        mapped.update(libs)
    sealed = match_sealed(events, captures, command[0], allowed, label == "trial")
    ran -= {path for _, path, _ in events}
    require(str(command[0]) in ran and ran <= allowed.keys() and mapped and mapped <= libraries.keys(),
            "unexpected executable or mapping: " + str([sorted(ran), sorted(mapped)]))
    for exe in ran:
        require(image_id(Path(exe)) == allowed[exe], "changed executable")
    for lib in mapped:
        path = Path(lib)
        require(path.resolve(strict=True) == path and sha(path.read_bytes()) == "sha256:" + libraries[lib],
                "changed OS dependency")
    require(p.returncode == (0 if ok else 1), "unexpected trial result " + label + " " +
            (p.stderr + p.stdout)[:384].decode(errors="replace"))
    doc = json.loads(p.stdout)
    require(doc["command"] == command[1] and doc["version"] == 2, "wrong command envelope")
    if ok:
        require(doc["outcome"] == "ok" and not p.stderr, "unexpected command failure")
    else:
        require(doc["result"] is None and doc["diagnostics"][0]["id"] == "pair_qualification"
                and ran == {str(command[0])}, "negative case used a fallback")
    return doc, dict(executed=sorted(ran), mapped=sorted(mapped), sealed=sealed, ip_attempts=0)


def result_checks(row, snap):
    result = row["strings"]
    receipt = json.loads(result["receipt"])
    require(acq.trial_subject(snap) == (receipt["subject"]["upstream_id"], receipt["subject"]["companion_id"]),
            "trial subject binding")
    checks = json.loads(result["doctor"])["checks"]
    require([r["name"] for r in checks] == [*TOOLS, "native_checker"], "unexpected doctor tool set")
    for name, item in zip(TOOLS, checks):
        require(item["status"] == "ready" and item["tool"]["executable_sha256"] ==
                row["traces"]["trial"]["sealed"][name]["image"]["sha256"] == snap["executables"][name]["sha256"],
                "running snapshot differs from measured payload")
    calls = {}
    for name in ("doctor", "check"):
        q = json.loads(result[name])["qualification"]
        require(q["checker_sha256"] == snap["executables"]["kernel"]["sha256"] and q["native_requests"] > 0,
                "missing checked work")
        calls[name] = q["native_requests"]
    return calls


def replay_review(work, snap, rev, row, observed):
    review = work / "review"
    files(review, "replay", row["strings"])
    issued = acq.bounded(review / "issued.json")
    request = dict(kind="replay", issued_sha256=sha(issued), replay=observed)
    result = examine(work, snap, rev, request)
    require(result == acq.bounded(review / "replay-receipt.json"), "offline reviewer mismatch")
    changes = []
    for name in ("replay-doctor", "replay-check", "issued"):
        path = review / (name + ".json")
        before = acq.bounded(path)
        try:
            path.write_bytes(before + b" ")
            examine(work, snap, rev, request, accept=False)
            changes.append(name)
        finally:
            path.write_bytes(before)
    require(examine(work, snap, rev, request) == result, "review results changed")
    return dict(draft=json.loads(acq.bounded(work / "draft-review.json")), draft_bytes=issued.decode(),
                replay=request, receipt_sha256=sha(result), refused=changes, official=False)


def trial(args, info):
    mode = args.case
    require((mode == "online") == (args.online_netns is None), "wrong network selection")
    network = network_snapshot(args.online_netns)
    work = args.work
    area = work / "pass"
    state = area / "records"
    packet = fx.verify_seed(acq.bounded(work / "input/seed.json"), args.pin, info)
    snap, rev = packet["snapshot"], packet["revocations"]
    acquired = json.loads(acq.bounded(work / "acquisition/checked.json"))
    binding = json.loads(acq.bounded(work / "acquisition/binding.json"))
    issued = acq.bounded(state / "issued.json") if mode == "replay" else None
    key = binding["public"].encode("ascii")
    chosen = fx.policy(snap, rev, key, issued)
    require(binding["policy"] == chosen and acquired["policy_sha256"] == sha(enc(chosen)) and
            all(acquired[k] == v for k, v in chosen.items()), "wrong acquisition metadata")
    require(mode == "replay" or binding["public"] == packet["public"], "changed fixture authority")
    acq.verify_statement(acq.NAMESPACE, key, binding["signature"].encode("ascii"),
                         acq.statement(enc(chosen), enc(snap), enc(rev)))
    require(sha(acq.bounded(work / "measured.json")) == fx.PREPARATION, "changed build report")
    for k, name in ARCHIVES.items():
        acq.check_asset(snap[k], state / name)
    for name, value in [("snapshot", snap), ("compatibility", fx.COMPATIBLE), ("revocations", rev)]:
        require(acq.bounded(state / (name + ".json")) == enc(value), "changed trial input")
    prefix = area / "upstream"
    bundle = area / "companion/bin"
    require(not prefix.exists() and not bundle.parent.exists() and not (area / "first").exists(),
            "first use requires a fresh directory")
    for name in ("home", "tmp"):
        (area / name).mkdir(mode=0o700)
    env = dict(HOME=str(area / "home"), TMPDIR=str(area / "tmp"), PATH=str(work / "empty"), LC_ALL="C")
    libs = read_policy(acq.bounded(work / "policy-gnu.json"), fx.BASELINE)["os_libraries"]
    paths = {rec["path"]: rec["sha256"] for rec in libs.values()}
    require(len(paths) == 7, "wrong Ubuntu policy")
    fileset = read_archive(state / "upstream.archive", "qleisli-0.3.3-" + acq.GNU)
    require(len(fileset) == 9, "unexpected upstream package")
    extract_checked(fileset, prefix)
    upstream = inventory(prefix)
    require(upstream[1] == {"bin/qleisli", "bin/qleisli-kernel"}, "unexpected upstream image")
    bundle.parent.mkdir()
    exes = snap["executables"]
    measure.reconstruct(state / "companion.archive", {k: exes[k] for k in measure.TOOLS},
                        snap["companion_asset"], bundle)
    allowed = {str(bundle / k): exes[k] for k in measure.TOOLS}
    kernel = str(prefix / "bin/qleisli-kernel")
    allowed.update({kernel: exes["kernel"], str(prefix / "bin/qleisli"): exes["qleisli"]})
    def intact():
        for path, image in allowed.items():
            require(image_id(Path(path)) == image, "unexpected installation")
        require(inventory(prefix) == upstream and network_snapshot(args.online_netns) == network and
                not list((work / "empty").iterdir()), "changed installation or network")
    intact()
    traces = {}
    def invoke(label, argv, ok=True):
        doc, traces[label] = inspect_command(area, label, [bundle / "qlirgo", *argv, "--format=json"],
                                              env, allowed, paths, ok=ok)
        return doc
    invoke("new", ["new", "first"])
    manifest = area / "first/Qlirgo.toml"
    def project():
        return {f.relative_to(manifest.parent).as_posix(): sha(f.read_bytes())
                for f in manifest.parent.rglob("*") if f.is_file()}
    before = project()
    require(b'edition = "2026"' in manifest.read_bytes() and any(k.endswith(".qli") for k in before), "empty project")
    env_id = sha(enc([info, args.image, mode, network, os.urandom(16).hex()]))
    control = dict(schema=1, product_version="0.3.3", **fx.common(snap, rev), clock="system_utc",
                   environment_id=env_id, acquired_at=acquired["acquired_at"], upstream_prefix=str(prefix),
                   companion_bin=str(bundle), manifest=str(manifest))
    control["pass"] = dict(kind=mode)
    if issued is not None:
        control["pass"]["issued_sha256"] = sha(issued)
    pin = put(state / "trial.json", enc(control))
    command = ["qualification-trial", state, pin]
    reply = invoke("trial", command)["result"]
    require(kernel in traces["trial"]["executed"], "no checker launched")
    strings = {k: reply[k] for k in CHANNELS}
    row = dict(context=info, authority=False, case=mode, packet_sha256=args.pin, image=args.image,
               observation={k: reply[k] for k in ("receipt_sha256", "control_sha256", "trial_only", "release_authority")},
               control=control, strings=strings, acquisition=acquired, test_issuer=binding, network=network,
               offline_before_unpack=mode != "online", preparation_sha256=fx.PREPARATION, project=before,
               installed=allowed, traces=traces, baseline=fx.BASELINE, package_files=upstream[0])
    observed = evidence(mode, row, snap, rev, info)
    row["native_requests"] = result_checks(row, snap)
    if issued is not None:
        row["test_review"] = replay_review(work, snap, rev, row, observed)
    reject = {}
    for k in ("upstream.archive", "companion.archive", "support.crate", "trial.json") + (
            ("issued.json",) if issued is not None else ()):
        path = state / k
        original = path.read_bytes()
        try:
            path.write_bytes(original[:-1] + bytes([original[-1] ^ 1]) if k.endswith((".archive", ".crate"))
                             else original + b" ")
            doc = invoke("changed-" + k, command, ok=False)
            reject[k] = doc["diagnostics"][0]["id"]
        finally:
            path.write_bytes(original)
    row["refusals"] = reject
    intact()
    require(project() == before, "project mutated")
    for k, name in ARCHIVES.items():
        acq.check_asset(snap[k], state / name)
    export = enc(row)
    require(len(export) < 512 * 1024 and b"PRIVATE KEY" not in export, "unsafe observation")
    print(mode, row["native_requests"], len(reject), put(work / "observation/result.json", export))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=("prepare", "trial"))
    parser.add_argument("--work", type=lambda v: Path(v).resolve(strict=True), required=True)
    parser.add_argument("--product", type=Path)
    parser.add_argument("--companion", type=Path)
    parser.add_argument("--rust-bin", type=Path)
    parser.add_argument("--case", choices=CASES, required=True)
    for field in ("controller", "run", "pin", "image"):
        parser.add_argument("--" + field, required=True)
    parser.add_argument("--online-netns")
    args = parser.parse_args()
    args.target, args.offline = acq.GNU, False
    os.umask(0o077)
    require(platform.machine() == "x86_64" and platform.freedesktop_os_release()["VERSION_ID"] == "24.04"
            and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39" and os.geteuid() != 0, "native Ubuntu required")
    require(not args.work.is_relative_to(ROOT) and not ROOT.is_relative_to(args.work)
            and not args.work.stat().st_mode & 0o077, "isolated private work required")
    require(not any(k.startswith("LD_") or k in {"GITHUB_TOKEN", "GH_TOKEN", "QLEISLI_KERNEL"} for k in os.environ),
            "unexpected credential or override")
    ctx = fx.context(args.controller, args.run)
    if args.step == "prepare":
        for field in ("product", "companion", "rust_bin"):
            setattr(args, field, getattr(args, field).resolve(strict=True))
        select(args, ctx)
    else:
        trial(args, ctx)
