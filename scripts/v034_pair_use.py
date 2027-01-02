"""Exercise a separately authenticated public companion on the native host.

The caller verifies the signed acquisition policy, both public releases, and
the registry build or prebuilt archive. Restore the reviewed files into a
new protected installation only after entering the selected network mode.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
import subprocess
import time

from check_ratification_packet import json_object
from check_release_ready import require
from v034_companion import ARCHIVE, GNU, SUPPORT, TOOLS, VERSION, encode, identity, pin
from v034_transfer import put, read
from verify_v033_acquisition import MUSL, TARGETS, file_id, pin as checked_pin
import v034_trial as trial

EXTRAS = {"crates_io": {".crates2.json", ".crates.toml"}, "prebuilt": {"LICENSE", "NOTICE"}}
DOCS = ("snapshot.json", "revocations.json", "compatibility.json")
FIELDS = ("route", "target", "companion_target", "os_abi", "snapshot_sha256", "revocations_sha256",
          "clock", "acquired_at", "max_offline_seconds")


def routes(acquired, snapshot):
    route, stage = acquired["route"], acquired["stage"]
    target = acquired["target"]
    companion = MUSL if target == GNU and route == "prebuilt" else target
    require(route in EXTRAS and stage in ("pair", "installed") and target in TARGETS
            and snapshot["companion_target"] == acquired["companion_target"] == companion
            and snapshot["target"] == target and snapshot["route"] == route
            and type(snapshot["schema"]) is int and snapshot["schema"] == (2 if stage == "pair" else 1)
            and ("test_scope" in snapshot) == (stage == "pair")
            and (stage != "pair" or snapshot["test_scope"]["stage"] == stage),
            "wrong acquisition stage, route or host")
    require((snapshot.get("pair_id") is not None) == (stage == "installed"), "wrong pair record")
    parents = [checked_pin(snapshot[name]) for name in ("candidate_id", "public_id")]
    if stage == "installed":
        parents.append(checked_pin(snapshot["pair_id"]))
    require(len(set(parents)) == len(parents), "repeated qualification")
    return route


def tools_path(work, route):
    require(route in EXTRAS, "unsupported distribution route")
    return work / ("tracked/bin" if route == "crates_io" else "bundle/lib/qlirgo/paired/bin")


def inventory(root, route, expected, tools):
    trial.private(root)
    names = {"bin/" + name for name in TOOLS} | EXTRAS[route]
    require(set(expected) == names and set(tools) == set(TOOLS), "unexpected paired inventory")
    require({p.name for p in root.iterdir()} == {"bin"} | EXTRAS[route], "unexpected companion files")
    trial.private(root / "bin")
    require({p.name for p in (root / "bin").iterdir()} == set(TOOLS), "unexpected paired bin directory")
    for name in sorted(names):
        path = root / name
        trial.private(path)
        executable = name.startswith("bin/")
        require(file_id(expected[name]) and identity(read(path, 256 << 20 if executable else 1 << 20)) == expected[name]
                and os.access(path, os.X_OK) == executable, "changed paired file " + name)
        if executable:
            require(expected[name] == tools[path.name], "different acquired image")


def install(work, build, snapshot):
    route = snapshot["route"]
    source, dest = work / "pair-source", tools_path(work, route)
    expected = build["files"]
    tools = {n: snapshot["executables"][n] for n in TOOLS}
    require(build["executables"] == tools and not os.path.lexists(dest.parent), "unexpected destination or tools")
    inventory(source, route, expected, tools)
    dest.mkdir(mode=0o700, parents=True)
    for name in sorted(expected):
        path = dest.parent / name
        put(path, read(source / name, 256 << 20))
        path.chmod(0o700 if name.startswith("bin/") else 0o600)
    inventory(dest.parent, route, expected, tools)
    inventory(source, route, expected, tools)
    return dest


def activate(work, report, snapshot, prefix, tools):
    acquired = report["acquisition"]
    require(acquired["stage"] == "installed" and report["mode"] in ("online", "fresh_offline"),
            "explicit installed-stage approval required")
    directory = work / "acquisition"
    files = trial.images(snapshot, prefix, tools)
    area = work / "outside"
    for folder in (area, area / "home", area / "tmp", area / "empty"):
        folder.mkdir(mode=0o700)
    env = dict(PATH=str(area / "empty"), HOME=str(area / "home"), TMPDIR=str(area / "tmp"), LC_ALL="C")
    helper = work / "pair-installer"
    trial.private(helper)
    helper_id = checked_pin(report["installer_sha256"])
    require(pin(read(helper, 256 << 20)) == helper_id and os.access(helper, os.X_OK), "unexpected operator helper")
    # The operator helper calls qlirgo's provisioning API. Never create
    # record files by hand or accept a schema-2 trial for activation.
    handoff = dict(schema=1, upstream_prefix=str(prefix), companion_bin=str(tools),
                   **{k: acquired[k] for k in FIELDS})
    raw = encode(dict(stage=acquired["stage"], product_version=snapshot["product_version"],
                      expires_at=acquired["expires_at"], handoff=handoff, package=report["package"]))
    put(work / "install-request.json", raw)
    leaf = "crates-io" if acquired["route"] == "crates_io" else "prebuilt"
    records = tools.parent / "share/qlirgo" / leaf
    require(not os.path.lexists(tools.parent / "share"), "expected an unprovisioned installation")
    before = {name: read(directory / name, 1 << 20) for name in DOCS}
    trial.invoke(area, tools, env, "doctor", failure=True)
    start = int(time.time())
    trial.unexpired(acquired, start)
    def refused(digest):
        run = subprocess.run([helper, work, digest], capture_output=True, env=env, cwd=area, timeout=180)
        require(run.returncode == 1 and run.stderr, "unexpected installer acceptance")
        return pin(run.stderr)
    unapproved = refused(pin(raw + b" "))
    require(not os.path.lexists(tools.parent / "share"), "unapproved installation changed the prefix")
    subprocess.run([helper, work, pin(raw)], check=True, env=env, cwd=area, timeout=180)
    replacement = refused(pin(raw))
    trial.private(records)
    require({p.name for p in records.iterdir()} == {*DOCS, "acquisition.json"}, "wrong installed record inventory")
    issued = {name: read(records / name, 1 << 20) for name in (*DOCS, "acquisition.json")}
    require(all(issued[k] == before[k] for k in DOCS)
            and json_object(issued["acquisition.json"], "activated pair") == handoff, "different installed records")
    doctor = trial.invoke(area, tools, env, "doctor")
    trial.invoke(area, tools, env, "new", "first")
    project = area / "first"
    trial.project(project)
    check = trial.invoke(project, tools, env, "check")
    captured = dict(doctor=doctor, check=check)
    end = int(time.time())
    trial.unexpired(acquired, end)
    require(start <= doctor["qualification"]["verification_time"] <= check["qualification"]["verification_time"] <= end,
            "unexpected installed verification time")
    trial.decisions(captured, prefix, acquired, snapshot, files, checked_pin(check["input_id"]))
    import v034_pair_checks as controls
    negative = controls.records(work, tools, issued, handoff, prefix, project, env)
    commands = controls.commands(tools, project, env, prefix, snapshot)
    trial.project(project)
    require(pin(read(helper, 256 << 20)) == helper_id and read(work / "install-request.json") == raw
            and trial.images(snapshot, prefix, tools) == files
            and all(read(records / k) == v for k, v in issued.items())
            and all(read(directory / k) == v for k, v in before.items()), "installed inputs changed")
    return dict(installed=files, control=handoff, project=trial.FIRST, result=captured, commands=commands,
                rejected=negative, installer_refused=dict(unapproved=unapproved, replacement=replacement),
                interval=[start, end], records={n: pin(v) for n, v in issued.items()}, prior_doctor_refused=True)


def check_pass(report, acquired):
    expected = {
        "pair_initial": ("pair", ("online", "fresh_offline")),
        "pair_replay": ("pair", ("replay",)),
        "installed": ("installed", ("online", "fresh_offline")),
    }
    stage, modes = expected.get(report["phase"], (None, ()))
    require(stage == acquired["stage"] and report["mode"] in modes and report["target"] == acquired["target"]
            and ("replay_sha256" in acquired) == (report["mode"] == "replay")
            and ("installer_sha256" in report) == (stage == "installed"), "wrong paired operation")
    if stage == "installed":
        checked_pin(report["installer_sha256"])
    elif report["mode"] == "replay":
        checked_pin(acquired["replay_sha256"])


def run(work, report, snapshot, prefix):
    acquired = report["acquisition"]
    route = routes(acquired, snapshot)
    trial.unexpired(acquired, int(time.time()))
    check_pass(report, acquired)
    support = SUPPORT
    if acquired["product_version"] in ("0.3.5", "0.3.6"):
        import v035_pair
        import v036_pair
        profile = {v035_pair.VERSION: v035_pair, v036_pair.VERSION: v036_pair}[acquired["product_version"]]
        profile.check_report(report, snapshot)
        support = profile.SUPPORT
    else:
        require(acquired["product_version"] == snapshot["product_version"] == VERSION, "wrong pair version")
    packages = {report["package"]: "upstream_asset", ARCHIVE: "companion_asset", support: "support_crate"}
    require(len(packages) == 3, "overlapping archives")
    for name, field in packages.items():
        require(identity(read(work / name, 256 << 20)) == snapshot[field], "changed approved archive")
    tools = install(work, report["build"], snapshot)
    if acquired["stage"] == "installed":
        result = activate(work, report, snapshot, prefix, tools)
    else:
        result = trial.exercise(work, report, snapshot, prefix, tools)
        inventory(tools.parent, route, report["build"]["files"], report["build"]["executables"])
    for name, field in packages.items():
        require(identity(read(work / name, 256 << 20)) == snapshot[field], "changed archive after use")
    return result
