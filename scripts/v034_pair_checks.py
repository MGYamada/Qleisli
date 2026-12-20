"""Exercise expected refusals and syntax-only tools after 0.3.4 pair activation.

Use disposable copies for every negative control. Leave all four protected
records and both products in the reviewed installation unchanged.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import shutil
import subprocess

from check_ratification_packet import json_object
from check_release_ready import require
from v034_companion import encode, pin
from v034_transfer import put, read
import v034_trial as trial


def refusal(tool, args, cwd, env, expected, fragment=""):
    run = subprocess.run([tool, *args, "--format=json"], cwd=cwd, env=env,
                         capture_output=True, timeout=90)
    report = json_object(run.stdout, "negative control")
    require(run.returncode == 1 and report["format"] == "qlirgo.result" and report["version"] == 2
            and report["outcome"] == "error" and report["diagnostics"]
            and report["diagnostics"][0]["id"] == expected
            and fragment in report["diagnostics"][0]["message"], "unexpected response to " + " ".join(args))
    if expected == "backend_unavailable":
        require(report["result"]["backend"] == dict(name="QLT", status="unavailable", reason="not_implemented"),
                "unexpected test backend")
    else:
        require(report["result"] is None, "unqualified command returned a result")
    return dict(id=expected, response=pin(run.stdout))


def records(work, tools, originals, handoff, prefix, project, env):
    from v034_pair_use import tools_path
    # Use a separate physical installation for invalid cases. No
    # valid alternate provisioning, fallback, or writes to /Library.
    area = work / "negative-installations"
    area.mkdir(mode=0o700)
    route = handoff["route"]
    bad = tools_path(area, route)
    bad.parent.mkdir(mode=0o700, parents=True)
    shutil.copytree(tools, bad)
    if route == "crates_io":
        for name in (".crates.toml", ".crates2.json"):
            put(bad.parent / name, read(tools.parent / name))
    trial.private(bad)
    summary = {}
    leaf = "crates-io" if route == "crates_io" else "prebuilt"
    live = bad.parent / "share/qlirgo" / leaf
    live.parent.mkdir(mode=0o700, parents=True)

    def test(name, fragment, *, changed=None, omit=None, updates=None):
        if changed is not None or omit is not None or updates is not None:
            live.mkdir(mode=0o700)
            control = dict(handoff, companion_bin=str(bad))
            control.update(updates or {})
            files = dict(originals, **{"acquisition.json": encode(control)})
            files.update(changed or {})
            for key, raw in files.items():
                if key != omit:
                    put(live / key, raw)
        summary[name] = {cmd: refusal(bad / "qlirgo", [cmd], project, env, "pair_qualification", fragment)
                         for cmd in ("doctor", "check")}
        if live.exists():
            live.rename(area / name)

    test("missing", "acquisition directory")
    test("incomplete", "cannot open compatibility.json", omit="compatibility.json")
    test("changed", "mismatched qualification record", changed={"snapshot.json": originals["snapshot.json"] + b"\n"})
    test("wrong-route", "installed route", updates={"route": "prebuilt" if route == "crates_io" else "crates_io"})
    test("expired", "offline validity", updates={"acquired_at": 1})
    revoked = json_object(originals["revocations.json"], "negative revocations")
    revoked["revoked"].append(handoff["snapshot_sha256"])
    changed = encode(revoked)
    test("revoked", "is revoked", changed={"revocations.json": changed}, updates={"revocations_sha256": pin(changed)})
    test("missing-revocations", "cannot open revocations.json", omit="revocations.json")

    def checker(name, data, fragment):
        upstream = area / ("upstream-" + name)
        (upstream / "bin").mkdir(mode=0o700, parents=True)
        shutil.copyfile(prefix / "bin/qleisli", upstream / "bin/qleisli")
        (upstream / "bin/qleisli").chmod(0o700)
        path = upstream / "bin/qleisli-kernel"
        if data:
            put(path, data)
            path.chmod(0o700)
        test(name, fragment, updates={"upstream_prefix": str(upstream)})

    current = read(prefix / "bin/qleisli-kernel", 256 << 20)
    previous = read(work / "old-checker", 256 << 20)
    require(pin(current) != pin(previous), "expected a different legacy image")
    checker("missing-checker", None, "cannot open qualified component")
    checker("old-release", previous, "qleisli-kernel")
    checker("changed-image", current[:-1] + bytes([current[-1] ^ 1]), "file SHA-256 differs")
    return summary


def commands(tools, project, env, prefix, snapshot):
    refusals = {name: refusal(tools / "qlirgo", [name], project, env, "pair_qualification", "native verification")
                for name in ("build", "lint")}
    refusals["doc-test"] = refusal(tools / "qlirgo", ["doc", "--test"], project, env, "pair_qualification",
                                    "native verification")
    refusals["test"] = refusal(tools / "qlirgo", ["test"], project, env, "backend_unavailable")
    trial.project(project)
    formatted = trial.invoke(project, tools, env, "fmt", "--check")
    require(formatted["check"] is True and formatted["changed_files"] == []
            and formatted["updated_files"] == [] and formatted["diff"] == "", "unexpected starter formatting")
    trial.project(project)
    lint = subprocess.run([tools / "qlilint", project / "src", "--format=json"],
                          env=dict(env, QLEISLI_KERNEL=str(prefix / "bin/qleisli-kernel")),
                          cwd=project, capture_output=True, timeout=120, check=True)
    result = json_object(lint.stdout, "standalone lint")
    require(result["format"] == "qlilint.result" and result["outcome"] == "ok"
            and result["result"]["tool"]["executable_sha256"] == snapshot["executables"]["qlilint"]["sha256"]
            and result["result"]["qleisli_check"]["status"] == "passed", "standalone linter failed")
    trial.project(project)
    # Documentation writes to its own fresh project. Do not modify the checked subject.
    directory = project.parent / "reference"
    directory.mkdir(mode=0o700)
    trial.invoke(directory, tools, env, "new", "first")
    trial.project(directory / "first")
    docs = trial.invoke(directory / "first", tools, env, "doc", "--output-format=html")
    for record, tool in ((formatted, "qlifmt"), (docs, "qlidoc")):
        require(record["tool"]["executable_sha256"] == snapshot["executables"][tool]["sha256"]
                and record["source_count"] == 1
                and record["qleisli_check"] == {"status": "not_run", "reason": "syntax_only"},
                "expected isolated syntax-only command")
    artifact = (directory / "first" / docs["artifact_path"]).resolve(strict=True)
    require(artifact.is_relative_to(directory / "first") and (artifact / "index.html").is_file(),
            "missing generated HTML reference")
    return dict(refusals=refusals, fmt=pin(encode(formatted)), doc=pin(encode(docs)),
                html=pin(read(artifact / "index.html")), standalone_lint=pin(lint.stdout))
