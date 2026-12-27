#!/usr/bin/env python3
"""Bind v0.3.4 native verification to protected main and immutable Actions inputs.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import json_object
from check_release_ready import require
from check_v034_requirements import APPROVAL, REQUIREMENTS, check
from v034_companion import COMPANION, GNU, SUPPORT, TARGETS, encode, native_host, pin
from v034_transfer import ENVELOPE, PIN, digest, put, read
import v034_public as public

REPO = "MGYamada/Qleisli"
API = "repos/" + REPO
CONTROLLER = Path(__file__).resolve().parents[1]
RUNNERS = dict(zip(TARGETS, ("macos-15", "macos-15-intel", "ubuntu-24.04"), strict=True))
MODES = {"measure": ("build-a", "build-b"), "initial": ("online", "fresh_offline"), "replay": ("replay",),
         **public.PHASES}
LIMIT = 128 << 20


def api(path):
    return json_object(subprocess.check_output(["gh", "api", API + path], timeout=45), path)


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=CONTROLLER)


def positive(value):
    require(type(value) is int and value > 0, "expected positive GitHub identifier")
    return value


PUBLIC = {"policy.json", "policy.sig", "authority.pub", "snapshot.json", "compatibility.json", "revocations.json"}
PLAN_KEYS = {"format", "version", "controller", "source", "tree", "base", "approval", "phase", "challenge",
             "companion", "support_sha256", "requirements_sha256", "support", "hosts"}


def artifact(spec):
    require(type(spec) is dict and set(spec) == {"run_id", "attempt", "artifact_id", "zip_sha256"}
            and re.fullmatch("[0-9a-f]{64}", spec["zip_sha256"]), "invalid artifact selection")
    for key in ("run_id", "attempt", "artifact_id"):
        positive(spec[key])


def host_inputs(target, item, phase):
    if phase == "measure":
        require(set(item) == {"modes"}, "measurement may not select an installer")
        return
    pins = {"build_sha256", "platform_sha256", "authority_sha256", "policy_sha256"}
    fields = {"modes", "documents", "os_abi"} | pins
    published = phase in public.PHASES
    if target != GNU:
        fields.add("apple_team")
        if not published:
            fields.update(("signed_controller", "transfer_sha256", "envelope", "receipts"))
    require(set(item) == fields and type(item["os_abi"]) is str and item["os_abi"].strip()
            and all(re.fullmatch("sha256:[0-9a-f]{64}", item[k]) for k in pins), "wrong native input fields")
    if target != GNU:
        require(re.fullmatch("[A-Z0-9]{10}", item["apple_team"]), "unexpected Apple team")
    if target != GNU and not published:
        require(re.fullmatch("[0-9a-f]{40}", item["signed_controller"])
                and re.fullmatch("[0-9a-f]{64}", item["transfer_sha256"]), "wrong signing host inputs")
        left, right = item["envelope"], item["receipts"]
        artifact(left)
        artifact(right)
        require(left["run_id"] == right["run_id"] and left["attempt"] == right["attempt"] == 1
                and left["artifact_id"] != right["artifact_id"], "mixed or repeated transfer artifacts")
    documents = item["documents"]
    names = PUBLIC | ({"issued.json"} if phase in ("replay", "public_replay") else set())
    if published:
        names.add("previous-replay.json")
    require(type(documents) is dict and set(documents) == names, "wrong public acquisition documents")
    for name, data in documents.items():
        raw = base64.b64decode(data, validate=True)
        if name.endswith(".json"):
            json_object(raw, name)
        elif name == "policy.sig":
            require(raw.startswith(b"-----BEGIN SSH SIGNATURE-----\n"), "expected an SSH signature")
        else:
            require(raw.startswith(b"ssh-ed25519 ") and len(raw.splitlines()) == 1, "expected a public signing key")
        if name in ("policy.json", "authority.pub"):
            key = "policy_sha256" if name == "policy.json" else "authority_sha256"
            require(pin(raw) == item[key], "unexpected public input")


def dispatch(raw, expected, controller):
    require(len(raw) <= 48000 and digest(raw) == expected, "changed native verification plan")
    plan = json_object(raw, "native verification plan")
    keys = PLAN_KEYS
    if plan.get("phase") in public.PHASES:
        keys = keys | {"release"}
        public.decision(plan.get("release"))
    require(set(plan) == keys and plan["format"] == "qleisli.v034-native-plan" and type(plan["version"]) is int
            and plan["version"] == 1 and plan["controller"] == controller
            and plan["phase"] in MODES and re.fullmatch("[0-9a-f]{32}", plan["challenge"]),
            "wrong version, workflow or challenge")
    for name in ("controller", "source", "tree", "base", "approval"):
        require(re.fullmatch("[0-9a-f]{40}", plan[name]), "expected a full Git object")
    require(plan["companion"] == COMPANION and re.fullmatch("sha256:[0-9a-f]{64}", plan["support_sha256"])
            and re.fullmatch("[0-9a-f]{64}", plan["requirements_sha256"]), "unexpected source inputs")
    require(type(plan["hosts"]) is dict and 0 < len(plan["hosts"]) <= 3, "missing native selections")
    artifact(plan["support"])
    rows = []
    for target, item in plan["hosts"].items():
        require(target in RUNNERS and type(item) is dict, "unsupported native host")
        host_inputs(target, item, plan["phase"])
        modes = item["modes"]
        require(type(modes) is list and modes and len(set(modes)) == len(modes)
                and set(modes) <= set(MODES[plan["phase"]]), "wrong mode for verification stage")
        for mode in modes:
            rows.append(dict(target=target, mode=mode, runner=RUNNERS[target]))
    return plan, rows


def protected_controller():
    """Verify the owner and the exact controller on the first protected main dispatch."""
    env = os.environ
    require(env["GITHUB_REPOSITORY"] == REPO and env["GITHUB_REPOSITORY_ID"] == "1388276590"
            and env["GITHUB_ACTOR_ID"] == "26708589" and env["GITHUB_ACTOR"] == "MGYamada"
            and env["GITHUB_REF"] == "refs/heads/main" and env["GITHUB_REF_PROTECTED"] == "true"
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_EVENT_NAME"] == "workflow_dispatch",
            "require the original operator dispatch on protected main")
    head = env["GITHUB_SHA"]
    require(git("rev-parse", "HEAD").decode().strip() == head == env["GITHUB_WORKFLOW_SHA"],
            "unexpected controller")
    return head


def protected_dispatch():
    """Read the owner dispatch before applying a release-specific plan schema."""
    head = protected_controller()
    return base64.b64decode(os.environ["NATIVE_PLAN"], validate=True), os.environ["PLAN_SHA256"], head


def inputs():
    return dispatch(*protected_dispatch())


def review(plan):
    return approved_scope(plan, check, APPROVAL, REQUIREMENTS, COMPANION)


def approved_scope(plan, check_criteria, approval, requirements, companion):
    for name in ("source", "base", "approval"):
        git("merge-base", "--is-ancestor", plan[name], plan["controller"])
    require(git("show", plan["approval"] + ":" + approval) == read(CONTROLLER / approval),
            "unexpected approval on main")
    receipt = check_criteria(CONTROLLER, plan["base"], plan["approval"], candidate=plan["source"])
    require(receipt["source_tree"] == plan["tree"] and receipt["support_pair"]["commit"] == companion
            and receipt["requirements_sha256"] == plan["requirements_sha256"], "wrong approval scope")
    raw = git("show", plan["base"] + ":" + requirements)
    require(raw == read(CONTROLLER / requirements), "requirements changed after approval")
    scope = json_object(raw, requirements)["scope"]
    require("sha256:" + scope["source_audit"]["support_package_sha256"] == plan["support_sha256"]
            and scope["validation"]["push_run"] == plan["support"]["run_id"], "wrong support package")
    return scope


def verify_run(meta, selection, workflow, commit, event):
    require(meta["id"] == positive(selection["run_id"]) and meta["run_attempt"] == positive(selection["attempt"])
            and meta["head_sha"] == commit and meta["head_branch"] == "main" and meta["event"] == event
            and meta["head_repository"]["full_name"] == REPO and meta["repository"]["full_name"] == REPO
            and meta["path"] == ".github/workflows/" + workflow and meta["status"] == "completed"
            and meta["conclusion"] == "success", "wrong workflow, attempt or source")


def member(raw, path, maximum):
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        entries = z.infolist()
        names = [item.filename for item in entries]
        require(len(names) == len(set(names)) <= 4096 and path in names, "missing or repeated ZIP member")
        info = z.getinfo(path)
        require(0 < info.file_size <= maximum and not info.is_dir()
                and (info.external_attr >> 28) in (0, 8), "expected a bounded regular ZIP member")
        return z.read(info)


def download(spec, workflow, commit, name, path, *, event="workflow_dispatch", maximum=LIMIT):
    run = positive(spec["run_id"])
    attempt = positive(spec["attempt"])
    artifact = positive(spec["artifact_id"])
    job = api(f"/actions/runs/{run}/attempts/{attempt}")
    verify_run(job, spec, workflow, commit, event)
    entry = api(f"/actions/artifacts/{artifact}")
    require(entry["id"] == artifact and entry["name"] == name and entry["expired"] is False
            and entry["workflow_run"]["id"] == run and entry["workflow_run"]["head_sha"] == commit
            and entry["digest"] == "sha256:" + spec["zip_sha256"]
            and 0 < entry["size_in_bytes"] <= LIMIT, "changed or expired artifact")
    raw = subprocess.check_output(["gh", "api", f"{API}/actions/artifacts/{artifact}/zip"], timeout=240)
    require(len(raw) == entry["size_in_bytes"] and digest(raw) == spec["zip_sha256"], "wrong ZIP digest")
    return member(raw, path, maximum)


def installer(plan, scope, target, work):
    host = plan["hosts"][target]
    if target == GNU:
        package = scope["distribution"]["unsigned_rehearsals"][GNU]
        name = f"development-linux-pair-{plan['source']}-{package['attempt']}"
        filename = f"qleisli-0.3.4-{GNU}.tar.gz"
        require(package["package"]["name"] == filename, "wrong GNU package")
        data = download(package, "unsigned-package-linux.yml", plan["source"], name, "output/" + filename)
        require(digest(data) == package["package"]["sha256"] and len(data) == package["package"]["size"],
                "GNU package mismatch")
        put(work / filename, data)
        return
    signed = host["signed_controller"]
    require(re.fullmatch("[0-9a-f]{40}", signed), "missing signing controller")
    git("merge-base", "--is-ancestor", signed, plan["controller"])
    git("merge-base", "--is-ancestor", plan["approval"], signed)
    spec = host["envelope"]
    receipts = host["receipts"]
    run = positive(spec["run_id"])
    require(receipts["run_id"] == run and receipts["attempt"] == spec["attempt"] == 1, "mixed signing runs")
    workflow = "macos-signing-rehearsal.yml"
    record = download(receipts, workflow, signed, f"macos-signed-candidate-receipts-{target}-{run}-1",
                      "qualification-transfer.json", maximum=65536)
    require(digest(record) == host["transfer_sha256"], "changed transfer receipt")
    transfer = json_object(record, "encrypted host transfer")
    require(transfer["source_commit"] == plan["source"] and transfer["target"] == target
            and transfer["recipient_der_sha256"] == PIN, "unapproved encrypted transfer")
    data = download(spec, workflow, signed, f"verification-v034-{target}-{run}-1", ENVELOPE)
    require(digest(data) == transfer["cms_sha256"], "changed transfer")
    put(work / "transfer.json", record)
    put(work / ENVELOPE, data)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("transfer=" + digest(record), file=out)


def fetch_support(plan, work, support):
    require(work.is_absolute() and work.resolve() == work and work.stat().st_uid == os.getuid() != 0
            and work.stat().st_mode & 0o077 == 0 and not any(work.iterdir()), "fresh protected workspace required")
    name = f"maintained-support-{plan['source']}-{positive(plan['support']['attempt'])}"
    data = download(plan["support"], "ci.yml", plan["source"], name,
                    "maintained-support/package-target/package/" + support, event="push", maximum=10 << 20)
    require(pin(data) == plan["support_sha256"], "support archive mismatch")
    put(work / support, data)


def fetch(plan, scope, target, work):
    native_host(target)
    fetch_support(plan, work, SUPPORT)
    if plan["phase"] in public.PHASES:
        public.acquire(plan["release"], plan["source"], target, work)
    elif plan["phase"] != "measure":
        installer(plan, scope, target, work)
    put(work / "scope.json", encode(scope))


if __name__ == "__main__":
    os.umask(0o077)
    plan, matrix = inputs()
    if sys.argv[1:] == ["matrix"]:
        review(plan)
        if plan["phase"] in public.PHASES:
            public.preflight(plan["release"], plan["source"])
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            print("matrix=" + encode(dict(include=matrix)).decode().strip(), file=stream)
            print("phase=" + plan["phase"], file=stream)
            print("source=" + plan["source"], file=stream)
    elif sys.argv[1:] == ["fetch"]:
        target = os.environ["TARGET"]
        require(any(row["target"] == target and row["mode"] == os.environ["MODE"] for row in matrix),
                "wrong matrix selection")
        fetch(plan, review(plan), target, Path(os.environ["MEASURE"]))
    else:
        raise SystemExit("expected matrix or fetch")
