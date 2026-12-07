#!/usr/bin/env python3
"""Scoped 0.3.0 readiness, never release approval or publication (Issue #142).

GitHub remains the work ledger. Reviewed requirements come from a caller-trusted
Git base; receipts come from same-run producer outputs, not candidate assertions.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import zipfile

from check_ratification_packet import PacketError, ROOT, exact_keys, json_object, read_file
from check_distribution import clean_candidate, read_archive, tracked_files
from ci_profiles import SUITES, check_needs
from maintain_release import version_plan
from package_lean_kernel import NATIVE_BUILD_SUPPORT

REQUIREMENTS = "release/requirements.json"
ACCEPTANCE = "release/acceptance.json"
ALPHA_ACCEPTANCE = "release/alpha-acceptance.json"
# Exact, separately approved ordinary release scope; not a guarantee admission.
ALPHA_RECORDS = {
    "release/alpha-scope-proposal.md": "52cd027ccd181563760ef00ca53f44d21518fb4cea3e1412d3bbf5ab6ad24d99",
    "release/alpha-scope-approval.json": "3d186f683833161f9c1a09472d74c9a6e19409553d73211c67cd01a4178d5032",
}
LEDGER = "governance/guarantees.json"
# Preserve the original 111-Issue inventory as history. Beta's adopted scope in
# #142 adds sixteen Issues; neither a closed state nor an alpha deferral is
# completion evidence. These groups index requirements, not execution order.
HISTORICAL_GROUPS = {
    "G01": [129, 134, 137, 138, 149],
    "G02": [135, 136, 139, 140, 154, 280, 281, 311], "G03": [141, 142],
    "G04": [22, 27, 43, 44, 84, 100],
    "G05": [28, 30, 31, 39, 40, 45, 46, 47, 63, 83, 89],
    "G06": [29, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 85, 86, 156, 157, 158, 198, 303],
    "G07": [37, 64, 81, 87, 88, 125, 194, 195, 215],
    "G08": [25, 32, 33, 34, 35, 57, 67, 68, 80, 82, 196, 250],
    "G09": [120, 121, 122, 123, 124, 126, 127, 161, 162, 163, 164, 165],
    "G10": [41, 58, 65, 131, 167, 315, 317],
    "G11": [169, 170, 171, 172, 173, 174, 230, 231, 255],
    "G12": [133, 224, 225, 226, 237, 245, 270, 272], "G13": [48, 234, 253, 254],
}
BETA_ADDITIONS = {
    "G02": [362, 365], "G03": [343, 364, 366, 367], "G04": [342],
    "G05": [38, 355], "G06": [352], "G07": [78], "G08": [14],
    "G10": [369], "G12": [363, 368], "G13": [350],
}
GROUPS = {group: sorted(numbers + BETA_ADDITIONS.get(group, []))
          for group, numbers in HISTORICAL_GROUPS.items()}
ISSUES = {number for numbers in GROUPS.values() for number in numbers}
# #39 was excluded again from all v0.3.0 by the maintainer on 2026-10-13,
# like #63. Its exclusion still needs the caller-trusted reviewed snapshot;
# it is not implementation credit. #83 remains resumed for beta.
EXCLUDED_ISSUES = {39, 63}
RESUMED_ISSUES = {83}
ROLES = {"implementation", "reference", "migration", "positive", "negative", "jurisdictions",
         "production", "compatibility"}
NATIVE_JOBS = {"check-macos-source": "aarch64-apple-darwin",
               "check-lean-kernel": "x86_64-unknown-linux-gnu"}
IDENTITIES = {"edition": "2026", "qrate_schema": 2, "native_protocol": "qleisli.native-result 3"}
V031_IDENTITIES = dict(IDENTITIES, native_protocol="qleisli.native-result 4")
SHA = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")


def require(condition, message):
    if not condition:
        raise PacketError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def nonempty(value, label):
    require(type(value) is str and bool(value.strip()), f"{label}: require nonempty text")


def envelope(value, kind, fields):
    exact_keys(value, {"format", "version", *fields}, kind)
    require(value["format"] == f"qleisli.{kind}" and type(value["version"]) is int
            and value["version"] == 1, f"{kind}: unknown format/version")


def git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], capture_output=True)
    require(result.returncode == 0, "Git input unavailable: " + result.stderr.decode(errors="replace"))
    return result.stdout


def resolve_requirements_commit(root, selected):
    require(type(selected) is str and COMMIT.fullmatch(selected), "require caller-selected exact trusted base commit")
    result = subprocess.run(
        ["git", "--no-replace-objects", "-C", str(root), "rev-parse", "--verify", "--end-of-options", selected + "^{commit}"],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    )
    resolved = result.stdout.decode("ascii", errors="replace").strip()
    require(result.returncode == 0 and resolved == selected, "trusted base is not a commit")
    return resolved


class Snapshot:
    """Hold the bytes used, then reject later changes, including input records."""
    def __init__(self):
        self.files = {}

    def read(self, root, name):
        key = (Path(root), name)
        data = read_file(*key)
        require(key not in self.files or self.files[key] == data, f"input changed: {name}")
        self.files[key] = data
        return data

    def ref(self, root, value):
        exact_keys(value, {"path", "sha256"}, "file reference")
        require(type(value["sha256"]) is str and SHA.fullmatch(value["sha256"]), "invalid digest")
        data = self.read(root, value["path"])
        require(digest(data) == value["sha256"], f"stale evidence: {value['path']}")
        return data

    def unchanged(self):
        for (root, name), data in self.files.items():
            require(read_file(root, name) == data, f"input changed during checking: {name}")


def indexed(rows, label, expected=None):
    require(type(rows) is list, f"{label}: require a list")
    result = {}
    for row in rows:
        require(type(row) is dict and "id" in row, f"{label}: missing ID")
        identifier = row["id"]
        require(type(identifier) in {str, int} and identifier not in result, f"{label}: invalid/duplicate ID")
        result[identifier] = row
    if expected is not None:
        require(result.keys() == expected, f"{label}: missing or unexpected IDs")
    return result


def proof_disclosures(ledger):
    """Extract obligations from a constitutionally validated ledger, fail closed.

    Pending base obligations name their interpretation; supplement rows have
    their own IDs and apply to existing jurisdictions. Neither is a discharge.
    Human adoption and pinned evidence are validated by check_constitution;
    this check binds the release's disclosure to those actual row identities.
    """
    bindings = indexed(ledger["binding_interpretations"], "binding interpretations")
    admitted = indexed(ledger["discharged_guarantees"], "admitted guarantees")
    for label, rows in [("binding interpretation", bindings), ("admitted guarantee", admitted)]:
        for identifier in rows:
            nonempty(identifier, label + " ID")
    pending = set()
    rows = ledger["pending_obligations"]
    require(type(rows) is list, "pending obligations: require a list")
    for row in rows:
        exact_keys(row, {"interpretation", "formalization_status", "proof_status", "evidence_bindings"},
                   "pending obligation")
        identifier = row["interpretation"]
        nonempty(identifier, "pending interpretation ID")
        require(identifier in bindings and identifier not in pending,
                "pending obligation: unbound or duplicate interpretation")
        require(row["proof_status"] == "not-discharged" and row["evidence_bindings"] == [],
                "pending obligation: fabricated discharge or evidence")
        pending.add(identifier)
    supplements = indexed(ledger.get("supplemental_interpretations", []), "supplemental interpretations")
    for identifier, row in supplements.items():
        nonempty(identifier, "supplemental interpretation ID")
        exact_keys(row, {"id", "jurisdictions", "applies_to", "adoption", "reviewed_text",
                         "formalization_status", "proof_status", "evidence_bindings"},
                   "supplemental interpretation")
        require(identifier not in bindings and identifier not in pending,
                "supplemental interpretation duplicates a base interpretation")
        applies = row["applies_to"]
        require(type(applies) is list and bool(applies)
                and all(type(item) is str and item in bindings for item in applies)
                and len(set(applies)) == len(applies), "supplemental interpretation: unbound or duplicate scope")
        jurisdictions = row["jurisdictions"]
        require(type(jurisdictions) is list
                and all(type(item) is str and item in {"QS", "PR", "RS"} for item in jurisdictions)
                and len(set(jurisdictions)) == len(jurisdictions)
                and set(jurisdictions) == {bindings[item]["jurisdiction"] for item in applies},
                "supplemental interpretation: mismatched or new jurisdiction")
        require(row["proof_status"] == "not-discharged" and row["evidence_bindings"] == [],
                "supplemental interpretation: fabricated discharge or evidence")
        pending.add(identifier)
    require(not pending.intersection(admitted), "pending interpretation advertised as an admitted guarantee")
    return {"admitted": sorted(admitted), "pending": sorted(pending)}


def alpha_requirements(root, base, snapshot):
    records = {}
    for path, sha in ALPHA_RECORDS.items():
        raw = git(root, "show", f"{base}:{path}")
        require(digest(raw) == sha, "alpha scope lacks the exact reviewed approval packet")
        require(snapshot.read(root, path) == raw, "alpha scope differs from the trusted base")
        records[path] = raw
    path = "release/alpha-scope-approval.json"
    approval = json_object(records[path], path)
    require(approval["format"] == "qleisli.alpha-release-approval"
            and approval["product_version"] == "0.3.0-alpha"
            and approval["decision"] == "approved-alpha-snapshot-scope",
            "alpha scope is not approved for this version")
    return approval, records[path]


def requirements(root, base, snapshot, *, product_version=None):
    base = resolve_requirements_commit(root, base)
    if product_version == "0.3.0-alpha":
        try:
            git(root, "cat-file", "-e", f"{base}:release/alpha-scope-approval.json")
        except PacketError:
            pass  # No alpha approval: retain the original complete-feature gate.
        else:
            return alpha_requirements(root, base, snapshot)
    # Do not let the candidate select a ref or replace the reviewed criterion list.
    try:
        raw = git(root, "show", f"{base}:{REQUIREMENTS}")
    except PacketError as error:
        raise PacketError(f"missing reviewed {REQUIREMENTS} at trusted base; GitHub acceptance work is incomplete") from error
    data = json_object(raw, REQUIREMENTS)
    envelope(data, "release-requirements", {"release_line", "identities", "groups", "issues", "review"})
    require(data["release_line"] == "0.3.0" and data["identities"] == IDENTITIES,
            "reviewed release/edition/schema identities differ")
    require(type(data["identities"]["qrate_schema"]) is int, "qrate schema must be an integer")
    require(data["groups"] == GROUPS, "reviewed requirements must retain all 13 groups/127 Issues")
    require(all(type(number) is int for numbers in data["groups"].values() for number in numbers),
            "group Issue identities must be integers")
    # References in the reviewed requirements resolve against immutable Git blobs.
    def frozen_ref(ref):
        exact_keys(ref, {"path", "sha256"}, "reviewed file")
        # Use the same normalized path policy as filesystem references.
        from ci_profiles import valid_path
        require(type(ref["path"]) is str and valid_path(ref["path"]), "invalid reviewed path")
        content = git(root, "show", f"{base}:{ref['path']}")
        require(digest(content) == ref["sha256"], "reviewed snapshot digest mismatch")
        return content
    frozen_ref(data["review"])
    rows = indexed(data["issues"], "reviewed Issues", ISSUES)
    all_roles = set()
    for number, row in rows.items():
        exact_keys(row, {"id", "snapshot", "criteria"}, f"Issue {number}")
        body = frozen_ref(row["snapshot"]).decode("utf-8")
        criteria = indexed(row["criteria"], f"Issue {number} criteria")
        require(bool(criteria), f"Issue {number}: missing reviewed criteria")
        for identifier, criterion in criteria.items():
            exact_keys(criterion, {"id", "text", "scope", "roles"}, "reviewed criterion")
            nonempty(identifier, "criterion ID")
            nonempty(criterion["text"], "criterion text")
            require(criterion["text"] in body, f"Issue {number}: criterion absent from reviewed snapshot")
            require(criterion["scope"] in {"required", "explicit-later-version"}, "unknown criterion scope")
            require(number not in RESUMED_ISSUES or criterion["scope"] == "required",
                    f"Issue {number}: resumed for beta; historical deferral cannot authorize readiness")
            roles = criterion["roles"]
            require(type(roles) is list and len(set(roles)) == len(roles)
                    and set(roles) <= ROLES, "unknown/duplicate evidence roles")
            require(bool(roles) if criterion["scope"] == "required" else not roles,
                    "required criteria need evidence; later scope must be explicit in trusted snapshot")
            all_roles.update(roles)
        has_required = any(criterion["scope"] == "required" for criterion in criteria.values())
        if number in EXCLUDED_ISSUES:
            require(not has_required, f"Issue {number}: approved v0.3.0 exclusion cannot earn implementation credit")
        else:
            require(has_required, f"Issue {number}: applicable v0.3.0 Issue requires at least one required criterion")
    require(all_roles == ROLES, "reviewed criteria omit a required evidence category")
    return data, raw


def acceptance(root, expected, raw_requirements, snapshot, ledger, *, path=ACCEPTANCE,
               identities=IDENTITIES):
    if expected["format"] == "qleisli.alpha-release-approval":
        data = json_object(snapshot.read(root, ALPHA_ACCEPTANCE), ALPHA_ACCEPTANCE)
        envelope(data, "alpha-release-acceptance", {
            "requirements_sha256", "product_version", "identities", "schema_registry", "proof_scope"})
        require(data["product_version"] == "0.3.0-alpha", "alpha scope cannot authorize another version")
        require(data["requirements_sha256"] == digest(raw_requirements), "alpha approval snapshot changed")
        require(data["identities"] == IDENTITIES and type(data["identities"]["qrate_schema"]) is int,
                "edition/release/schema coordinates differ")
        snapshot.ref(root, data["schema_registry"])
        require(data["schema_registry"]["path"] == "lean/schema-registry.json", "wrong schema registry")
        accepted_proof_scope(root, data, snapshot, ledger)
        return data
    data = json_object(snapshot.read(root, path), path)
    envelope(data, "release-acceptance", {"requirements_sha256", "identities", "issues", "proof_scope", "schema_registry"})
    require(data["requirements_sha256"] == digest(raw_requirements), "acceptance criterion snapshot changed")
    require(data["identities"] == identities and type(data["identities"]["qrate_schema"]) is int,
            "edition/release/schema coordinates differ")
    snapshot.ref(root, data["schema_registry"])
    require(data["schema_registry"]["path"] == "lean/schema-registry.json", "wrong schema registry")
    rows = indexed(data["issues"], "acceptance Issues", ISSUES)
    for required in expected["issues"]:
        number = required["id"]
        row = rows[number]
        exact_keys(row, {"id", "criteria"}, f"accepted Issue {number}")
        criteria = indexed(row["criteria"], f"Issue {number} criteria", {c["id"] for c in required["criteria"]})
        for criterion in required["criteria"]:
            record = criteria[criterion["id"]]
            exact_keys(record, {"id", "disposition", "review", "evidence"}, "criterion evidence")
            wanted = "implemented" if criterion["scope"] == "required" else "explicit-later-version"
            require(record["disposition"] == wanted, f"Issue {number}/{criterion['id']}: unresolved or unauthorized exclusion")
            snapshot.ref(root, record["review"])
            require(type(record["evidence"]) is dict and record["evidence"].keys() == set(criterion["roles"]),
                    f"Issue {number}: missing/unknown evidence roles")
            for ref in record["evidence"].values():
                snapshot.ref(root, ref)
    accepted_proof_scope(root, data, snapshot, ledger)
    return data


def accepted_proof_scope(root, data, snapshot, ledger):
    scope = data["proof_scope"]
    exact_keys(scope, {"claim", "ledger_sha256", "admitted", "pending"}, "proof scope")
    require(scope["claim"] == "scoped-pre-v1", "this gate cannot establish full constitutional conformance")
    require(scope["ledger_sha256"] == digest(snapshot.read(root, LEDGER)), "stale proof-status disclosure")
    for field, identifiers in proof_disclosures(ledger).items():
        require(type(scope[field]) is list and scope[field] == identifiers,
                f"proof scope {field}: removed guarantee, fabricated discharge or hidden pending duty")


def hosted_context(root, env):
    require(env.get("GITHUB_ACTIONS") == "true", "require trusted same-run hosted context; offline JSON is not CI provenance")
    require(env.get("GITHUB_REPOSITORY") == "MGYamada/Qleisli", "unexpected hosted repository")
    event = env.get("GITHUB_EVENT_NAME")
    require(event in {"push", "workflow_dispatch"}, "release readiness requires a tag or explicit manual request")
    if event == "push":
        require(env.get("GITHUB_REF", "").startswith("refs/tags/v"), "push readiness requires a release tag")
    else:
        require(env.get("RELEASE_READINESS") == "true", "manual readiness must be explicitly requested")
    for name in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", env.get(name, "")) is not None, f"invalid {name}")
    candidate = clean_candidate(root)
    require(candidate["commit"] == env.get("GITHUB_SHA"), "checkout differs from trusted hosted commit")
    return dict(repository=env["GITHUB_REPOSITORY"], commit=candidate["commit"], tree=candidate["tree"],
                run_id=env["GITHUB_RUN_ID"], attempt=env["GITHUB_RUN_ATTEMPT"], event=event)


def capture_context(root, env):
    """Producer identity also supports normal full/model proof jobs."""
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_REPOSITORY") == "MGYamada/Qleisli",
            "producer requires hosted repository context")
    candidate = clean_candidate(root)
    require(candidate["commit"] == env.get("GITHUB_SHA"), "producer commit mismatch")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", env.get(key, "")) is not None, f"invalid {key}")
    return dict(repository=env["GITHUB_REPOSITORY"], commit=candidate["commit"], tree=candidate["tree"],
                run_id=env["GITHUB_RUN_ID"], attempt=env["GITHUB_RUN_ATTEMPT"], event=env["GITHUB_EVENT_NAME"])


def write_json(path, data):
    with path.open("x", encoding="utf-8") as out:
        json.dump(data, out, indent=2, sort_keys=True)
        out.write("\n")


def record_constitution(root, output, env):
    from check_constitution import check_constitution
    require(not output.resolve().is_relative_to(root.resolve()), "receipt must be outside candidate")
    context = capture_context(root, env)
    before = read_file(root, LEDGER)
    result = check_constitution(root, verify_lean=True)
    require(type(result) is dict and result.get("ledger_sha256") == digest(before),
            "constitutional verifier validated different ledger bytes")
    require(capture_context(root, env) == context and read_file(root, LEDGER) == before,
            "source/evidence changed during live constitutional replay")
    write_json(output, dict(format="qleisli.release-constitution", version=1, context=context,
                            ledger_sha256=digest(before), result=result))


def record_job(root, output, job, env, *, distribution=None, native=None, constitution=None, rust=None):
    require(job in SUITES and env.get("GITHUB_JOB") == job, "wrong producer job")
    context = hosted_context(root, env)
    require(not output.resolve().is_relative_to(root.resolve()), "receipt must be outside candidate")
    output.mkdir(parents=True, exist_ok=False)
    files = {}
    def copy(path, name):
        data = read_file(path.parent, path.name)
        (output / name).write_bytes(data)
        files[name] = digest(data)
    if job in {'check-rust', 'check-rust-msrv'}:
        from ci_rust_artifacts import validate_aggregate
        require(rust is not None, 'Rust producer missing complete pair evidence')
        selected = {name: read_file(rust, name) for name in ('aggregate.json', 'differential.json', 'remaining.json')}
        needs = json_object(env.get('RUST_NEEDS_JSON', '').encode(), 'trusted Rust dependency outputs')
        validate_aggregate(root, context, 'latest' if job == 'check-rust' else 'msrv', selected, needs=needs)
        for name, data in selected.items():
            (output / ('rust-' + name)).write_bytes(data)
            files['rust-' + name] = digest(data)
    elif job == "check-distribution":
        require(distribution is not None, "distribution producer missing report")
        data = json_object(read_file(distribution.parent, distribution.name), "distribution report")
        require(data.get("status") == "passed" and data.get("version") == 2 and "archive_rust" in data,
                "missing completed package and archive Rust validation")
        copy(distribution, "distribution.json")
        for key, name in [("crate", "package.crate"), ("source_archive", "source.tar")]:
            source = Path(data[key]["path"])
            require(source.resolve().parent == Path(data["artifacts"]).resolve()
                    and source.resolve().is_relative_to(distribution.parent.resolve()), "distribution file outside producer directory")
            copy(source, name)
    elif job in NATIVE_JOBS:
        require(native is not None, "native producer missing asset directory")
        version = tomllib.loads(read_file(root, "Cargo.toml").decode())["package"]["version"]
        name = f"qleisli-kernel-{version}-{NATIVE_JOBS[job]}.tar.gz"
        copy(native / name, name)
        copy(native / (name + ".sha256"), name + ".sha256")
    elif job == "check-lean":
        require(constitution is not None, "Lean producer missing live replay receipt")
        copy(constitution, "constitution.json")
    require(capture_context(root, env) == context, "candidate changed during receipt recording")
    receipt = dict(format="qleisli.release-job", version=1, context=context, job=job, files=files)
    write_json(output / "receipt.json", receipt)
    with open(env["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        out.write(f"release_receipt_sha256={digest((output / 'receipt.json').read_bytes())}\n")


def receipt_files(evidence, job, expected, context, snapshot):
    require(type(expected) is str and SHA.fullmatch(expected), f"{job}: missing trusted producer digest")
    directory = evidence / f"release-receipt-{job}-{context['commit']}-{context['attempt']}"
    raw = snapshot.read(directory, "receipt.json")
    require(digest(raw) == expected, f"{job}: receipt differs from trusted producer digest")
    receipt = json_object(raw, job)
    envelope(receipt, "release-job", {"context", "job", "files"})
    require(receipt["context"] == context and receipt["job"] == job, f"{job}: wrong commit/tree/run/attempt/job identity")
    require(type(receipt["files"]) is dict, "receipt files must be an object")
    return {name: snapshot.ref(directory, dict(path=name, sha256=sha)) for name, sha in receipt["files"].items()}


def receipts(evidence, needs, context, snapshot):
    check_needs(needs, context["commit"])
    selection = needs["changes"]["outputs"]
    require(selection["profile"] == "full" and selection["proof_lane"] == "full", "release requires full suites and full proof lane")
    return {job: receipt_files(evidence, job, needs[job].get("outputs", {}).get("release_receipt_sha256"),
                               context, snapshot) for job in SUITES}


def archive_bytes(data, *, prefix="", expected=None):
    # Parse exactly the snapshotted bytes, never reopen a mutable supplied path.
    with tempfile.TemporaryDirectory(prefix="qleisli-release-archive-") as temporary:
        path = Path(temporary) / "asset.tar"
        path.write_bytes(data)
        return read_archive(path, prefix=prefix, expected=expected)


def checked_native_kernel(files, job, context, version, tracked, protocol):
    target = NATIVE_JOBS[job]
    name = f"qleisli-kernel-{version}-{target}.tar.gz"
    require(files.keys() == {name, name + ".sha256"}, f"{job}: missing/unexpected native assets")
    require(files[name + ".sha256"] == f"{digest(files[name])}  {name}\n".encode(), "native checksum mismatch")
    payload = archive_bytes(files[name], prefix=name[:-7])
    distribution = json_object(payload["distribution.json"].data, "native distribution")
    envelope(distribution, "kernel-distribution", {"source_commit", "package_version", "target", "bundle_manifest_sha256", "archive_script_sha256"})
    require((distribution["source_commit"], distribution["package_version"], distribution["target"]) == (context["commit"], version, target), "native source/version/target mismatch")
    require(distribution["archive_script_sha256"] == digest(tracked["scripts/archive_lean_kernel.py"].data), "native archive script differs")
    require(distribution["bundle_manifest_sha256"] == digest(payload["manifest.json"].data), "native manifest digest mismatch")
    bundle = json_object(payload["manifest.json"].data, "native manifest")
    require(bundle.get("format") == "qleisli.native-bundle" and type(bundle.get("version")) is int and bundle["version"] == 1,
            "unknown native manifest")
    require(bundle.get("package_version") == version and bundle.get("protocol") == protocol, "native release/protocol mismatch")
    require(bundle.get("validation", {}).get("lane") == "full" and bundle["validation"].get("fresh_replay") is True, "native fresh full replay missing")
    expected_sources = {path for path in tracked if path.startswith("lean-kernel/") and (path.endswith(".lean") or Path(path).name in {"lakefile.toml", "lake-manifest.json", "lean-toolchain"})}
    expected_sources.update(NATIVE_BUILD_SUPPORT)
    require(type(bundle.get("sources")) is dict and bundle["sources"].keys() == expected_sources, "native source inventory missing/incomplete")
    for path, sha in bundle["sources"].items():
        require(path in tracked and digest(tracked[path].data) == sha, "native source identity mismatch")
    hashes = {path: digest(value.data) for path, value in payload.items() if path not in {"manifest.json", "distribution.json", "INSTALL.txt"}}
    require(hashes == bundle.get("files") and {"bin/qleisli-kernel", "LICENSE", "NOTICE", "lean-runtime-licenses/LICENSE"} <= hashes.keys(), "native payload inventory mismatch")
    return payload["bin/qleisli-kernel"]


def select_release_linux_checker(root, evidence, output, env):
    root = Path(root).resolve()
    context = hosted_context(root, env)
    evidence, output = evidence.resolve(), output.resolve()
    require(not evidence.is_relative_to(root) and not output.is_relative_to(root),
            "release checker inputs and output must be outside the candidate")
    snapshot = Snapshot()
    version = tomllib.loads(snapshot.read(root, "Cargo.toml").decode())["package"]["version"]
    require(version == "0.3.1", "shared release checker selection requires v0.3.1")
    job = "check-lean-kernel"
    files = receipt_files(evidence, job, env.get("RELEASE_KERNEL_RECEIPT_SHA256"), context, snapshot)
    tracked = tracked_files(root, context["commit"])
    archive_script = "scripts/archive_lean_kernel.py"
    require(snapshot.read(root, archive_script) == tracked[archive_script].data, "native archive script differs")
    checker = checked_native_kernel(files, job, context, version, tracked, V031_IDENTITIES["native_protocol"])
    require(checker.mode == 0o755, "release checker lacks the expected executable mode")
    snapshot.unchanged()
    require(hosted_context(root, env) == context, "candidate changed during release checker selection")
    with output.open("xb") as handle:
        handle.write(checker.data)
    output.chmod(checker.mode)


def artifacts(root, files, context, version, snapshot, identities=IDENTITIES):
    from ci_rust_artifacts import validate_aggregate, verify_archive_evidence
    for profile, job in [('latest', 'check-rust'), ('msrv', 'check-rust-msrv')]:
        require(set(files[job]) == {'rust-aggregate.json', 'rust-differential.json', 'rust-remaining.json'},
                'missing complete Rust producer pair')
        validate_aggregate(root, context, profile, {name.removeprefix('rust-'): data for name, data in files[job].items()},
                           read_source=lambda name: snapshot.read(root, name))
    tracked = tracked_files(root, context["commit"])
    for (directory, name), data in snapshot.files.items():
        if directory == root:
            require(name in tracked and tracked[name].data == data,
                    f"candidate evidence must be an exact tracked Git blob: {name}")
    dist = files["check-distribution"]
    require(dist.keys() == {"distribution.json", "package.crate", "source.tar"}, "incomplete package/source/install evidence")
    report = json_object(dist["distribution.json"], "distribution report")
    require(report.get("format") == "qleisli.distribution-validation" and type(report.get("version")) is int
            and report["version"] == 2 and report.get("status") == "passed", "failed/unknown distribution report")
    require(report.get("candidate") == {"commit": context["commit"], "tree": context["tree"], "clean": True}, "distribution candidate mismatch")
    require(report.get("package", {}).get("version") == version, "distribution product version mismatch")
    require(report.get("installed_quickstart", {}).get("package") == "qleisli"
            and report["installed_quickstart"].get("version") == version
            and report["installed_quickstart"].get("checks") == ["Bell check/run/sample in text and JSON", "embedded qft2", "reject measured-owner reuse"], "fresh installation did not pass")
    require(report.get("commands") and all(type(c.get("exit_code")) is int and c["exit_code"] == 0 for c in report["commands"]), "missing/failed distribution commands")
    for key, name in [("crate", "package.crate"), ("source_archive", "source.tar")]:
        require(report.get(key, {}).get("sha256") == digest(dist[name]), f"{name}: distribution digest mismatch")
    verify_archive_evidence(report, {name.removeprefix('rust-'): raw
                                     for name, raw in files['check-rust'].items()})
    archive_bytes(dist["source.tar"], expected=tracked)
    crate = archive_bytes(dist["package.crate"], prefix=f"qleisli-{version}")
    vcs = json_object(crate[".cargo_vcs_info.json"].data, "crate VCS")
    require(vcs.get("git", {}).get("sha1") == context["commit"] and not vcs.get("git", {}).get("dirty", False), "crate source commit mismatch")
    manifest = tomllib.loads(crate["Cargo.toml"].data.decode())
    require(manifest["package"]["version"] == version, "crate version mismatch")
    archive_script = "scripts/archive_lean_kernel.py"
    require(snapshot.read(root, archive_script) == tracked[archive_script].data, "native archive script differs")
    kernels = {target: digest(checked_native_kernel(files[job], job, context, version, tracked,
                                                    identities["native_protocol"]).data)
               for job, target in NATIVE_JOBS.items()}
    return dist["package.crate"], crate, kernels


def constitution_result(root, base_ref, snapshot):
    from check_constitution import check_constitution

    ledger = snapshot.read(root, LEDGER)
    result = check_constitution(root, base_ref=base_ref)
    require(type(result) is dict and result.get("ledger_sha256") == digest(ledger),
            "constitutional verifier validated different ledger bytes")
    return ledger, result


def verify_producer_artifacts(root, files, context, version, snapshot, result, identities):
    proof_files = files["check-lean"]
    require(proof_files.keys() == {"constitution.json"}, "missing live constitutional proof receipt")
    proof = json_object(proof_files["constitution.json"], "constitutional receipt")
    envelope(proof, "release-constitution", {"context", "ledger_sha256", "result"})
    require(proof["context"] == context and proof["ledger_sha256"] == digest(snapshot.read(root, LEDGER)),
            "stale constitutional replay")
    require(proof["result"] == dict(result, mode="current-Lean-replay"), "source-only or mismatched guarantee replay")
    for job in set(SUITES) - {*NATIVE_JOBS, "check-lean", "check-distribution", "check-rust", "check-rust-msrv"}:
        require(not files[job], f"{job}: unexpected evidence files")
    return artifacts(root, files, context, version, snapshot, identities)


def _check(root=ROOT, *, base_ref=None, env=None, evidence=None):
    env = dict(os.environ if env is None else env)
    require(base_ref is not None, "release readiness requires caller-selected trusted base and hosted evidence context; admission is not release approval")
    root = Path(root).resolve()
    context = hosted_context(root, env)
    snapshot = Snapshot()
    version = tomllib.loads(snapshot.read(root, "Cargo.toml").decode())["package"]["version"]
    # Reports identify the Git object that was reviewed. A selector supplied by
    # a caller or the environment is validated before it reaches any receipt.
    base_ref = resolve_requirements_commit(root, base_ref)
    require(base_ref != context["commit"], "the reviewed requirements base must differ from the candidate")
    if version == "0.3.1":
        from qualify_v031_host import JOB as HOST_JOB, verify_host_receipts
        from release_site_readiness import JOB as SITE_JOB, MAINTAINED_JOB, verify_maintained_pair, verify_site
        from stable_readiness import (NEXT_PUBLICATION_CHECKS, approved_next_requirements, previous_next_pair,
                                      reviewed_next_scope, verify_next_main)

        if context["event"] == "push":
            require(env.get("GITHUB_REF") == "refs/tags/v0.3.1", "release tag and product version differ")
        else:
            require(env.get("GITHUB_REF") == "refs/heads/main", "pre-tag stable readiness requires main")
        approval_commit = env.get("RELEASE_APPROVAL_COMMIT")
        approved = approved_next_requirements(root, base_ref, approval_commit)
        approval_identity = resolve_requirements_commit(root, approval_commit)
        deferred_issues = reviewed_next_scope(root, context["commit"], approved, snapshot)
        require(not version_plan(root, version), "product versions are not synchronized")
        _, constitution = constitution_result(root, base_ref, snapshot)
        require(evidence is not None or env.get("RELEASE_EVIDENCE"), "missing downloaded producer evidence directory")
        directory = Path(evidence or env["RELEASE_EVIDENCE"]).resolve()
        require(not directory.is_relative_to(root), "verification receipts must be outside candidate commit")
        needs = json_object(env.get("RELEASE_NEEDS_JSON", "").encode(), "trusted workflow needs")
        site_job = needs.pop(SITE_JOB, {})
        maintained_job = needs.pop(MAINTAINED_JOB, {})
        host_job = needs.pop(HOST_JOB, {})
        needs.pop("check-stable-companion", None)
        files = receipts(directory, needs, context, snapshot)
        _, _, kernels = verify_producer_artifacts(root, files, context, version, snapshot, constitution, V031_IDENTITIES)
        distribution = files["check-distribution"]
        stdlib = verify_site(root, directory, site_job, context, approved, distribution, snapshot)
        verify_maintained_pair(directory, maintained_job, context, stdlib, snapshot, kernels["x86_64-unknown-linux-gnu"])
        hosts = verify_host_receipts(directory, host_job, context, approved, stdlib,
                                    kernels["x86_64-unknown-linux-gnu"], snapshot)
        record = dict(format="qleisli.v031-pre-tag-pair", version=1, context=context, product_version=version,
                      requirements_base=base_ref, requirements_sha256=digest(approved), approval_commit=approval_identity,
                      companion_commit=stdlib["companion_commit"], companion_lock_sha256=stdlib["companion_lock_sha256"],
                      std_manifest_sha256=stdlib["effective_std"]["manifest_sha256"], artifacts_sha256={
                          "crate": stdlib["crate_sha256"],
                          "source_archive": digest(distribution["source.tar"]),
                          "distribution": digest(distribution["distribution.json"]),
                          "linux_checker": kernels["x86_64-unknown-linux-gnu"],
                          "apple_silicon_checker": kernels["aarch64-apple-darwin"],
                          "maintained_audit": maintained_job["outputs"]["audit_sha256"],
                          "host_receipts": digest(json.dumps(hosts, sort_keys=True).encode()),
                          "site_manifest": site_job["outputs"]["site_manifest_sha256"],
                      })
        if context["event"] == "push":
            previous_next_pair(env, context, record)
        else:
            verify_next_main(context)
        snapshot.unchanged()
        require(hosted_context(root, env) == context, "candidate changed during readiness verification")
        if context["event"] == "workflow_dispatch" and env.get("RELEASE_V031_PAIR_OUTPUT"):
            output = Path(env["RELEASE_V031_PAIR_OUTPUT"]).resolve()
            require(not output.is_relative_to(root), "pre-tag pair record must be outside candidate commit")
            write_json(output, record)
            with open(env["GITHUB_OUTPUT"], "a", encoding="utf-8") as handle:
                handle.write("v031_pair_record=true\n")
        return dict(format="qleisli.release-readiness", version=1, context=context, product_version=version,
                    identities=V031_IDENTITIES, status="ready-scoped-candidate",
                    publication="not-authorized-or-performed", release_scope="reviewed-v0.3.1-requirements",
                    admitted=constitution["admitted_guarantees"],
                    pending=constitution["pending_obligations"] + constitution.get("supplemental_pending_obligations", 0),
                    deferred_issues=deferred_issues, after_publication=NEXT_PUBLICATION_CHECKS,
                    verified_pair=record)
    require(re.fullmatch(r"0\.3\.0(?:-(?:alpha|beta|rc)(?:\.[1-9][0-9]*)?)?", version), "gate supports only scoped 0.3.0 product releases")
    expected, raw = requirements(root, base_ref, snapshot, product_version=version)
    stable = version == "0.3.0"
    identities = IDENTITIES
    acceptance_path = ACCEPTANCE
    if stable:
        import stable_readiness
        supplement, raw_supplement = stable_readiness.requirements(root, base_ref, raw, snapshot)
        companion_commit = stable_readiness.acceptance(root, supplement, raw_supplement, snapshot)
        identities = supplement["identities"]
        acceptance_path = stable_readiness.BASELINE_ACCEPTANCE
    if context["event"] == "push":
        require(env["GITHUB_REF"] == f"refs/tags/v{version}", "release tag and product version differ")
    require(not version_plan(root, version), "product versions are not synchronized")
    ledger_bytes, result = constitution_result(root, base_ref, snapshot)
    ledger = json_object(ledger_bytes, LEDGER)
    accepted = acceptance(root, expected, raw, snapshot, ledger, path=acceptance_path, identities=identities)
    require(evidence is not None or env.get("RELEASE_EVIDENCE"), "missing downloaded producer evidence directory")
    directory = Path(evidence or env["RELEASE_EVIDENCE"]).resolve()
    require(not directory.is_relative_to(root), "verification receipts must be outside candidate commit")
    needs = json_object(env.get("RELEASE_NEEDS_JSON", "").encode(), "trusted workflow needs")
    companion_job = needs.pop("check-stable-companion", {})
    needs.pop("check-versioned-site", None)
    needs.pop("check-qleisli", None)
    needs.pop("v031-companion-host", None)
    files = receipts(directory, needs, context, snapshot)
    crate_bytes, crate, kernels = verify_producer_artifacts(root, files, context, version, snapshot, result, identities)
    pre_tag = None
    if stable:
        companion_path = directory / f"stable-companion-{context['commit']}-{context['attempt']}"
        raw_companion = snapshot.read(companion_path, "companion.json")
        require(companion_job.get("result") == "success"
                and companion_job.get("outputs", {}).get("receipt_sha256") == digest(raw_companion),
                "missing same-run companion qualification")
        stable_readiness.companion(json_object(raw_companion, "stable companion evidence"), context,
                                   companion_commit, digest(crate_bytes),
                                   digest(crate["stdlib/Qlirgo.toml"].data), kernels)
        pre_tag = dict(format="qleisli.stable-pre-tag", version=1, product_version=version,
                       context=context, requirements_base=base_ref, baseline_sha256=digest(raw),
                       supplement_sha256=digest(raw_supplement), companion_commit=companion_commit,
                       identities=identities)
        if context["event"] == "push":
            stable_readiness.previous_record(env, context, pre_tag)
            pre_tag = None
        else:
            require(env.get("GITHUB_REF") == "refs/heads/main", "pre-tag stable readiness requires main")
    snapshot.unchanged()
    require(hosted_context(root, env) == context, "candidate changed during readiness verification")
    report = dict(format="qleisli.release-readiness", version=1, context=context, product_version=version,
                identities=identities, status="ready-scoped-candidate", publication="not-authorized-or-performed",
                release_scope="alpha-development-snapshot" if expected["format"] == "qleisli.alpha-release-approval"
                else "complete-reviewed-feature-requirements",
                admitted=result["admitted_guarantees"], pending=len(accepted["proof_scope"]["pending"]))
    if pre_tag is not None:
        report["stable_pre_tag"] = pre_tag
    return report


def check(root=ROOT, *, base_ref=None, env=None, evidence=None):
    try:
        return _check(root, base_ref=base_ref, env=env, evidence=evidence)
    except PacketError:
        raise
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError,
            subprocess.TimeoutExpired, zipfile.BadZipFile) as error:
        # Keep malformed artifact failures in the same fail-closed API used by
        # the legacy constitutional CLI, without a traceback or success receipt.
        raise PacketError(f"invalid release evidence: {error}") from error


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--base-ref")
    parser.add_argument("--evidence", type=Path)
    operation = parser.add_mutually_exclusive_group()
    operation.add_argument("--record-job", choices=SUITES)
    operation.add_argument("--record-constitution", action="store_true")
    operation.add_argument("--select-release-linux-checker", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--distribution", type=Path)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--constitution", type=Path)
    parser.add_argument("--rust", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.select_release_linux_checker:
            require(args.evidence is not None and args.output is not None, "checker selection requires --evidence and --output")
            select_release_linux_checker(args.root, args.evidence, args.output, os.environ)
        elif args.record_job or args.record_constitution:
            require(args.output is not None, "producer requires --output")
            if args.record_constitution:
                record_constitution(args.root, args.output, os.environ)
            else:
                record_job(args.root, args.output, args.record_job, os.environ,
                           distribution=args.distribution, native=args.native, constitution=args.constitution, rust=args.rust)
        else:
            result = check(args.root, base_ref=args.base_ref or os.environ.get("RELEASE_TRUSTED_BASE"), evidence=args.evidence)
            print(json.dumps(result, sort_keys=True))
        return 0
    except (PacketError, OSError, ValueError, KeyError, TypeError, UnicodeError, tarfile.TarError) as error:
        print(f"release readiness: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
