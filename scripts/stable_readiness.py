"""Bind stable requirements approval and validate the 0.3.0 tag evidence.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import datetime
import io
import re
import subprocess
import zipfile

from check_ratification_packet import json_object

REQUIREMENTS = "release/stable-requirements.json"
ACCEPTANCE = "release/stable-acceptance.json"
BASELINE_ACCEPTANCE = "release/stable-baseline-acceptance.json"
CRITERIA = {
    "349-manifest-selection": {"implementation", "reference", "positive", "negative"},
    "349-version-sync-packaging": {"implementation", "positive", "production"},
    "349-companion-candidate": {"compatibility"},
    "622-request-and-admission": {"implementation", "reference", "production"},
    "622-compatibility-migration": {"migration", "positive", "negative"},
    "622-cli-outcomes": {"implementation", "positive", "negative"},
}
TARGETS = {
    "aarch64-apple-darwin",
    "x86_64-apple-darwin",
    "x86_64-unknown-linux-musl",
}
TOOLS = {"qlirgo", "qlinties", "qlifmt", "qlidoc"}
WORKFLOW_PATH = ".github/workflows/ci.yml"
NEXT_REQUIREMENTS = "release/v0.3.1-requirements.json"
NEXT_REQUIREMENTS_APPROVAL = "release/v0.3.1-requirements-approval.json"
NEXT_PRE_TAG_PAIR = "v0.3.1-pre-tag-pair"
NEXT_REVIEWED_ISSUES = {339, 309, 353, 619, 620}
NEXT_MANDATORY_CHECKS = {"full-ci-and-msrv", "native-distribution", "candidate-companion",
                         "companion-tool-regressions", "package-and-versioned-site"}
NEXT_DEFERRED_ISSUES = {278, 497, 823, 824, 825}
NEXT_PUBLICATION_CHECKS = ["public-artifact-first-use", "registry-backed-companion"]


def approved_next_requirements(root, base, approval_commit, *, api=None):
    """Read the exact v0.3.1 criteria and independently verify their approval."""
    _, raw = approved_release_requirements(
        root, base, approval_commit, product_version="0.3.1", requirements_path=NEXT_REQUIREMENTS,
        approval_path=NEXT_REQUIREMENTS_APPROVAL, api=api,
    )
    return raw


def approved_release_requirements(root, base, approval_commit, *, product_version,
                                  requirements_path, approval_path, api=None, candidate=None):
    """Authenticate a caller-selected criteria blob against the owner's exact decision."""
    candidate, raw, approval = bound_release_requirements(
        root, base, approval_commit, product_version=product_version,
        requirements_path=requirements_path, approval_path=approval_path, candidate=candidate)
    verify_next_approval(approval, product_version=product_version, api=api)
    return candidate, raw


def bound_release_requirements(root, base, approval_commit, *, product_version,
                               requirements_path, approval_path, candidate):
    """Read the local binding. This alone does not authenticate a human decision."""
    from check_release_ready import COMMIT, digest, envelope, git, require

    release = f"v{product_version}"
    if candidate is None:
        candidate = git(root, "--no-replace-objects", "rev-parse", "HEAD").decode().strip()
    else:
        require(type(candidate) is str and COMMIT.fullmatch(candidate)
                and git(root, "--no-replace-objects", "rev-parse",
                        candidate + "^{commit}").decode().strip() == candidate,
                f"{release} requires an exact candidate commit")
    require(candidate not in (base, approval_commit),
            f"{release} requirements and approval commits must differ from the candidate")
    for commit, label in ((base, "requirements base"), (approval_commit, "approval commit")):
        require(type(commit) is str and COMMIT.fullmatch(commit),
                f"{release} requires an exact trusted {label}")
        require(git(root, "--no-replace-objects", "rev-parse",
                    commit + "^{commit}").decode().strip() == commit,
                f"{release} {label} is not a commit")
    require(base != approval_commit, f"{release} requires a separate requirements approval commit")
    raw = git(root, "--no-replace-objects", "show", f"{base}:{requirements_path}")
    requirements = json_object(raw, requirements_path)
    require(requirements.get("product_version") == product_version, "reviewed criteria are for another release")
    approval = json_object(git(root, "--no-replace-objects", "show",
                               f"{approval_commit}:{approval_path}"), approval_path)
    envelope(approval, "stable-requirements-approval", {
        "product_version", "requirements_base", "requirements_sha256",
        "decision", "approver", "record",
    })
    require(approval["product_version"] == product_version
            and approval["decision"] == "approved-before-release"
            and approval["requirements_base"] == base
            and approval["requirements_sha256"] == digest(raw),
            f"{release} approval does not bind the exact requirements base and digest")
    require(requirements.get("lineage") == "independent-review",
            f"{release} requires the adopted independent-review lineage (#791)")
    return candidate, raw, approval


def approved_next_companion(raw, candidate):
    from check_release_ready import COMMIT, SHA, require

    requirements = json_object(raw, "approved release requirements")
    require(requirements.get("candidate") == candidate,
            "approved v0.3.1 companion is for a different Qleisli candidate")
    pin = requirements.get("companion")
    require(type(pin) is dict and pin.keys() == {"commit", "version", "lock_sha256"}
            and type(pin["commit"]) is str and COMMIT.fullmatch(pin["commit"])
            and pin["version"] == "0.3.1"
            and type(pin["lock_sha256"]) is str and SHA.fullmatch(pin["lock_sha256"]),
            "missing approved exact v0.3.1 companion")
    return pin


def reviewed_next_scope(root, candidate, approved, snapshot):
    from check_ratification_packet import exact_keys
    from check_release_ready import envelope, git, indexed, nonempty, require
    from ci_profiles import valid_path

    scope = json_object(approved, "approved release requirements").get("scope")
    require(type(scope) is dict, "missing reviewed v0.3.1 release scope")
    envelope(scope, "v031-reviewed-scope", {"mandatory_checks", "reviewed_issues", "deferred", "after_publication"})
    checks = scope["mandatory_checks"]
    require(type(checks) is list and all(type(check) is str for check in checks)
            and len(checks) == len(NEXT_MANDATORY_CHECKS) and set(checks) == NEXT_MANDATORY_CHECKS,
            "reviewed scope omitted a mandatory v0.3.1 check")
    require(scope["after_publication"] == NEXT_PUBLICATION_CHECKS,
            "missing public artifact or registry-backed follow-up")

    issues = indexed(scope["reviewed_issues"], "v0.3.1 issue evidence", NEXT_REVIEWED_ISSUES)
    for number, row in issues.items():
        exact_keys(row, {"id", "assessment", "evidence"}, f"Issue {number} reviewed scope")
        nonempty(row["assessment"], f"Issue {number} assessment")
        require(type(row["evidence"]) is list and bool(row["evidence"]), f"Issue {number} lacks reviewed evidence")
        for ref in row["evidence"]:
            exact_keys(ref, {"path", "sha256"}, f"Issue {number} evidence reference")
            path = ref["path"]
            require(type(path) is str and valid_path(path), f"Issue {number} has an invalid evidence path")
            require(snapshot.ref(root, ref) == git(root, "--no-replace-objects", "show", f"{candidate}:{path}"),
                    f"Issue {number} evidence differs from the exact candidate")

    deferred = indexed(scope["deferred"], "v0.3.1 deferred issues")
    require(NEXT_DEFERRED_ISSUES <= deferred.keys()
            and not NEXT_REVIEWED_ISSUES.intersection(deferred), "reviewed scope lost a recorded deferral or displaced required evidence")
    for number, row in deferred.items():
        exact_keys(row, {"id", "target", "reason", "dependent_issues", "decision"}, f"Issue {number} deferral")
        nonempty(row["reason"], f"Issue {number} deferral reason")
        decision = row["decision"]
        require(type(number) is int and number > 0 and row["target"] == "0.3.2"
                and type(decision) is str
                and re.fullmatch(r"https://github\.com/MGYamada/Qleisli/issues/[1-9][0-9]*(?:#issuecomment-[1-9][0-9]*)?",
                                 decision),
                f"Issue {number} lacks the reviewed next-version target and decision")
        dependents = row["dependent_issues"]
        require(type(dependents) is list
                and all(type(issue) is int and issue != number and issue in deferred for issue in dependents)
                and len(set(dependents)) == len(dependents),
                f"Issue {number} has dependent work without an explicit disposition")
    return sorted(deferred)


def require_unedited_decision(comment):
    """The REST author identifies the original poster, even after an edit."""
    from check_release_ready import require

    created = comment.get("created_at")
    require(type(created) is str and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", created)
            and comment.get("updated_at") == created,
            "approval requires an unedited owner comment with matching GitHub timestamps")


def approval_reference(approval, product_version):
    from check_release_ready import require

    url = approval["record"]
    match = re.fullmatch(r"https://github\.com/MGYamada/Qleisli/(?:issues|pull)/([1-9][0-9]*)"
                         r"#issuecomment-([1-9][0-9]*)", url) if type(url) is str else None
    require(approval["approver"] == "MGYamada" and match is not None,
            f"v{product_version} approval requires an attributable maintainer decision record")
    return match.groups()


def verify_next_approval(approval, *, product_version="0.3.1", api=None):
    from check_release_ready import require

    url = approval["record"]
    issue, comment_id = approval_reference(approval, product_version)
    get = github if api is None else api
    comment = json_object(get(f"repos/MGYamada/Qleisli/issues/comments/{comment_id}"),
                          "maintainer approval comment")
    user = comment.get("user")
    require(type(comment.get("id")) is int and comment["id"] == int(comment_id)
            and comment.get("html_url") == url
            and comment.get("issue_url") == f"https://api.github.com/repos/MGYamada/Qleisli/issues/{issue}"
            and type(user) is dict and user.get("login") == "MGYamada" and user.get("type") == "User"
            and comment.get("author_association") == "OWNER",
            f"v{product_version} decision is not the repository owner's comment")
    require_unedited_decision(comment)
    expected = (f"Approve Qleisli v{product_version} release requirements `{approval['requirements_base']}` "
                f"with SHA-256 `{approval['requirements_sha256']}`.")
    body = comment.get("body")
    require(type(body) is str and body.strip() == expected,
            f"maintainer decision does not approve the exact v{product_version} criteria")


def requirements(root, base, baseline, snapshot):
    from check_release_ready import COMMIT, IDENTITIES, digest, envelope, git, indexed, require
    from check_ratification_packet import PacketError

    try:
        raw = git(root, "show", f"{base}:{REQUIREMENTS}")
    except PacketError as cause:
        raise PacketError("stable release requires a supplement from the reviewed requirements base") from cause
    data = json_object(raw, REQUIREMENTS)
    envelope(data, "stable-requirements", {
        "product_version", "baseline_sha256", "identities", "criteria", "companion_commit", "review",
    })
    require(data["product_version"] == "0.3.0" and data["baseline_sha256"] == digest(baseline),
            "stable supplement is for another product version or baseline")
    identities = dict(IDENTITIES, native_protocol="qleisli.native-result 4")
    require(data["identities"] == identities and type(data["identities"]["qrate_schema"]) is int,
            "stable supplement has incorrect interface identities")
    require(type(data["companion_commit"]) is str and COMMIT.fullmatch(data["companion_commit"]),
            "stable supplement must pin the exact qlirgo candidate commit")
    rows = indexed(data["criteria"], "stable criteria", set(CRITERIA))
    for identifier, row in rows.items():
        require(row == {"id": identifier, "roles": sorted(CRITERIA[identifier])},
                f"{identifier}: reviewed stable evidence roles differ")
    review = data["review"]
    checked = snapshot.ref(root, review)
    require(checked == git(root, "show", f"{base}:{review['path']}"),
            "stable supplement review must be in the reviewed requirements base")
    return data, raw


def acceptance(root, expected, raw, snapshot):
    from check_release_ready import digest, envelope, indexed, require

    data = json_object(snapshot.read(root, ACCEPTANCE), ACCEPTANCE)
    envelope(data, "stable-acceptance", {"requirements_sha256", "criteria"})
    require(data["requirements_sha256"] == digest(raw), "stable acceptance references stale requirements")
    rows = indexed(data["criteria"], "stable criterion evidence", set(CRITERIA))
    for identifier, roles in CRITERIA.items():
        row = rows[identifier]
        require(row.keys() == {"id", "status", "evidence"} and row["status"] == "passed",
                f"{identifier}: missing or unsuccessful stable criterion")
        require(type(row["evidence"]) is dict and row["evidence"].keys() == roles,
                f"{identifier}: missing or unexpected stable evidence roles")
        for ref in row["evidence"].values():
            snapshot.ref(root, ref)
    return expected["companion_commit"]


def companion(receipt, context, commit, crate_sha, std_sha, kernels):
    from check_release_ready import SHA, envelope, indexed, require

    envelope(receipt, "stable-companion-qualification", {
        "context", "companion_commit", "companion_version", "compiler_version", "dependency_kind",
        "crate_sha256", "std_manifest_sha256", "hosts",
    })
    require(receipt["context"] == context and receipt["companion_commit"] == commit,
            "companion evidence has a different candidate, run or attempt")
    require(receipt["compiler_version"] == "0.3.0" and receipt["companion_version"] == "0.2.0"
            and receipt["dependency_kind"] == "candidate-package",
            "stable companion qualification requires the non-registry candidate pair")
    require(receipt["crate_sha256"] == crate_sha and receipt["std_manifest_sha256"] == std_sha,
            "companion evidence used a different crate or bundled std")
    hosts = indexed(receipt["hosts"], "companion hosts", TARGETS)
    for target, host in hosts.items():
        require(host.keys() == {"id", "tools", "kernel_sha256", "kernel_origin", "checks"}
                and type(host["tools"]) is dict and host["tools"].keys() == TOOLS
                and all(type(value) is str and SHA.fullmatch(value) for value in host["tools"].values())
                and type(host["kernel_sha256"]) is str and SHA.fullmatch(host["kernel_sha256"])
                and host["checks"] == ["manifest-pair", "check", "build", "lint", "fmt", "doc"],
                f"{target}: incomplete companion evidence")
        if target == "x86_64-apple-darwin":
            require(host["kernel_origin"] == "full-source-replay", "Intel Mac requires exact source replay")
        else:
            upstream = "x86_64-unknown-linux-gnu" if target.endswith("musl") else target
            require(host["kernel_origin"] == "candidate-native-bundle"
                    and host["kernel_sha256"] == kernels[upstream], f"{target}: wrong candidate checker")


def github(path):
    from check_release_ready import require

    result = subprocess.run(["gh", "api", path], capture_output=True, timeout=45)
    require(result.returncode == 0, f"Actions verification failed for {path}")
    return result.stdout


def verify_next_main(context, *, api=None):
    from check_release_ready import require

    get = github if api is None else api
    name = "refs/heads/main"
    main = json_object(get(f"repos/{context['repository']}/git/ref/heads/main"), "current main")
    tip = main.get("object")
    require(main.get("ref") == name and type(tip) is dict and tip.get("type") == "commit"
            and tip.get("sha") == context["commit"],
            "v0.3.1 pre-tag candidate is no longer the tip of main")


def positive_id(value):
    return type(value) is str and re.fullmatch(r"[1-9][0-9]*", value) is not None


def timestamp(value):
    return datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))


def artifact_name(context, name="stable-pre-tag"):
    return f"{name}-{context['commit']}-{context['attempt']}"


def previous_record(env, context, expected, api=None):
    from check_release_ready import require

    accepted, prior_context = _load_previous_record(env, context, "stable-pre-tag", api)
    require(accepted == dict(expected, context=prior_context), "pre-tag record does not match this stable release")


def previous_next_pair(env, context, expected, api=None):
    """Tag producers have fresh evidence digests. The prior run has its own."""
    from check_release_ready import SHA, require

    accepted, prior_context = _load_previous_record(env, context, NEXT_PRE_TAG_PAIR, api)
    artifacts = accepted.pop("artifacts_sha256", None)
    require(type(artifacts) is dict and artifacts.keys() == expected["artifacts_sha256"].keys()
            and all(type(sha) is str and SHA.fullmatch(sha) for sha in artifacts.values()),
            "pre-tag pair has missing or invalid artifact digests")
    identity = {key: value for key, value in expected.items() if key != "artifacts_sha256"}
    require(accepted == dict(identity, context=prior_context),
            "pre-tag pair does not match the v0.3.1 candidate and approval")


def _load_previous_record(env, context, record_name, api):
    """Read trusted Actions metadata and artifact bytes for the configured run/attempt."""
    from check_release_ready import digest, require

    if api is None:
        api = github
    run = env.get("RELEASE_PRETAG_RUN_ID")
    attempt = env.get("RELEASE_PRETAG_ATTEMPT")
    require(positive_id(run) and positive_id(attempt) and run != context["run_id"],
            "stable tag requires a separate reviewed pre-tag run and attempt")
    prefix = f"repos/{context['repository']}/actions"
    prior = f"{prefix}/runs/{run}"
    current = json_object(api(f"{prefix}/runs/{context['run_id']}"), "tag run")
    meta = json_object(api(f"{prior}/attempts/{attempt}"), "pre-tag attempt")
    require(current["id"] == int(context["run_id"]) and current["event"] == "push"
            and current["head_sha"] == context["commit"] and current["path"] == WORKFLOW_PATH
            and current["repository"]["full_name"] == context["repository"],
            "tag workflow identity differs")
    require(meta["id"] == int(run) and meta["run_attempt"] == int(attempt)
            and meta["event"] == "workflow_dispatch" and meta["head_branch"] == "main"
            and meta["path"] == WORKFLOW_PATH and meta["workflow_id"] == current["workflow_id"]
            and meta["head_repository"]["full_name"] == context["repository"]
            and meta["head_sha"] == context["commit"] and meta["status"] == "completed"
            and meta["conclusion"] == "success", "earlier run is not the matching successful pre-tag attempt")
    jobs = json_object(api(f"{prior}/attempts/{attempt}/jobs?per_page=100"), "pre-tag jobs")
    gates = [job for job in jobs["jobs"] if job["name"] == "release-readiness"]
    require(len(gates) == 1 and gates[0]["conclusion"] == "success"
            and timestamp(meta["updated_at"]) < timestamp(current["created_at"])
            and timestamp(gates[0]["completed_at"]) < timestamp(current["created_at"]),
            "pre-tag release gate did not complete before the tag run")
    prior_context = dict(context, event="workflow_dispatch", run_id=run, attempt=attempt)
    name = artifact_name(prior_context, record_name)
    rows = json_object(api(f"{prior}/artifacts?name={name}&per_page=100"), "pre-tag artifacts")
    items = [row for row in rows["artifacts"] if row["name"] == name]
    require(len(items) == 1 and items[0]["expired"] is False, "missing or expired pre-tag record")
    item = items[0]
    require(item["workflow_run"]["id"] == int(run) and item["workflow_run"]["head_sha"] == context["commit"]
            and type(item["id"]) is int and item["id"] > 0 and 0 < item["size_in_bytes"] <= 65536,
            "pre-tag record has the wrong run identity or size")
    archive = api(f"{prefix}/artifacts/{item['id']}/zip")
    require(len(archive) == item["size_in_bytes"] and item["digest"] == f"sha256:{digest(archive)}",
            "pre-tag record differs from the Actions artifact")
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        filename = record_name + ".json"
        require(bundle.namelist() == [filename] and
                bundle.getinfo(filename).file_size <= 16384, "invalid pre-tag artifact contents")
        return json_object(bundle.read(filename), "pre-tag record"), prior_context
