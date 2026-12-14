"""Verify a locally qualified v0.3.2 site for the protected Pages publisher.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import os
from pathlib import Path
import re
import subprocess
import tempfile

from assemble_release_site import check_retained_release, file_digest
from check_distribution import extract_checked, read_archive
from check_ratification_packet import json_object
from check_release_ready import digest, git, require
from check_v032_requirements import REQUIREMENTS, check as check_requirements
from qptl_project_pages import SEARCH_INDEX, check_project_reference
from stable_readiness import github, require_unedited_decision
from v032_pages_evidence import check_pages_evidence

REPOSITORY = "MGYamada/Qleisli"
TAG = "v0.3.2"
ISSUE = 882
ASSET_NAME = "qleisli-v0.3.2-pages.tar.gz"
IDENTIFIER = r"[1-9][0-9]{0,19}"
GIT_SHA = r"[0-9a-f]{40}"
DIGEST = r"[0-9a-f]{64}"
REQUEST = re.compile(rf"{re.escape(TAG)}:({IDENTIFIER})")
APPROVAL = re.compile(
    rf"Approve Qleisli v0\.3\.2 Pages for `(?P<candidate>{GIT_SHA})` from release asset "
    rf"`(?P<asset>{IDENTIFIER})` with archive SHA-256 `(?P<archive>{DIGEST})` and "
    rf"manifest SHA-256 `(?P<manifest>{DIGEST})`\.\n"
    rf"Release requirements `(?P<criteria>{GIT_SHA})` and approval `(?P<approval>{GIT_SHA})`\."
)


def decision(comment_id, *, api=github):
    repo = f"repos/{REPOSITORY}"
    comment = json_object(api(f"{repo}/issues/comments/{comment_id}"), "Pages promotion decision")
    user = comment.get("user")
    require(type(comment.get("id")) is int and comment["id"] == int(comment_id)
            and comment.get("issue_url") == f"https://api.github.com/{repo}/issues/{ISSUE}"
            and comment.get("html_url") == f"https://github.com/{REPOSITORY}/issues/{ISSUE}#issuecomment-{comment_id}"
            and comment.get("author_association") == "OWNER"
            and type(user) is dict and user.get("login") == "MGYamada" and user.get("type") == "User",
            "Pages promotion requires the owner's exact decision in Issue #882")
    require_unedited_decision(comment)
    body = comment.get("body")
    match = APPROVAL.fullmatch(body.strip()) if type(body) is str else None
    require(match is not None, "Pages decision must approve the exact candidate, asset and digests")
    return match.groupdict()


def read_asset(selected, *, api=github):
    endpoint = f"repos/{REPOSITORY}/releases/assets/{selected['asset']}"
    response = json_object(api(endpoint), "Pages site archive metadata")
    require(type(response.get("id")) is int and response["id"] == int(selected["asset"])
            and response.get("name") == ASSET_NAME and response.get("state") == "uploaded"
            and response.get("digest") == f"sha256:{selected['archive']}"
            and type(response.get("size")) is int and response["size"] > 0,
            "Pages release asset differs from the approved archive")
    return endpoint, response["size"]


def fetch_commits(root, selected):
    git(root, "fetch", "--no-tags", "--depth=1", "origin",
        selected["candidate"], selected["criteria"], selected["approval"])


def download_archive(endpoint, destination):
    with destination.open("xb") as stream:
        reply = subprocess.run(["gh", "api", "--header", "Accept: application/octet-stream", endpoint],
                               stdout=stream, timeout=300)
    require(reply.returncode == 0, "could not retrieve the approved Pages archive")


def prepare(root, comment_id, output, tag_commit, *, api=github, fetch=fetch_commits, download=download_archive):
    selected = decision(comment_id, api=api)
    require(selected["candidate"] == tag_commit, "Pages decision is for a different release tag")
    require(output.name == TAG and not os.path.lexists(output), "choose a new v0.3.2 site directory")
    endpoint, size = read_asset(selected, api=api)
    fetch(root, selected)
    approval = check_requirements(root, selected["criteria"], selected["approval"], api=api, candidate=tag_commit)
    raw = git(root, "--no-replace-objects", "show", f"{selected['criteria']}:{REQUIREMENTS}")
    require(digest(raw) == approval["requirements_sha256"], "Pages requirements differ from the approved bytes")
    scope = json_object(raw, REQUIREMENTS)["scope"]
    commit_tree = git(root, "--no-replace-objects", "rev-parse", f"{tag_commit}^{{tree}}").decode().strip()
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="qleisli-v032-pages-", dir=output.parent) as temporary:
        directory = Path(temporary)
        archive = directory / ASSET_NAME
        download(endpoint, archive)
        require(archive.stat().st_size == size and file_digest(archive) == selected["archive"],
                "downloaded Pages archive differs from the approved digest")
        extracted = directory / TAG
        extract_checked(read_archive(archive, prefix=TAG), extracted)
        report = check_retained_release(extracted, selected["manifest"])
        require(report["candidate"] == dict(product_version="0.3.2", commit=tag_commit, tree=commit_tree),
                "Pages manifest belongs to a different candidate tree")
        require(report["witness"]["asset"] == SEARCH_INDEX, "the Pages archive must check QPTL project search")
        check_project_reference(extracted / "api/qptl")
        check_pages_evidence(extracted, report, scope)
        extracted.rename(output)
    return selected["manifest"]
