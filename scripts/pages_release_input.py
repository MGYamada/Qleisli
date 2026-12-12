"""Select an exact release site for the protected-main Pages publisher.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from pathlib import Path
import re
import subprocess
import tarfile

from assemble_release_site import check_retained_release
from v032_pages_input import REQUEST as V032_REQUEST, TAG as V032_TAG, prepare as prepare_v032
from check_ratification_packet import PacketError, json_object
from check_release_ready import COMMIT, SHA, require
from stable_readiness import WORKFLOW_PATH, github

REPOSITORY = "MGYamada/Qleisli"
VERSION = "0.3.1"
TAG = f"v{VERSION}"


def parse_request(request):
    local = V032_REQUEST.fullmatch(request)
    if local:
        return V032_TAG, local[1]
    match = re.fullmatch(r"([1-9][0-9]{0,19}):([1-9][0-9]{0,8})", request)
    require(match is not None, "Pages release requires RUN_ID:ATTEMPT or v0.3.2:COMMENT_ID")
    return match.groups()


def release_tag(repo, name, api):
    tag = json_object(api(f"{repo}/git/ref/tags/{name}"), "Pages release tag")
    require(tag["ref"] == f"refs/tags/{name}", "Pages release tag differs")
    obj = tag["object"]
    require(COMMIT.fullmatch(obj["sha"]), "invalid Pages release tag object")
    if obj["type"] == "tag":
        annotated = json_object(api(f"{repo}/git/tags/{obj['sha']}"), "annotated Pages release tag")
        require(annotated["sha"] == obj["sha"] and annotated["tag"] == name, "annotated Pages release tag differs")
        obj = annotated["object"]
    require(obj["type"] == "commit" and COMMIT.fullmatch(obj["sha"]), "Pages tag must select a commit")
    return obj["sha"]


def select(request, api=github):
    run_id, attempt = parse_request(request)
    require(run_id != V032_TAG, "use --extract-site for a v0.3.2 Pages decision")
    repo = f"repos/{REPOSITORY}"
    commit = release_tag(repo, TAG, api)

    run = f"{repo}/actions/runs/{run_id}/attempts/{attempt}"
    metadata = json_object(api(run), "Pages release run")
    require(metadata["id"] == int(run_id) and metadata["run_attempt"] == int(attempt)
            and metadata["head_repository"]["full_name"] == REPOSITORY
            and metadata["path"] == WORKFLOW_PATH and metadata["event"] == "push"
            and metadata["head_branch"] == TAG and metadata["head_sha"] == commit
            and metadata["status"] == "completed" and metadata["conclusion"] == "success",
            "Pages release requires a successful run for the exact release tag")
    jobs = json_object(api(f"{run}/jobs?per_page=100"), "Pages release jobs")["jobs"]
    for name in ("check-versioned-site", "release-readiness"):
        matches = [job for job in jobs if job["name"] == name]
        require(len(matches) == 1 and matches[0]["conclusion"] == "success",
                f"Pages release requires one successful {name} job")
    suffix = f"{commit}-{attempt}"
    return dict(run_id=run_id, attempt=attempt, commit=commit, site_name=f"versioned-site-{suffix}",
                readiness_name=f"{TAG}-release-readiness-{suffix}")


def manifest_digest(selected, raw, release):
    packet = json_object(raw, "Pages release readiness")
    pair = packet["verified_pair"]
    context = packet["context"]
    require(packet["format"] == "qleisli.release-readiness" and type(packet["version"]) is int
            and packet["version"] == 1 and packet["status"] == "ready-scoped-candidate"
            and packet["release_scope"] == "reviewed-v0.3.1-requirements"
            and packet["product_version"] == pair["product_version"] == VERSION
            and pair["format"] == "qleisli.v031-pre-tag-pair"
            and type(pair["version"]) is int and pair["version"] == 1
            and pair["context"] == context, "missing v0.3.1 release readiness for the checked pair")
    require(context["repository"] == REPOSITORY and context["event"] == "push"
            and all(context[key] == selected[key] for key in ("run_id", "attempt", "commit"))
            and COMMIT.fullmatch(context["tree"]), "Pages readiness refers to a different release run or attempt")
    artifacts = pair["artifacts_sha256"]
    require(all(SHA.fullmatch(artifacts[key]) for key in ("site_manifest", "crate")),
            "missing checked site or package digest")
    sha256 = artifacts["site_manifest"]
    require(not release.is_symlink() and release.name == TAG, "expected the versioned release site directory")
    receipt = check_retained_release(release, sha256)
    require(receipt["candidate"] == dict(product_version=VERSION, commit=selected["commit"], tree=context["tree"]),
            "Pages artifact identifies a different release candidate")
    return sha256


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request")
    parser.add_argument("--github-output", type=Path)
    parser.add_argument("--readiness", type=Path)
    parser.add_argument("--site", type=Path)
    parser.add_argument("--extract-site", type=Path)
    args = parser.parse_args()
    try:
        if args.extract_site is not None:
            version, comment_id = parse_request(args.request)
            require(version == V032_TAG and args.github_output is None and args.readiness is None and args.site is None,
                    "extract one approved v0.3.2 site at a time")
            print(prepare_v032(Path.cwd(), comment_id, args.extract_site,
                               release_tag(f"repos/{REPOSITORY}", V032_TAG, github)))
            return
        selected = select(args.request)
        if args.github_output is not None:
            require(args.readiness is None and args.site is None, "select or verify one Pages release at a time")
            with args.github_output.open("a", encoding="utf-8") as handle:
                for key in ("run_id", "site_name", "readiness_name"):
                    handle.write(f"{key}={selected[key]}\n")
        else:
            require(args.readiness is not None and args.site is not None, "supply the readiness record and site")
            print(manifest_digest(selected, args.readiness.read_bytes(), args.site))
    except (PacketError, KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError, tarfile.TarError) as failure:
        parser.exit(1, f"Pages release input: {failure}\n")


if __name__ == "__main__":
    main()
