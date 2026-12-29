#!/usr/bin/env python3
"""Check the exact v0.3.5 release against its signed tag, D12 inventory and candidate replays.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from contextlib import chdir
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import exact_keys, json_object
from check_release_ready import COMMIT, require
import check_release_tag as tags
from v034_inputs import CONTROLLER, git, positive
from v034_native import upstream
import v034_public as downloads
from v034_transfer import digest, put, read
from v035_companion import GNU, TARGETS, VERSION, encode, pin
from verify_v033_acquisition import pin as checked_pin

SOURCE = "4312c24f295ab824b2bade6ecd78b0407a4e13ac"
TAG = "v" + VERSION
LATEST = "v0.3.4"
DOWNLOAD = downloads.ORIGIN + "/releases/download/" + TAG + "/"
RELEASE = downloads.API + "tags/" + TAG
NAMES = {"gmp-6.3.0.tar.xz", "INSTALL.md", "SHA256SUMS", f"qleisli-{VERSION}-source-and-relink.tar.gz",
         *(upstream(t, version=VERSION) for t in TARGETS)}
URLS = {RELEASE, downloads.API + "latest", *(DOWNLOAD + name for name in NAMES)}

# Reviewed signer record in the approved requirements, independent of dispatch and release metadata.
CRITERIA = "866bd469a15c85c73baa00ea4e709e52beaf81bd"
APPROVAL = "4df0fe89c50d033015449d357bbac186e4e14be1"
SIGNER = "870babfe207a9e9db7d6f2e515329e5001d3bb8133aea66d98aa2afb757f738f"
# SHA-256 of encode({name: {bytes, sha256}}) for all seven D12 files, excluding GitHub IDs.
INVENTORY = "c6542c06d75f39f7edfbb541de38b56a6fce9130e8606bdf6dcb1c9ec9d1f1a0"
# SHA-256 of encode(selection(...)) using the original issued and verified candidate bytes.
SELECTIONS = {
    "aarch64-apple-darwin": "dba4ab359ebc3188afd5cc395f2094af0b75bc07f83b2b3e077ad7d51d75fe2a",
    "x86_64-apple-darwin": "9f5c115f6185d05e0f006eaf09c326985532be6d14b5b35a04836072012357a1",
    "x86_64-unknown-linux-gnu": "56538f7fa43d490f79a1df55f5f77c069bbae4eef7a6daa4fb657c8deb8092b4",
}


def inventory(assets):
    return {name: dict(bytes=row["bytes"], sha256=row["sha256"]) for name, row in assets.items()}


def decision(release):
    exact_keys(release, {"id", "tag_object", "assets"}, "public release")
    positive(release["id"])
    require(COMMIT.fullmatch(release["tag_object"]), "expected the reviewed annotated tag object")
    downloads.check_assets(release["assets"], NAMES)
    require(digest(encode(inventory(release["assets"]))) == INVENTORY, "public assets differ from D12")


def selection(plan, target, snapshot):
    host = plan["hosts"][target]
    fixed = {k: plan[k] for k in ("source", "tree", "companion", "companion_tree", "base", "approval",
                                  "requirements_sha256", "support", "support_sha256")}
    fixed.update(target=target, candidate_id=snapshot["candidate_id"],
                 previous_replay_id=snapshot["test_scope"]["previous_replay_id"],
                 build_sha256=host["build_sha256"], platform_sha256=host["platform_sha256"], os_abi=host["os_abi"])
    if target != GNU:
        fixed.update(team_sha256=digest(host["apple_team"].encode("ascii")))
    return fixed


def trust_root(release, target, authority):
    """Bind the reviewed public release to the acquisition signature, independent of run and pass."""
    decision(release)
    require(target in TARGETS, "unsupported public target")
    checked_pin(authority)
    return dict(format="qleisli.v035-public-trust", version=1, tag=TAG, origin=downloads.ORIGIN,
                signer_commit=CRITERIA, signer_sha256=SIGNER, release=release, target=target,
                candidate_selection_sha256=SELECTIONS[target], key_sha256=authority)


def check_selection(plan, target, snapshot):
    require(digest(encode(selection(plan, target, snapshot))) == SELECTIONS[target],
            "changed candidate evidence, build, host or support selection")
    release = plan["release"]
    root = trust_root(release, target, plan["hosts"][target]["authority_sha256"])
    require(snapshot["test_scope"]["trust_root_id"] == pin(encode(root)), "wrong public trust root")
    name = upstream(target, version=VERSION)
    require(inventory(release["assets"])[name] == snapshot["upstream_asset"], "different signed public package")


def tag(release, source, *, remote):
    decision(release)
    require(source == SOURCE, "wrong v0.3.5 product commit")
    signer = git("show", f"{CRITERIA}:release/{TAG}-signer.txt")
    require(digest(signer) == SIGNER, "unexpected release signer record")
    if remote:
        origin = git("remote", "get-url", "origin").decode().strip()
        require(origin in (downloads.ORIGIN, downloads.ORIGIN + ".git"), "unexpected release origin")
    expected = release["tag_object"]
    with chdir(CONTROLLER):
        actual = tags.verify(TAG, source, ssh_key=None, openpgp_fingerprint=None,
                             remote_object=expected if remote else None, criteria_commit=CRITERIA,
                             approval_commit=APPROVAL)
    require(actual == expected, "wrong signed tag object")


def anonymous(url, limit):
    return downloads.get_https(url, limit, URLS, VERSION)


def preflight(release, source):
    tag(release, source, remote=True)
    latest = json_object(anonymous(downloads.API + "latest", 2 << 20), "current default")
    require(latest["tag_name"] == LATEST and latest["html_url"] == downloads.ORIGIN + "/releases/tag/" + LATEST
            and latest["draft"] is latest["prerelease"] is False, "unexpected default release")
    downloads.check_manifest(anonymous(RELEASE, 2 << 20), release, TAG, NAMES)


def asset(release, name):
    item = release["assets"][name]
    raw = anonymous(DOWNLOAD + name, item["bytes"])
    downloads.compare(raw, item)
    return raw


def checksums(release):
    raw = asset(release, "SHA256SUMS")
    expected = "".join(release["assets"][n]["sha256"][7:] + "  " + n + "\n"
                       for n in sorted(NAMES - {"SHA256SUMS"}))
    require(raw == expected.encode("ascii"), "checksum coverage or order changed")


def audit_record(plan, plan_sha256, run_id):
    return dict(format="qleisli.v035-public-downloads", version=1, release_authority=False,
                plan_sha256=plan_sha256, controller=plan["controller"], source=plan["source"],
                run_id=positive(run_id), attempt=1, tag=TAG, signer_sha256=SIGNER, latest=LATEST,
                anonymous=True, release=plan["release"], urls={name: DOWNLOAD + name for name in NAMES})


def verify_all(release, source):
    """Read every asset without saving or executing any downloaded file."""
    preflight(release, source)
    checksums(release)
    for name in sorted(NAMES - {"SHA256SUMS"}):
        asset(release, name)


def audit(plan, plan_sha256, run_id):
    verify_all(plan["release"], plan["source"])
    return encode(audit_record(plan, plan_sha256, run_id))


def receipt(plan, target, plan_sha256, run_id):
    release = plan["release"]
    name = upstream(target, version=VERSION)
    audit_sha256 = digest(encode(audit_record(plan, plan_sha256, run_id)))
    return dict(release_id=release["id"], tag=TAG, tag_object=release["tag_object"], signer_sha256=SIGNER,
                audit_sha256=audit_sha256, sums=release["assets"]["SHA256SUMS"], package=release["assets"][name],
                url=DOWNLOAD + name, anonymous=True)


def acquire(plan, target, work, plan_sha256, run_id, audit_sha256):
    """Repeat the release and package checks independently on the selected native host."""
    expected = receipt(plan, target, plan_sha256, run_id)
    require(expected["audit_sha256"] == audit_sha256, "wrong seven-file download record")
    preflight(plan["release"], plan["source"])
    checksums(plan["release"])
    name = upstream(target, version=VERSION)
    put(work / name, asset(plan["release"], name))
    put(work / "public-download.json", encode(expected))


def observation(plan, target, work, plan_sha256, run_id):
    expected = receipt(plan, target, plan_sha256, run_id)
    require(read(work / "public-download.json", 8192) == encode(expected), "changed public download receipt")
    downloads.compare(read(work / upstream(target, version=VERSION), downloads.LIMIT), expected["package"])
    return expected


def check_local(path, expected):
    """Allow independent verification before the issuer reviews the public acquisition policy."""
    require(not any(os.environ.get(k) for k in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_V035_TRANSFER_KEY")),
            "run the public check without workflow credentials")
    raw = read(path, 16384)
    require(digest(raw) == expected, "different reviewed release selection")
    release = json_object(raw, "reviewed public release")
    verify_all(release, SOURCE)
    return dict(format="qleisli.v035-public-readback", version=1, release_authority=False,
                tag=TAG, source=SOURCE, latest=LATEST, signer_sha256=SIGNER, selection_sha256=expected,
                release=release, urls={name: DOWNLOAD + name for name in NAMES})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", type=Path, required=True)
    parser.add_argument("--release-sha256", required=True, help="Bare SHA-256 of the reviewed release JSON")
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(check_local(args.release, args.release_sha256)))
