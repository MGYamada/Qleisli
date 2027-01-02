#!/usr/bin/env python3
"""Bind public v0.3.6 downloads to the signed tag, reviewed files and three candidate replays.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from contextlib import chdir
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import exact_keys, json_object
from check_release_ready import require
import check_release_tag as tags
from native_companion import TARGETS, encode, pin
from v034_inputs import CONTROLLER, git, positive
from v034_native import upstream
import v034_public as downloads
from v034_transfer import digest, put, read
from v035_public import inventory, selection
from verify_v033_acquisition import pin as checked_pin

VERSION = "0.3.6"
TAG = "v" + VERSION
LATEST = "v0.3.5"
SOURCE = "7b8cbc37c04b86e091ea411fb245b13b49c8184e"
CRITERIA = "e9a453139da7e16dc4dd16f0bbb777c0cda0bf7a"
APPROVAL = "9be0efe1c79b4e6c41f1513163ac2351cb2631b9"
SIGNER = "870babfe207a9e9db7d6f2e515329e5001d3bb8133aea66d98aa2afb757f738f"
# Canonical D12 inventory, then the same bytes bound to the reviewed release,
# seven GitHub asset IDs and the annotated tag object before publication.
INVENTORY = "5b036b99bdd0a0796e8ca8fc4e39602730e836ac09e052a46aa990be922b4fa8"
RELEASE_SHA256 = "1544226453a15f14e30b5bb456a7f55cc1e430edbcb28a2716dd52bcbe6437b8"
# SHA-256 of encode(selection(...)) with the authenticated candidate issuance
# and replay for that target, both measured digests and the original support ZIP.
SELECTIONS = {
    "aarch64-apple-darwin": "ed3f6f9d8ebc12f32df0d9dd123ebeb0c2b571d37ff8cfe5340dde97b917981c",
    "x86_64-apple-darwin": "b878d4f846faaaeccec230d0179b5ed43a846cc8b19c0fd7579ebe1ac7b659d2",
    "x86_64-unknown-linux-gnu": "bbf664ff61ab0f50013665a7ebe36df0e1d757f6afed49020463f81d70f1f4b5",
}
DOWNLOAD = downloads.ORIGIN + "/releases/download/" + TAG + "/"
RELEASE = downloads.API + "tags/" + TAG
NAMES = {"gmp-6.3.0.tar.xz", "INSTALL.md", "SHA256SUMS", f"qleisli-{VERSION}-source-and-relink.tar.gz",
         *(upstream(t, version=VERSION) for t in TARGETS)}
URLS = {RELEASE, downloads.API + "latest", *(DOWNLOAD + name for name in NAMES)}


def decision(release):
    exact_keys(release, {"id", "tag_object", "assets"}, "public v0.3.6 release")
    downloads.check_assets(release["assets"], NAMES)
    require(digest(encode(inventory(release["assets"]))) == INVENTORY, "public assets differ from D12")
    require(digest(encode(release)) == RELEASE_SHA256, "different signed tag, release or asset IDs")


def trust_root(release, target, authority):
    decision(release)
    require(target in TARGETS, "unsupported public target")
    checked_pin(authority)
    return dict(format="qleisli.v036-public-trust", version=1, tag=TAG, origin=downloads.ORIGIN,
                signer_commit=CRITERIA, signer_sha256=SIGNER, release=release, target=target,
                candidate_selection_sha256=SELECTIONS[target], key_sha256=authority)


def check_selection(plan, target, snapshot):
    host = plan["hosts"][target]
    root = trust_root(plan["release"], target, host["authority_sha256"])
    require(digest(encode(selection(plan, target, snapshot))) == SELECTIONS[target],
            "changed candidate issuance, replay, build or platform")
    require(snapshot["test_scope"]["trust_root_id"] == pin(encode(root)), "wrong public trust root")
    name = upstream(target, version=VERSION)
    require(inventory(plan["release"]["assets"])[name] == snapshot["upstream_asset"],
            "signed inventory differs from the published installer")


def tag(release, source, *, remote):
    decision(release)
    require(source == SOURCE, "wrong v0.3.6 product commit")
    require(digest(git("show", f"{CRITERIA}:release/{TAG}-signer.txt")) == SIGNER, "wrong signer record")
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


def download(release, name):
    item = release["assets"][name]
    raw = anonymous(DOWNLOAD + name, item["bytes"])
    downloads.compare(raw, item)
    return raw


def preflight(release, source):
    """Recheck all names, IDs, hashes and the complete checksum list on each new host."""
    tag(release, source, remote=True)
    current = json_object(anonymous(downloads.API + "latest", 2 << 20), "current default")
    require(current["tag_name"] == LATEST and current["id"] == 499686403
            and current["html_url"] == downloads.ORIGIN + "/releases/tag/" + LATEST
            and current["draft"] is current["prerelease"] is False and current["immutable"] is True,
            "unexpected default release")
    downloads.check_manifest(anonymous(RELEASE, 2 << 20), release, TAG, NAMES)
    expected = "".join(release["assets"][n]["sha256"][7:] + "  " + n + "\n" for n in sorted(NAMES - {"SHA256SUMS"}))
    require(download(release, "SHA256SUMS") == expected.encode("ascii"), "checksum coverage or order changed")


def verify_all(release, source):
    preflight(release, source)
    for name in sorted(NAMES - {"SHA256SUMS"}):
        download(release, name)


def audit_record(plan, plan_sha256, run_id):
    return dict(format="qleisli.v036-public-downloads", version=1, release_authority=False,
                plan_sha256=plan_sha256, controller=plan["controller"], source=plan["source"],
                run_id=positive(run_id), attempt=1, tag=TAG, signer_sha256=SIGNER, latest=LATEST,
                anonymous=True, release=plan["release"], urls={name: DOWNLOAD + name for name in NAMES})


def audit(plan, plan_sha256, run_id):
    verify_all(plan["release"], plan["source"])
    return encode(audit_record(plan, plan_sha256, run_id))


def receipt(plan, target, plan_sha256, run_id):
    release = plan["release"]
    name = upstream(target, version=VERSION)
    return dict(release_id=release["id"], tag=TAG, tag_object=release["tag_object"], signer_sha256=SIGNER,
                audit_sha256=digest(encode(audit_record(plan, plan_sha256, run_id))), sums=release["assets"]["SHA256SUMS"],
                package=release["assets"][name], url=DOWNLOAD + name, anonymous=True)


def acquire(plan, target, work, plan_sha256, run_id, audit_sha256):
    """Acquire the versioned installer only after matching this run's separate download audit."""
    expected = receipt(plan, target, plan_sha256, run_id)
    require(expected["audit_sha256"] == audit_sha256, "wrong seven-file download record")
    release = plan["release"]
    preflight(release, plan["source"])
    name = upstream(target, version=VERSION)
    put(work / name, download(release, name))
    put(work / "public-download.json", encode(expected))


def observation(plan, target, work, plan_sha256, run_id):
    expected = receipt(plan, target, plan_sha256, run_id)
    require(read(work / "public-download.json", 8192) == encode(expected), "changed download receipt")
    downloads.compare(read(work / upstream(target, version=VERSION), downloads.LIMIT), expected["package"])
    return expected


def check_local(path):
    require(not any(os.environ.get(k) for k in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_V036_TRANSFER_KEY")),
            "run the public check without workflow credentials")
    raw = read(path, 16384)
    require(digest(raw) == RELEASE_SHA256, "different public release selection")
    release = json_object(raw, "reviewed public release")
    verify_all(release, SOURCE)
    return dict(format="qleisli.v036-public-readback", version=1, release_authority=False,
                tag=TAG, source=SOURCE, latest=LATEST, signer_sha256=SIGNER, selection_sha256=RELEASE_SHA256,
                release=release, urls={name: DOWNLOAD + name for name in NAMES})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", type=Path, required=True)
    sys.stdout.buffer.write(encode(check_local(parser.parse_args().release)))
