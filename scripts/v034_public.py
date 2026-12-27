#!/usr/bin/env python3
"""Verify the public Qleisli tag, release and anonymous native download.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_ratification_packet import json_object
from check_release_ready import require
from check_release_tag import read_tag, verify_ssh
from v034_companion import GNU, TARGETS, encode, identity
from v034_transfer import put, read

TAG = "v0.3.4"
REPO = "MGYamada/Qleisli"
ORIGIN = "https://github.com/" + REPO
DOWNLOAD = ORIGIN + "/releases/download/" + TAG + "/"
API = "https://api.github.com/repos/" + REPO + "/releases/"
PHASES = {"public_initial": ("online", "fresh_offline"), "public_replay": ("replay",)}
LIMIT = 128 << 20


def filename(target):
    require(target in TARGETS, "unsupported public target")
    return "qleisli-0.3.4-" + target + (".tar.gz" if target == GNU else ".pkg")


NAMES = {"gmp-6.3.0.tar.xz", "INSTALL.md", "SHA256SUMS", "qleisli-0.3.4-source-and-relink.tar.gz",
         *(filename(target) for target in TARGETS)}


def positive(value):
    return type(value) is int and value > 0


def decision(selection):
    required = {"id", "tag_object", "tag_key", "tag_fingerprint", "assets"}
    require(type(selection) is dict and set(selection) == required and positive(selection["id"])
            and re.fullmatch("[a-f0-9]{40}", selection["tag_object"]), "invalid release selection")
    key = selection["tag_key"]
    require(re.fullmatch(r"ssh-ed25519 [A-Za-z0-9+/]+={0,2}", key), "expected a single comment-free tag key")
    raw = base64.b64decode(key.split()[1], validate=True)
    digest = base64.b64encode(sha256(raw).digest()).decode().rstrip("=")
    require(raw.startswith(b"\x00\x00\x00\x0bssh-ed25519\x00\x00\x00\x20") and len(raw) == 51
            and selection["tag_fingerprint"] == "SHA256:" + digest, "unexpected release signer")
    check_assets(selection["assets"], NAMES)


def check_assets(assets, names):
    require(type(assets) is dict and set(assets) == names, "wrong public manifest")
    for name, item in assets.items():
        require(type(item) is dict and set(item) == {"id", "bytes", "sha256"}
                and positive(item["id"]) and positive(item["bytes"]) and item["bytes"] <= LIMIT
                and re.fullmatch("sha256:[a-f0-9]{64}", item["sha256"]), "invalid asset selection")
    for field in ("id", "sha256"):
        require(len({a[field] for a in assets.values()}) == len(names), "repeated asset identity")
    require(assets["SHA256SUMS"]["bytes"] <= 8192, "oversized checksum list")


def verify_tag(name, source, key):
    """Read back only the historical SSH tag selected for public qualification."""
    require(name == TAG, "unexpected public tag")
    oid, signatures = read_tag(name, source)
    require(signatures == [b"SSH SIGNATURE"], "expected a single SSH signature")
    verify_ssh(oid, key)
    return oid


def tag(selection, source):
    decision(selection)
    # The dispatch pins both the key and tag object independently of the download.
    with TemporaryDirectory() as temp:
        key = Path(temp) / "release.pub"
        key.write_bytes((selection["tag_key"] + "\n").encode())
        actual = verify_tag(TAG, source, key)
    require(actual == selection["tag_object"], "unexpected signed release tag")


def anonymous(url, limit):
    return get_https(url, limit, {API + "tags/" + TAG, *(DOWNLOAD + n for n in NAMES)}, "0.3.4")


def get_https(url, limit, allowed, version):
    require(url in allowed and 0 < limit <= LIMIT,
            "unsupported public URL or size")
    # Never forward the job token, user configuration or authentication headers.
    args = ["/usr/bin/curl", "--disable", "--no-netrc", "--silent", "--fail", "--location",
            "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "4",
            "--connect-timeout", "20", "--max-time", "270", "--max-filesize", str(limit),
            "--user-agent", f"Qleisli-{version}-public-verification", url]
    data = subprocess.check_output(args, env={"LC_ALL": "C"}, timeout=280)
    require(0 < len(data) <= limit, "wrong public response size")
    return data


def manifest(data, selection):
    check_manifest(data, selection, TAG, NAMES)


def check_manifest(data, selection, tag, names):
    download = ORIGIN + "/releases/download/" + tag + "/"
    doc = json_object(data, "published Qleisli release")
    require(positive(doc["id"]) and doc["id"] == selection["id"] and doc["tag_name"] == tag
            and doc["html_url"] == ORIGIN + "/releases/tag/" + tag and doc["immutable"] is True
            and doc["draft"] is doc["prerelease"] is False and doc["published_at"], "wrong public release")
    assets = doc["assets"]
    require(type(assets) is list and len(assets) == len(names)
            and {item["name"] for item in assets} == names, "incorrect public assets")
    for item in assets:
        expected = selection["assets"][item["name"]]
        require(positive(item["id"]) and positive(item["size"]) and item["state"] == "uploaded"
                and item["browser_download_url"] == download + item["name"]
                and expected == dict(id=item["id"], bytes=item["size"], sha256=item["digest"]),
                "changed public asset")


def compare(data, entry):
    require(identity(data) == {"sha256": entry["sha256"], "bytes": entry["bytes"]}, "changed public download")


def preflight(selection, source):
    tag(selection, source)
    manifest(anonymous(API + "tags/" + TAG, 2 << 20), selection)


def acquire(selection, source, target, work):
    name = filename(target)
    preflight(selection, source)
    assets = selection["assets"]
    sums = assets["SHA256SUMS"]
    raw = anonymous(DOWNLOAD + "SHA256SUMS", sums["bytes"])
    compare(raw, sums)
    expected = "".join(assets[n]["sha256"][7:] + "  " + n + "\n" for n in sorted(NAMES - {"SHA256SUMS"}))
    require(raw == expected.encode(), "checksum coverage or order changed")
    package = assets[name]
    payload = anonymous(DOWNLOAD + name, package["bytes"])
    compare(payload, package)
    put(work / name, payload)
    put(work / "public-download.json", encode(receipt(selection, target)))


def receipt(selection, target):
    name = filename(target)
    return dict(release_id=selection["id"], tag=TAG, tag_object=selection["tag_object"],
                signer=selection["tag_fingerprint"], manifest=identity(encode(selection["assets"])),
                sums=selection["assets"]["SHA256SUMS"], package=selection["assets"][name], url=DOWNLOAD + name,
                anonymous=True)


def observation(selection, target, work):
    observed = json_object(read(work / "public-download.json", 8192), "public download")
    require(observed == receipt(selection, target), "public download receipt changed")
    compare(read(work / filename(target), LIMIT), observed["package"])
    return observed
