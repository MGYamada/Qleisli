"""Authenticate v0.3.2 from the public download route and observe native first use.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import zlib

from check_distribution import digest, git, require
from check_signed_v032 import ISSUER, check_clock
from check_v032_draft import PACKAGES, ROOT, SOURCE, install_mac, save
from check_v032_online_linux import BASELINE, RECEIPT
from check_v032_wide_package import check as check_wide
from rehearse_macos_pkg import first_use, inventory

REF = "refs/tags/v0.3.2"
TAG = "1ccc42035caeead71bb0f7a675a834832ee915fe"
TREE = "0e541ea5c59d1e0e860dfb4170421eeca719354d"
URL = "https://github.com/MGYamada/Qleisli/releases/download/v0.3.2/"
HANDOFF = "sha256:cb0ef0055a3c600496be0f5ec308b3c7cd527995f1d3679361ff1d28b6fe802a"
ENVELOPE = "ef7c63c355f8ba91828609ee0939a5ea13028316ed0adb7af91632fd0da4e981"
SUMS = "9a9c4637a19c0c4b7c0e60ad5b23db4df1345cc9330a7534f41e657ddc7bc943"


def trusted(inputs, target):
    key = base64.b64decode(inputs["public_key"], validate=True)
    raw = base64.b64decode(inputs["handoff"], validate=True)
    require("sha256:" + digest(key) == ISSUER and "sha256:" + digest(raw) == HANDOFF, "wrong issuer inputs")
    trust = json.loads(raw)
    require(trust["key_sha256"] == ISSUER and trust["source"] == SOURCE and trust["clock"] == "system_utc"
            and trust["max_offline_seconds"] == 604800, "wrong approved trust parameters")
    return key, trust["targets"][target], trust["trusted_files"]


def download(url, dest, limit):
    with dest.open("xb") as f:
        subprocess.run(["curl", "-q", "--fail", "--silent", "--show-error", "--location",
                        "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "5",
                        "--retry", "2", "--max-time", "180", "--max-filesize", str(max(limit, 1048576)),
                        url], stdout=f, check=True, timeout=420)


def acquire(work, target, inputs, fetch=download):
    key, pins, files = trusted(inputs, target)
    (work / "issuer.pub").write_bytes(key)
    _, name, size, sha, _, _ = PACKAGES[target]
    expected = {n: (v["bytes"], v["sha256"][7:]) for n, v in files.items()}
    expected.update({name: (size, sha), "SHA256SUMS": (670, SUMS), "AUTHENTICATION.json": (31462, ENVELOPE)})
    seen = {}
    for file, (length, expected_digest) in expected.items():
        path = work / file
        fetch(URL + file, path, length)
        require(not path.is_symlink() and path.is_file() and path.stat().st_size == length
                and digest(path.read_bytes()) == expected_digest, "unexpected download " + file)
        seen[file] = dict(bytes=length, sha256="sha256:" + expected_digest)
    bundle = json.loads((work / "AUTHENTICATION.json").read_bytes())[target]
    for part in ("snapshot", "policy", "revocations"):
        require("sha256:" + digest(bundle[part].encode("ascii")) == pins[part + "_sha256"], "stale input")
    clock = check_clock()
    # Hash the verifier and instructions against the independent input before execution.
    result = subprocess.check_output([sys.executable, "-I", "-B", "verify-qleisli.py", "--utc-confirmed",
                                      "--target", target, "--policy-sha256", pins["policy_sha256"],
                                      "--key", "issuer.pub", name, "INSTALL.md", "SHA256SUMS", "verify-qleisli.py"],
                                     cwd=work, timeout=60)
    report = json.loads(result)
    require(report["target"] == target and set(report["verified_assets"]) == seen.keys() - {"AUTHENTICATION.json"},
            "incomplete acquisition")
    sums = (work / "SHA256SUMS").read_text().splitlines()
    for file in (name, "verify-qleisli.py", "INSTALL.md"):
        require(seen[file]["sha256"][7:] + "  " + file in sums, "missing checksum")
    return dict(downloads=seen, clock=clock, verified=report, asset_url=URL + name)


def linux_inputs(inputs):
    result = []
    for key, sha in (("linux_receipt", RECEIPT), ("linux_policy", BASELINE)):
        compressed = base64.b64decode(inputs[key], validate=True)
        decoder = zlib.decompressobj()
        blob = decoder.decompress(compressed, 100000)
        require(decoder.eof and not decoder.unused_data and digest(blob) == sha, "wrong Linux comparison input")
        result.append(blob)
    return result


def linux(work, archive, inputs):
    from verify_linux_public_archive import verify_public_archive

    require(platform.machine() == "x86_64" and platform.freedesktop_os_release()["VERSION_ID"] == "24.04"
            and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39", "wrong Linux host")
    receipt, policy = linux_inputs(inputs)
    source = work / "release-source"
    subprocess.run(["git", "clone", "--quiet", "--local", "--no-checkout", ROOT, source], check=True)
    git(source, "checkout", "--quiet", "--detach", SOURCE)
    return verify_public_archive(source, archive, URL + archive.name, receipt, RECEIPT, policy, online_netns=None)


def exercise_mac(prefix, target):
    _, _, _, _, cli, checker = PACKAGES[target]
    before = inventory(prefix)
    require(before["bin/qleisli"]["sha256"] == cli and before["bin/qleisli-kernel"]["sha256"] == checker,
            "wrong installed executable")
    observed = first_use(prefix)
    wide = check_wide(prefix, cli, checker)
    require(before == inventory(prefix), "first use modified the installation")
    return dict(macos=platform.mac_ver()[0], location=str(prefix), first_use=observed, wide_phase=wide,
                executables={n: before[n] for n in ("bin/qleisli", "bin/qleisli-kernel")})


def launch(work, target, inputs):
    acquisition = acquire(work, target, inputs)
    archive = work / PACKAGES[target][1]
    if target.endswith("darwin"):
        from sign_macos_package import require_native_target
        require_native_target(target)
        require(platform.mac_ver()[0].startswith("15."), "wrong macOS baseline")
        observed = exercise_mac(install_mac(work, target, archive), target)
    else:
        observed = linux(work, archive, inputs)
    wide = observed["wide_phase"]
    require(len(wide["coefficients"]) == 10 and len(wide["checked_phases"]) == 6, "incomplete checks")
    require(digest(archive.read_bytes()) == PACKAGES[target][3], "download changed")
    return dict(target=target, host=platform.platform(), controller=inputs["source_commit"], tag_object=TAG,
                source=SOURCE, tree=TREE, run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                acquisition=acquisition, observed=observed)


def main(target):
    inputs = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())["inputs"]
    require(os.geteuid() != 0 and not any(os.environ.get(k) for k in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL")),
            "unexpected launch context")
    require(os.environ["GITHUB_REPOSITORY"] == "MGYamada/Qleisli" and os.environ["GITHUB_ACTOR"] == "MGYamada"
            and os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch" and os.environ["GITHUB_RUN_ATTEMPT"] == "1"
            and os.environ["GITHUB_REF"] == "refs/heads/codex/v032-draft-native-checks"
            and os.environ["GITHUB_SHA"] == os.environ["GITHUB_WORKFLOW_SHA"] == inputs["source_commit"]
            and git(ROOT, "rev-parse", "HEAD").decode().strip() == inputs["source_commit"], "wrong verification ref")
    for rev, expected in ((REF, TAG), (REF + "^{}", SOURCE), (REF + "^{tree}", TREE)):
        require(git(ROOT, "rev-parse", rev).decode().strip() == expected, "wrong tag or candidate")
    dest = Path(os.environ["RUNNER_TEMP"]).resolve()
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        data = launch(Path(tmp).resolve(), target, inputs)
    save(dest / "public-verification.json", data)
    print("Verified authenticated public download, installation and native first use for", target)


if __name__ == "__main__":
    main(sys.argv[1])
