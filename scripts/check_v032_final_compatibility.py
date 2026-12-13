"""Replay the three compatibility suites on expanded production packages.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from hashlib import sha256
from pathlib import Path
import json
import os
import platform
import subprocess
import sys
import zipfile

from check_legacy_r3_compatibility import check as matrices
from check_r3_gate_compatibility import check as gates
from check_v032_draft import PACKAGES, SOURCE, api, file_digest, require, save
from check_v032_wide_package import check as coefficients
from legacy_kernel import load_pins
from notarize_macos_package import isolated_process, verify_network_isolation
from sign_macos_package import checked_product, require_native_target
from v032_distribution import check_product

# Only the legacy reader and its provenance come from the earlier CI archive.
ARCHIVES = {
    "aarch64-apple-darwin": (49034115246, 16642874033, 74685780,
                             "8be52fad161d97e27bdbaab98c6ddf9ed29ccf84643c7ba8af9ac0a898537a52"),
    "x86_64-apple-darwin": (49034117380, 16643647542, 79630702,
                            "db418e2e568a7686bc71abe205883cb17243eec3949f0f392c129fb1a6f182d6"),
}


def validate(path, size, digest):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == size
            and file_digest(path) == digest, "input identity changed")


def fetch(work, target):
    ident, name, size, digest, _, _ = PACKAGES[target]
    release = json.loads(api("releases/480758404"))
    require(release["id"] == 480758404 and release["draft"] is True and release["published_at"] is None
            and release["tag_name"] == "v0.3.2" and release["target_commitish"] == SOURCE, "wrong draft")
    asset, = [a for a in release["assets"] if a["id"] == ident]
    require(asset["state"] == "uploaded" and asset["name"] == name and asset["size"] == size
            and asset["digest"] == "sha256:" + digest, "wrong installer")
    with (work / name).open("xb") as stream:
        stream.write(api(f"releases/assets/{ident}", download=True))
    validate(work / name, size, digest)
    _, artifact, length, checksum = ARCHIVES[target]
    archive = work / "verified-input.zip"
    with archive.open("xb") as stream:
        subprocess.run(["gh", "api", "--method", "GET",
                        f"repos/MGYamada/Qleisli/actions/artifacts/{artifact}/zip"],
                       check=True, stdout=stream, timeout=300)
    validate(archive, length, checksum)


def validate_legacy_receipt(receipt, target):
    pins = load_pins()
    source = pins["source"]
    entry = pins["targets"][target]
    require(receipt["format"] == "qleisli.legacy-kernel" and receipt["version"] == 1
            and receipt["target"] == target and receipt["product_version"] == source["version"] == "0.3.1"
            and receipt["checker_sha256"] == entry["checker_sha256"], "wrong v0.3.1 receipt")
    if target == "aarch64-apple-darwin":
        require(receipt["route"] == "release" and receipt["archive"]["sha256"] == entry["archive_sha256"]
                and receipt["archive"]["filename"] == entry["archive"], "unexpected v0.3.1 release")
    else:
        # The pinned Intel build came from the verified tag-build cache.
        expected = {key: source[key] for key in ("tag", "commit", "toolchain")}
        require(target == "x86_64-apple-darwin" and receipt["route"] == "tag-build"
                and receipt["cache"] == "hit" and receipt["source"] == expected, "unexpected v0.3.1 build")


def prepare_legacy(work, target):
    run, _, length, digest = ARCHIVES[target]
    archive = work / "verified-input.zip"
    validate(archive, length, digest)
    control = work / "reference"
    pins = load_pins()["targets"][target]
    with zipfile.ZipFile(archive) as z:
        ctx = f"source_commit={SOURCE}\nworkflow_commit={SOURCE}\nrun_id={run}\nrun_attempt=1\n"
        require(z.read("evidence/run-context.txt") == ctx.encode(), "wrong original workflow")
        receipt = json.loads(z.read("evidence/legacy-kernel.json"))
        validate_legacy_receipt(receipt, target)
        reader = z.read("evidence/v0.3.1-compatibility-checker")
        require(sha256(reader).hexdigest() == pins["checker_sha256"], "wrong v0.3.1 checker")
        with control.open("xb") as stream:
            stream.write(reader)
        control.chmod(0o700)
    return (control, pins["checker_sha256"])


def replay(work, target):
    require(not any(os.environ.get(k) for k in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL")),
            "unexpected environment")
    _, name, size, digest, cli, kernel = PACKAGES[target]
    validate(work / name, size, digest)
    reference = prepare_legacy(work, target)
    product, root = checked_product(work / name, target, "15.0", "XG8FD487GZ", work / "expanded")
    check_product(product, target)
    candidate = (root / "bin/qleisli-kernel", kernel)
    compiler = (root / "bin/qleisli", cli)
    isolation = verify_network_isolation()
    wide = coefficients(root, cli, kernel, legacy=reference, runner=isolated_process)
    finite = matrices(reference, candidate, runner=isolated_process)
    exact = gates(compiler, reference, candidate, runner=isolated_process)
    require(len(finite["cases"]) == 20 and len(exact["cases"]) == 12, "incomplete coverage")
    for path, expected in (reference, compiler, candidate):
        require(file_digest(path) == expected, "executable changed")
    validate(work / name, size, digest)
    save(work / "comparison.json", dict(target=target, source=SOURCE, macos=platform.mac_ver()[0],
         host=platform.machine(), controller=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
         attempt=os.environ["GITHUB_RUN_ATTEMPT"], archive=digest, original=ARCHIVES[target],
         isolation=isolation, wide=wide, matrices=finite, gates=exact))
    print("Verified scalar profiles, 20 matrices, 12 gates and mixed-checker refusals.")


if __name__ == "__main__":
    mode, directory, native = sys.argv[1:]
    require(native in ARCHIVES and platform.mac_ver()[0].startswith("15."), "expected macOS 15")
    require_native_target(native)
    {"fetch": fetch, "replay": replay}[mode](Path(directory).resolve(strict=True), native)
