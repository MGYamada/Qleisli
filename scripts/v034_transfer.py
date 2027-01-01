#!/usr/bin/env python3
"""Send a second, separately encrypted copy of one verified v0.3.4 installer to clean hosts.

The signing job has only the public certificate. The verification job
receives its temporary key for one step. Never reuse the retention key.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import base64
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import json_object
from retain_macos_package import encrypt, openssl, recipient, require

CERT = Path(__file__).resolve().parents[1] / "release/v0.3.4-qualification.pem"
PIN = "06c2b7e5caf9c8bfab7eee9c35cc0a1a6f98fb4edab300fbfd69f7bc3a80c09c"
TARGETS = ("aarch64-apple-darwin", "x86_64-apple-darwin")
ENVELOPE = "qualification-v034.cms"
SECRET = "QLEISLI_V034_TRANSFER_KEY"
LIMIT = 96 << 20


def digest(data):
    return sha256(data).hexdigest()


def read(path, maximum=LIMIT):
    require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= maximum,
            "expected a bounded regular file")
    data = path.read_bytes()
    require(len(data) == path.stat().st_size <= maximum, "input changed size")
    return data


def put(path, data):
    with path.open("xb") as output:
        output.write(data)


def certificate(pin, *, before_signing=False):
    require(pin == PIN, "unreviewed verification recipient")
    raw = read(CERT, 8192)
    der = openssl("x509", "-outform", "DER", data=raw)
    require(digest(der) == PIN, "verification certificate changed")
    if before_signing:
        pem = recipient(der, pin)
    else:
        pem = openssl("x509", "-inform", "DER", data=der)
        openssl("x509", "-checkend", "0", "-noout", data=pem)
    require(raw == pem, "expected a single public certificate")
    return pem


def selection(source, target, owner, pin):
    require(target in TARGETS and re.fullmatch("[0-9a-f]{40}", source)
            and re.fullmatch("[0-9a-f]{64}", owner) and owner != pin == PIN,
            "invalid target, source or recipient separation")


def prepare(selected, source, target, owner, pin):
    selection(source, target, owner, pin)
    require(selected["source_commit"] == source and selected["target"] == target
            and selected["product_version"] == "0.3.4", "wrong source, host or version")
    return certificate(pin, before_signing=True)


def seal(work, source, target, owner, pin):
    selected = json_object(read(work / "receipts/source-selection.json", 4 << 20), "source-selection")
    pem = prepare(selected, source, target, owner, pin)
    seal_verified(work, source, target, owner, pin, pem, "0.3.4")


def seal_verified(work, source, target, owner, pin, pem, version):
    """Seal the verified owner's exact installer under a separately validated public certificate."""
    require(version in ("0.3.4", "0.3.5", "0.3.6"), "unsupported transfer version")
    profile = "v" + version.replace(".", "")
    records = work / "receipts"

    def record(name):
        return json_object(read(records / (name + ".json"), 4 << 20), name)

    data = read(work / "stapled-distribution.pkg")
    archive = dict(sha256=digest(data), size=len(data))
    filename = f"qleisli-{version}-{target}.pkg"
    retained = record("encrypted-package")
    require(retained == dict(format="qleisli.encrypted-macos-package", version=1, source_commit=source,
                             target=target, archive=archive, recipient_der_sha256=owner,
                             cms_sha256=digest(read(work / "stapled.pkg.cms")),
                             purpose="distribution-candidate", filename=filename),
            "missing verified owner retention for this distribution")
    require(record("stapled-product")["archive"] == record("native-installation")["archive"] == archive,
            "installed, stapled and retained files must match")
    ciphertext = encrypt(pem, data, work)
    require(len(data) < len(ciphertext) <= LIMIT and data not in ciphertext, "missing encrypted transfer")
    put(work / f"qualification-{profile}.cms", ciphertext)
    report = dict(format=f"qleisli.{profile}-verification-transfer", version=1, source_commit=source,
                  target=target, filename=filename, archive=archive, recipient_der_sha256=pin,
                  cms_sha256=digest(ciphertext), retention_sha256=retained["cms_sha256"])
    put(records / "qualification-transfer.json", (json.dumps(report, sort_keys=True, indent=2) + "\n").encode())


def open_transfer(package, output, expected, key):
    """The caller supplies an independent selection before decryption."""
    open_verified(package, output, expected, key, "0.3.4", PIN, certificate(PIN))


def open_verified(package, output, expected, key, version, pin, pem):
    require(version in ("0.3.4", "0.3.5", "0.3.6"), "unsupported transfer version")
    profile = "v" + version.replace(".", "")
    require(package.name == f"qualification-{profile}.cms" and not output.exists() and not output.is_symlink(),
            "invalid transfer path")
    require(expected["target"] in TARGETS and expected["recipient_der_sha256"] == pin
            and expected["filename"] == output.name == f"qleisli-{version}-{expected['target']}.pkg"
            and expected["format"] == f"qleisli.{profile}-verification-transfer"
            and type(expected["version"]) is int and expected["version"] == 1,
            "invalid transfer receipt")
    raw = read(package)
    require(digest(raw) == expected["cms_sha256"], "changed encrypted transfer")
    public = openssl("x509", "-pubkey", "-noout", data=pem)
    require(openssl("pkey", "-pubout", data=key) == public, "wrong temporary key")
    clear = openssl("cms", "-decrypt", "-binary", "-inform", "DER", "-in", str(package),
                    "-inkey", "/dev/stdin", data=key)
    require(clear and len(clear) < len(raw)
            and expected["archive"] == dict(size=len(clear), sha256=digest(clear)),
            "changed installer")
    put(output, clear)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "seal", "open"])
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    if args.action == "open":
        key = base64.b64decode(os.environ.pop(SECRET), validate=True)
        work = args.work
        manifest = read(work / "transfer.json", 65536)
        require(digest(manifest) == os.environ["TRANSFER_SHA256"], "wrong selected transfer")
        expected = json_object(manifest, "transfer")
        require(expected["source_commit"] == os.environ["SOURCE_COMMIT"]
                and expected["target"] == os.environ["TARGET"] in TARGETS,
                "changed source or target")
        open_transfer(work / ENVELOPE, work / f"qleisli-0.3.4-{expected['target']}.pkg", expected, key)
        return
    require(SECRET not in os.environ and os.environ["DISTRIBUTION_CANDIDATE"] == "true",
            "only approved distributions may request a second envelope")
    values = [os.environ[k] for k in ("SOURCE_COMMIT", "TARGET", "OWNER_SHA256", "VERIFICATION_SHA256")]
    if args.action == "check":
        selected = read(args.work / "staged/selection.json", 4 << 20)
        prepare(json_object(selected, "selection"), *values)
    else:
        seal(args.work, *values)


if __name__ == "__main__":
    try:
        main()
    except (OSError, TypeError, KeyError, ValueError, subprocess.SubprocessError):
        sys.exit("Verification transfer refused. Check the authorized inputs and recipient.")
