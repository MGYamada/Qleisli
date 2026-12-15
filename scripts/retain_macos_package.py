#!/usr/bin/env python3
"""Encrypt one verified stapled installer for an independently pinned recipient.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import base64
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile


def openssl(*args, data=b""):
    binary = "openssl"
    if platform.system() == "Darwin":
        prefix = "/opt/homebrew" if platform.machine() == "arm64" else "/usr/local"
        binary = prefix + "/opt/openssl@3/bin/openssl"
    return subprocess.run([binary, *args], input=data, check=True, stdout=subprocess.PIPE,
                          timeout=90).stdout


def require(ok, message):
    if not ok:
        raise ValueError(message)


def recipient(der, fingerprint):
    require(sha256(der).hexdigest() == fingerprint, "recipient fingerprint mismatch")
    pem = openssl("x509", "-inform", "DER", data=der)
    require(openssl("x509", "-outform", "DER", data=pem) == der, "expected one DER certificate")
    openssl("x509", "-checkend", "604800", "-noout", data=pem)
    info = openssl("x509", "-text", "-noout", data=pem)
    require(b"Public Key Algorithm: rsaEncryption" in info and
            re.search(rb"Public-Key: \((3072|4096) bit\)", info), "expected RSA 3072 or 4096")
    return pem


def encrypt(pem, data, work):
    # The runner never needs the recipient private key.
    with tempfile.NamedTemporaryFile(dir=work) as cert:
        cert.write(pem)
        cert.flush()
        return openssl("cms", "-encrypt", "-binary", "-aes-256-gcm", "-outform", "DER",
                       "-recip", cert.name, "-keyopt", "rsa_padding_mode:oaep",
                       "-keyopt", "rsa_oaep_md:sha256", "-keyopt", "rsa_mgf1_md:sha256", data=data)


def prepare(work, encoded, fingerprint):
    der = base64.b64decode(encoded, validate=True)
    pem = recipient(der, fingerprint)
    # Check the local CMS implementation before any signing or submission.
    encrypt(pem, b"preflight", work)
    with (work / "recipient.der").open("xb") as stream:
        stream.write(der)


def seal(work, fingerprint, source, target, *, distribution=False):
    pem = recipient((work / "recipient.der").read_bytes(), fingerprint)
    records = work / "receipts"

    def read(name):
        return json.loads((records / (name + ".json")).read_bytes())

    selected = read("source-selection")
    require(selected["source_commit"] == source and selected["target"] == target,
            "unexpected unsigned source or target")
    pkg = work / ("stapled-distribution.pkg" if distribution else "stapled-rehearsal.pkg")
    require(pkg.is_file() and not pkg.is_symlink(), "expected a regular stapled package")
    data = pkg.read_bytes()
    archive = dict(sha256=sha256(data).hexdigest(), size=len(data))
    stapled = read("stapled-product")
    installed = read("native-installation")
    require(stapled["format"] == "qleisli.stapled-macos-product" and
            installed["format"] == "qleisli.native-macos-installation" and
            stapled["version"] == installed["version"] == 1 and
            stapled["route"] == installed["route"] and installed["route"]["target"] == target and
            stapled["archive"] == installed["archive"] == archive and data,
            "stapled and installed package receipts must agree")
    if distribution:
        from macos_distribution import check_product, signing_input
        require(signing_input(selected) == read("distribution-input"), "incorrect distribution input")
        for receipt in (stapled, installed):
            check_product(receipt, target, selected["product_version"])
        require(stapled["payload"] == installed["payload"], "installed distribution payload mismatch")
    offline = installed["offline_first_use"]
    require(offline["isolation"]["control_denied"] is True and
            all("wrong_release" in run["checker_selection"]["refusals"] for run in (installed, offline)),
            "missing isolated first use or previous-release control")
    ciphertext = encrypt(pem, data, work)
    require(len(ciphertext) > len(data), "missing CMS envelope")
    with (work / "stapled.pkg.cms").open("xb") as stream:
        stream.write(ciphertext)
    report = dict(format="qleisli.encrypted-macos-package", version=1,
                  source_commit=source, target=target, archive=archive,
                  recipient_der_sha256=fingerprint, cms_sha256=sha256(ciphertext).hexdigest())
    if distribution:
        report["purpose"] = "distribution-candidate"
        report["filename"] = f"qleisli-{selected['product_version']}-{target}.pkg"
    with (records / "encrypted-package.json").open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "seal"))
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    try:
        pin = os.environ["RECIPIENT_SHA256"]
        if args.action == "prepare":
            prepare(args.work, os.environ["RECIPIENT_DER_BASE64"], pin)
        else:
            seal(args.work, pin, os.environ["SOURCE_COMMIT"], os.environ["TARGET"],
                 distribution=os.environ.get("DISTRIBUTION_CANDIDATE") == "true")
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Encrypted installer retention failed: {error}\n")
