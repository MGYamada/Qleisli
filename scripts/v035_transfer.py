#!/usr/bin/env python3
"""Select and check the separate verification recipient for a v0.3.5 Mac distribution.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import base64
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ratification_packet import json_object
from check_release_ready import COMMIT, SHA, require
from macos_distribution import same, signing_input
from retain_macos_package import encrypt, openssl, recipient
from stage_github_macos_signing_input import source_product
from v034_inputs import protected_controller
import v034_transfer as prior
from v034_transfer import TARGETS, digest, open_verified, put, read, seal_verified
from v035_measure import environment_identity

VERSION = "0.3.5"
SECRET = "QLEISLI_V035_TRANSFER_KEY"
ENVELOPE = "qualification-v035.cms"


def recipients(owner, pin):
    require(SHA.fullmatch(owner) and SHA.fullmatch(pin) and len({owner, pin, prior.PIN}) == 3,
            "supply separate owner and new verification recipients")


def route(version, env):
    """Fail before scheduling a signing job. No secret or certificate is needed here."""
    if version != VERSION:
        require(not env["VERIFICATION_SHA256"] or version == "0.3.4", "wrong verification profile")
        return "v034" if version == "0.3.4" else "none"
    require(env["DISTRIBUTION"] == env["INSTALL"] == "true" and COMMIT.fullmatch(env["APPROVAL"]),
            "v0.3.5 requires an approved distribution with installed verification")
    recipients(env["RECIPIENT"], env["VERIFICATION_SHA256"])
    protected_controller()
    environment_identity(env)
    return "v035"


def certificate(encoded, pin, *, before_signing):
    require(SHA.fullmatch(pin) and pin != prior.PIN and 0 < len(encoded) <= 12288,
            "missing or historical verification recipient")
    der = base64.b64decode(encoded, validate=True)
    require(digest(der) == pin and len(der) <= 8192, "unexpected verification certificate")
    if before_signing:
        return recipient(der, pin)
    pem = openssl("x509", "-inform", "DER", data=der)
    require(openssl("x509", "-outform", "DER", data=pem) == der, "expected one DER certificate")
    openssl("x509", "-checkend", "0", "-noout", data=pem)
    return pem


def public_key(pem):
    return openssl("x509", "-pubkey", "-noout", data=pem)


def prepare(work, selected, source, target, owner, pin, encoded):
    require(selected["product_version"] == VERSION and target in TARGETS and selected["target"] == target
            and selected["source_commit"] == source and COMMIT.fullmatch(source), "wrong source, host or version")
    signing_input(selected)
    recipients(owner, pin)
    pem = certificate(encoded, pin, before_signing=True)
    retained = recipient(read(work / "recipient.der", 8192), owner)
    require(len({public_key(retained), public_key(pem), public_key(read(prior.CERT, 8192))}) == 3,
            "the verification key must be new and separate from owner retention")
    return pem


def binding(selected, owner, pin):
    recipients(owner, pin)
    return dict(source_commit=selected["source_commit"], target=selected["target"],
                artifact_id=selected["artifact_id"], owner=owner, verification=pin)


def require_prepared(work, selected, env):
    expected = binding(selected, env["OWNER_SHA256"], env["VERIFICATION_SHA256"])
    stored = json_object(read(work / "checked-v035.json", 4096), "checked recipients")
    require(same(stored, expected) and env["VERIFY_INSTALLED"] == "true"
            and env["DISTRIBUTION_CANDIDATE"] == "true" and env["TRANSFER_PROFILE"] == "v035",
            "missing distribution or checked recipients")


def transfer(work, action, env):
    require(SECRET not in env and prior.SECRET not in env and env["DISTRIBUTION_CANDIDATE"] == "true"
            and env["VERIFY_INSTALLED"] == "true" and env["TRANSFER_PROFILE"] == "v035",
            "only the verification host may hold a transfer key")
    source, target = env["SOURCE_COMMIT"], env["TARGET"]
    owner, pin = env["OWNER_SHA256"], env["VERIFICATION_SHA256"]
    selected = json_object(read(work / "staged/selection.json", 65536), "selection")
    pem = prepare(work, selected, source, target, owner, pin, env["VERIFICATION_DER_BASE64"])
    if action == "check":
        encrypt(pem, b"preflight", work)
        put(work / "checked-v035.json", json.dumps(binding(selected, owner, pin), sort_keys=True).encode())
        return
    require(action == "seal", "unexpected transfer request")
    require_prepared(work, selected, env)
    records = work / "receipts"
    require(same(selected, json_object(read(records / "source-selection.json", 65536), "source selection"))
            and same(signing_input(selected), json_object(read(records / "distribution-input.json", 65536),
                                                         "distribution input")), "changed signing input")
    seal_verified(work, source, target, owner, pin, pem, VERSION)


def open_transfer(work, expected, pem, key, env):
    """Use only on an independently selected verification host."""
    target = env["TARGET"]
    require(expected["source_commit"] == env["SOURCE_COMMIT"] and COMMIT.fullmatch(env["SOURCE_COMMIT"])
            and expected["target"] == target in TARGETS, "wrong transfer source or target")
    open_verified(work / ENVELOPE, work / f"qleisli-{VERSION}-{target}.pkg", expected, key, VERSION,
                  env["VERIFICATION_SHA256"], pem)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["route", "check", "seal", "open"])
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    env = os.environ
    if args.action == "route":
        version, _ = source_product(env["SOURCE"], distribution=env["DISTRIBUTION"] == "true")
        print(route(version, env))
        return
    require(args.work is not None, "supply a work directory")
    if args.action == "open":
        raw = read(args.work / "transfer.json", 65536)
        require(digest(raw) == env["TRANSFER_SHA256"], "wrong selected receipt")
        expected = json_object(raw, "verification transfer")
        pem = certificate(env["VERIFICATION_DER_BASE64"], env["VERIFICATION_SHA256"], before_signing=False)
        key = base64.b64decode(env.pop(SECRET), validate=True)
        open_transfer(args.work, expected, pem, key, env)
        return
    transfer(args.work, args.action, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, TypeError, KeyError, ValueError, subprocess.SubprocessError):
        sys.exit("Mac verification transfer refused. Check the approved inputs, environment and recipients.")
