#!/usr/bin/env python3
"""Select and check the separate verification recipient for v0.3.5 and v0.3.6 Mac distributions.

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
import v035_measure
import v036_measure

PROFILES = {item.version: item for item in (v035_measure.PROFILE, v036_measure.PROFILE)}
KEYS = {"0.3.5": "QLEISLI_V035_TRANSFER_KEY", "0.3.6": "QLEISLI_V036_TRANSFER_KEY"}

# Existing v0.3.5 candidate and public checks use these names.
VERSION = "0.3.5"
SECRET = KEYS[VERSION]
ENVELOPE = "qualification-v035.cms"


def recipients(owner, pin):
    require(SHA.fullmatch(owner) and SHA.fullmatch(pin) and len({owner, pin, prior.PIN}) == 3,
            "supply separate owner and new verification recipients")


def route(version, env):
    """Fail before scheduling a signing job. No secret or certificate is needed here."""
    if version not in PROFILES:
        require(version in ("0.3.2", "0.3.3", "0.3.4"), "unsupported transfer version")
        require(not env["VERIFICATION_SHA256"] or version == "0.3.4", "wrong verification profile")
        return "v034" if version == "0.3.4" else "none"
    require(env["DISTRIBUTION"] == env["INSTALL"] == "true" and COMMIT.fullmatch(env["APPROVAL"]),
            f"v{version} requires an approved distribution with installed verification")
    recipients(env["RECIPIENT"], env["VERIFICATION_SHA256"])
    protected_controller()
    profile = PROFILES[version]
    profile.environment_identity(env)
    return profile.label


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
    require(selected["product_version"] in PROFILES and target in TARGETS and selected["target"] == target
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
    return dict(product_version=selected["product_version"], source_commit=selected["source_commit"],
                target=selected["target"], artifact_id=selected["artifact_id"], owner=owner, verification=pin)


def checked_path(work, selected, env):
    profile = PROFILES.get(selected["product_version"])
    require(profile is not None, "unsupported verification profile")
    require(env["TRANSFER_PROFILE"] == profile.label and env["VERIFY_INSTALLED"] == "true"
            and env["DISTRIBUTION_CANDIDATE"] == "true", "wrong verification profile or installation mode")
    require(prior.SECRET not in env and not set(KEYS.values()).intersection(env),
            "only the verification host may hold a transfer key")
    return work / f"checked-{profile.label}.json"


def require_prepared(work, selected, env):
    expected = binding(selected, env["OWNER_SHA256"], env["VERIFICATION_SHA256"])
    stored = json_object(read(checked_path(work, selected, env), 4096), "checked recipients")
    require(same(stored, expected), "missing distribution or checked recipients")


def transfer(work, action, env):
    source, target = env["SOURCE_COMMIT"], env["TARGET"]
    owner, pin = env["OWNER_SHA256"], env["VERIFICATION_SHA256"]
    selected = json_object(read(work / "staged/selection.json", 65536), "selection")
    checked = checked_path(work, selected, env)
    pem = prepare(work, selected, source, target, owner, pin, env["VERIFICATION_DER_BASE64"])
    if action == "check":
        encrypt(pem, b"preflight", work)
        put(checked, json.dumps(binding(selected, owner, pin), sort_keys=True).encode())
        return
    require(action == "seal", "unexpected transfer request")
    require_prepared(work, selected, env)
    records = work / "receipts"
    require(same(selected, json_object(read(records / "source-selection.json", 65536), "source selection"))
            and same(signing_input(selected), json_object(read(records / "distribution-input.json", 65536),
                                                         "distribution input")), "changed signing input")
    seal_verified(work, source, target, owner, pin, pem, selected["product_version"])


def open_transfer(work, expected, pem, key, env, *, version=VERSION):
    """Use only on an independently selected verification host."""
    target = env["TARGET"]
    require(expected["source_commit"] == env["SOURCE_COMMIT"] and COMMIT.fullmatch(env["SOURCE_COMMIT"])
            and expected["target"] == target in TARGETS, "wrong transfer source or target")
    envelope = work / f"qualification-{PROFILES[version].label}.cms"
    open_verified(envelope, work / f"qleisli-{version}-{target}.pkg", expected, key, version,
                  env["VERIFICATION_SHA256"], pem)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["route", "check", "seal", "open"])
    parser.add_argument("--work", type=Path)
    parser.add_argument("--open-version", choices=tuple(PROFILES))
    args = parser.parse_args()
    require(args.action == "open" or args.open_version is None, "unexpected opening profile")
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
        version = args.open_version or VERSION
        require(expected["format"] == f"qleisli.{PROFILES[version].label}-verification-transfer",
                "wrong release for the selected receipt")
        pem = certificate(env["VERIFICATION_DER_BASE64"], env["VERIFICATION_SHA256"], before_signing=False)
        key = base64.b64decode(env.pop(KEYS[version]), validate=True)
        open_transfer(args.work, expected, pem, key, env, version=version)
        return
    transfer(args.work, args.action, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, TypeError, KeyError, ValueError, subprocess.SubprocessError):
        sys.exit("Mac verification transfer refused. Check the approved inputs, environment and recipients.")
