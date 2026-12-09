#!/usr/bin/env python3
"""Validate GitHub macOS signing credentials without signing or submitting an archive.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import binascii
from contextlib import contextmanager
import os
from pathlib import Path
import re
import secrets
import shlex
import subprocess
import sys
import tempfile

from check_qleisli_sources import file_digest
from check_ratification_packet import PacketError
from sign_macos_package import require_identity, require_team

SECURITY = "/usr/bin/security"
XCRUN = "/usr/bin/xcrun"
IDENTITY_CATEGORIES = ("Application", "Installer")
# Apple PKI publishes both Developer ID issuer generations.
DEVELOPER_ID_ISSUERS = {
    "DeveloperIDCA.cer": "7afc9d01a62f03a2de9637936d4afe68090d2de18d03f29c88cfb0b1ba63587f",
    "DeveloperIDG2CA.cer": "f16cd3c54c7f83cea4bf1a3e6a0819c8aaa8e4a1528fd144715f350643d2df3a",
}
NOTARY_PROFILE = "qleisli-actions-notary"
NOTARY_INPUTS = ("APPLE_NOTARY_KEY_P8_BASE64", "APPLE_NOTARY_KEY_ID", "APPLE_NOTARY_ISSUER_ID")


def identity_inputs(category):
    name = category.upper()
    return (f"APPLE_{name}_IDENTITY", f"DEVELOPER_ID_{name}_P12_BASE64", f"DEVELOPER_ID_{name}_P12_PASSWORD")


INPUT_NAMES = ("APPLE_TEAM_ID", *identity_inputs("Application"), *identity_inputs("Installer"), *NOTARY_INPUTS)


def read_inputs(environ, *, categories=IDENTITY_CATEGORIES, notary=True):
    names = ["APPLE_TEAM_ID"]
    for category in categories:
        names.extend(identity_inputs(category))
    if notary:
        names.extend(NOTARY_INPUTS)
    missing = [name for name in names if not environ.get(name)]
    if missing:
        raise PacketError(f"Missing signing configuration: {', '.join(missing)}")
    inputs = {name: environ[name] for name in names}
    require_team(inputs["APPLE_TEAM_ID"])
    for category in categories:
        identity, _, _ = identity_inputs(category)
        require_identity(inputs[identity], category, inputs["APPLE_TEAM_ID"])
    return inputs


def write_credential(path, name, value):
    try:
        data = base64.b64decode(value, validate=True)
    except (binascii.Error, ValueError):
        raise PacketError(f"{name} must contain standard base64 on one line") from None
    path.touch(mode=0o600, exist_ok=False)
    path.write_bytes(data)


def run_tool(label, *command, timeout=30):
    # Apple tools can include arguments or credential metadata in their diagnostics.
    try:
        result = subprocess.run(
            command, capture_output=True, check=False, text=True, errors="replace", timeout=timeout,
            env={"HOME": str(Path.home()), "PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "LC_ALL": "C"},
        )
    except (OSError, subprocess.TimeoutExpired):
        raise PacketError(f"{label} failed or timed out") from None
    if result.returncode != 0:
        raise PacketError(f"{label} failed (exit {result.returncode})")
    return result.stdout


def import_identities(root, keychain, inputs, categories, signing):
    for category in categories:
        _, data, secret = identity_inputs(category)
        path = root / f"{category.lower()}.p12"
        write_credential(path, data, inputs[data])
        tools = ("-T", "/usr/bin/codesign", "-T", "/usr/bin/productbuild") if signing else ()
        run_tool(f"Developer ID {category} import", SECURITY, "import", path, "-k", keychain,
                 "-f", "pkcs12", "-x", "-P", inputs[secret], *tools)
        path.unlink()


def import_developer_id_issuers(root, keychain):
    certificates = run_tool("Temporary certificate inventory", SECURITY, "find-certificate", "-a", "-Z", keychain)
    installed = {digest.lower() for digest in re.findall(r"(?m)^SHA-256 hash: ([0-9A-Fa-f]{64})$", certificates)}
    for name, expected in DEVELOPER_ID_ISSUERS.items():
        if expected in installed:
            continue
        path = root / name
        run_tool("Apple Developer ID issuer download", "/usr/bin/curl", "--disable", "--fail", "--silent",
                 "--show-error", "--proto", "=https", "--tlsv1.2", "--max-filesize", "65536",
                 "--output", path, f"https://www.apple.com/certificateauthority/{name}")
        if file_digest(path) != expected:
            raise PacketError(f"Apple Developer ID issuer digest mismatch: {name}")
        run_tool("Apple Developer ID issuer import", SECURITY, "add-certificates", "-k", keychain, path)
        path.unlink()


def verify_identities(keychain, inputs, categories, *, signing):
    basic = run_tool("Developer ID identity check", SECURITY, "find-identity", "-v", "-p", "basic", keychain)
    for category in categories:
        policy = "basic"
        identities = basic
        if signing and category == "Application":
            policy = "codesigning"
            identities = run_tool("Developer ID Application signing policy", SECURITY,
                                  "find-identity", "-v", "-p", policy, keychain)
        name, _, _ = identity_inputs(category)
        identity = re.escape(inputs[name])
        if not re.search(rf'(?m)^[ \t]*\d+\) [0-9A-Fa-f]{{40}} "{identity}"[ \t]*$', identities):
            raise PacketError(f"Temporary keychain is missing a valid Developer ID {category} identity ({policy})")


def store_notary_profile(root, keychain, inputs):
    path = root / "notary.p8"
    write_credential(path, "APPLE_NOTARY_KEY_P8_BASE64", inputs["APPLE_NOTARY_KEY_P8_BASE64"])
    run_tool(
        "Apple notary credential validation", XCRUN, "notarytool", "store-credentials",
        NOTARY_PROFILE, "--key", path, "--key-id", inputs["APPLE_NOTARY_KEY_ID"],
        "--issuer", inputs["APPLE_NOTARY_ISSUER_ID"], "--keychain", keychain, "--validate",
        timeout=90,
    )
    path.unlink()


@contextmanager
def temporary_credentials(inputs, *, categories=IDENTITY_CATEGORIES, notary=True, signing=False):
    with tempfile.TemporaryDirectory(prefix="qleisli-signing-") as directory:
        root = Path(directory)
        keychain = root / "signing.keychain-db"
        password = secrets.token_hex(32)
        search_list = None
        if signing:
            search_list = shlex.split(run_tool(
                "Runner keychain search list", SECURITY, "list-keychains", "-d", "user",
            ))
        try:
            run_tool("Temporary keychain creation", SECURITY, "create-keychain", "-p", password, keychain)
            run_tool("Temporary keychain settings", SECURITY, "set-keychain-settings", "-lut", "7200", keychain)
            run_tool("Temporary keychain unlock", SECURITY, "unlock-keychain", "-p", password, keychain)
            if categories:
                import_identities(root, keychain, inputs, categories, signing)
            if signing:
                import_developer_id_issuers(root, keychain)
                run_tool("Temporary signing keychain search list", SECURITY, "list-keychains", "-d", "user",
                         "-s", keychain, *search_list)
                run_tool("Developer ID key permissions", SECURITY, "set-key-partition-list",
                         "-S", "apple-tool:,apple:", "-s", "-k", password, keychain)
            if categories:
                verify_identities(keychain, inputs, categories, signing=signing)
            if notary:
                store_notary_profile(root, keychain, inputs)
            yield keychain
        finally:
            try:
                if keychain.is_file():
                    run_tool("Temporary keychain deletion", SECURITY, "delete-keychain", keychain)
            finally:
                if search_list is not None:
                    run_tool("Restore runner keychain search list", SECURITY, "list-keychains", "-d", "user",
                             "-s", *search_list)


def check_credentials(inputs):
    with temporary_credentials(inputs):
        pass


def main():
    try:
        check_credentials(read_inputs(os.environ))
    except (PacketError, OSError) as error:
        print(str(error) if isinstance(error, PacketError) else "Temporary credential file operation failed",
              file=sys.stderr)
        return 1
    print("Both Developer ID identities and Apple notary credentials are valid.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
