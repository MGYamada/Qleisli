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
import subprocess
import sys
import tempfile

from check_ratification_packet import PacketError
from sign_macos_package import require_identity, require_team

SECURITY = "/usr/bin/security"
XCRUN = "/usr/bin/xcrun"
IDENTITY_CATEGORIES = ("Application", "Installer")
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

    identities = run_tool("Developer ID identity check", SECURITY, "find-identity", "-v", "-p", "basic", keychain)
    for category in categories:
        name, _, _ = identity_inputs(category)
        identity = re.escape(inputs[name])
        if not re.search(rf'(?m)^[ \t]*\d+\) [0-9A-Fa-f]{{40}} "{identity}"[ \t]*$', identities):
            raise PacketError(f"Temporary keychain is missing a valid Developer ID {category} identity")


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
        try:
            run_tool("Temporary keychain creation", SECURITY, "create-keychain", "-p", password, keychain)
            run_tool("Temporary keychain settings", SECURITY, "set-keychain-settings", "-lut", "7200", keychain)
            run_tool("Temporary keychain unlock", SECURITY, "unlock-keychain", "-p", password, keychain)
            if categories:
                import_identities(root, keychain, inputs, categories, signing)
            if signing:
                run_tool("Developer ID key permissions", SECURITY, "set-key-partition-list",
                         "-S", "apple-tool:,apple:", "-s", "-k", password, keychain)
            if notary:
                store_notary_profile(root, keychain, inputs)
            yield keychain
        finally:
            if keychain.is_file():
                run_tool("Temporary keychain deletion", SECURITY, "delete-keychain", keychain)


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
