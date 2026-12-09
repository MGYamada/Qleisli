#!/usr/bin/env python3
"""Validate GitHub macOS signing credentials without signing or submitting an archive.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import binascii
import os
from pathlib import Path
import re
import secrets
import subprocess
import sys
import tempfile

from check_ratification_packet import PacketError
from sign_macos_package import require_identity

SECURITY = "/usr/bin/security"
XCRUN = "/usr/bin/xcrun"
INPUT_NAMES = (
    "APPLE_TEAM_ID",
    "APPLE_APPLICATION_IDENTITY",
    "APPLE_INSTALLER_IDENTITY",
    "DEVELOPER_ID_APPLICATION_P12_BASE64",
    "DEVELOPER_ID_APPLICATION_P12_PASSWORD",
    "DEVELOPER_ID_INSTALLER_P12_BASE64",
    "DEVELOPER_ID_INSTALLER_P12_PASSWORD",
    "APPLE_NOTARY_KEY_P8_BASE64",
    "APPLE_NOTARY_KEY_ID",
    "APPLE_NOTARY_ISSUER_ID",
)


def read_inputs(environ):
    missing = [name for name in INPUT_NAMES if not environ.get(name)]
    if missing:
        raise PacketError(f"Missing signing configuration: {', '.join(missing)}")
    inputs = {name: environ[name] for name in INPUT_NAMES}
    require_identity(inputs["APPLE_APPLICATION_IDENTITY"], "Application", inputs["APPLE_TEAM_ID"])
    require_identity(inputs["APPLE_INSTALLER_IDENTITY"], "Installer", inputs["APPLE_TEAM_ID"])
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


def check_credentials(inputs):
    with tempfile.TemporaryDirectory(prefix="qleisli-signing-") as directory:
        root = Path(directory)
        keychain = root / "readiness.keychain-db"
        password = secrets.token_hex(32)
        application = root / "application.p12"
        installer = root / "installer.p12"
        notary_key = root / "notary.p8"
        for path, name in (
            (application, "DEVELOPER_ID_APPLICATION_P12_BASE64"),
            (installer, "DEVELOPER_ID_INSTALLER_P12_BASE64"),
            (notary_key, "APPLE_NOTARY_KEY_P8_BASE64"),
        ):
            write_credential(path, name, inputs[name])

        try:
            run_tool("Temporary keychain creation", SECURITY, "create-keychain", "-p", password, keychain)
            run_tool("Temporary keychain settings", SECURITY, "set-keychain-settings", "-lut", "300", keychain)
            run_tool("Temporary keychain unlock", SECURITY, "unlock-keychain", "-p", password, keychain)
            run_tool("Developer ID Application import", SECURITY, "import", application,
                     "-k", keychain, "-f", "pkcs12", "-x", "-P", inputs["DEVELOPER_ID_APPLICATION_P12_PASSWORD"])
            run_tool("Developer ID Installer import", SECURITY, "import", installer,
                     "-k", keychain, "-f", "pkcs12", "-x", "-P", inputs["DEVELOPER_ID_INSTALLER_P12_PASSWORD"])

            identities = run_tool("Developer ID identity check", SECURITY, "find-identity",
                                  "-v", "-p", "basic", keychain)
            for category in ("APPLICATION", "INSTALLER"):
                identity = re.escape(inputs[f"APPLE_{category}_IDENTITY"])
                if not re.search(rf'(?m)^[ \t]*\d+\) [0-9A-Fa-f]{{40}} "{identity}"[ \t]*$', identities):
                    raise PacketError(f"Temporary keychain is missing a valid Developer ID {category.title()} identity")
            run_tool(
                "Apple notary credential validation", XCRUN, "notarytool", "store-credentials",
                "qleisli-actions-readiness", "--key", notary_key, "--key-id", inputs["APPLE_NOTARY_KEY_ID"],
                "--issuer", inputs["APPLE_NOTARY_ISSUER_ID"], "--keychain", keychain, "--validate",
                timeout=90,
            )
        finally:
            if keychain.is_file():
                run_tool("Temporary keychain deletion", SECURITY, "delete-keychain", keychain)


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
