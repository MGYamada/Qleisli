#!/usr/bin/env python3
"""Verify an authorized release signature and optionally the exact tag on origin.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def git(command, *args, config=()):
    result = subprocess.run(
        ["git", "--no-replace-objects", *config, command, *args], capture_output=True,
        env=dict(os.environ, GIT_TERMINAL_PROMPT="0"),
    )
    if result.returncode:
        raise ValueError(f"git {command} failed")
    return result


def verify_ssh(oid, key_file):
    # One independently approved public key. The checkout's ordinary list may
    # also trust contributors who cannot sign a release.
    key = key_file.read_bytes().rstrip(b"\r\n")
    match = re.fullmatch(rb"((?:ssh-|ecdsa-|sk-)[\w@.-]+[ \t]+[A-Za-z0-9+/]+=*)(?:[ \t]+[^\r\n]*)?", key)
    if not match:
        raise ValueError("supply one OpenSSH public key")
    with tempfile.TemporaryDirectory() as directory:
        allowed = Path(directory).resolve() / "allowed_signers"
        allowed.write_bytes(b'qleisli-release namespaces="git" ' + match[1] + b"\n")
        git("verify-tag", "--raw", oid, config=(
            "-c", "gpg.ssh.program=ssh-keygen", "-c", "gpg.minTrustLevel=fully",
            "-c", f"gpg.ssh.allowedSignersFile={allowed}",
        ))


def verify_openpgp(oid, fingerprint):
    if not re.fullmatch(r"[A-Fa-f0-9]{40}(?:[A-Fa-f0-9]{24})?", fingerprint):
        raise ValueError("supply the full OpenPGP signing key fingerprint")
    status = git("verify-tag", "--raw", oid, config=("-c", "gpg.openpgp.program=gpg")).stderr
    # VALIDSIG names the actual signing key first, including a signing subkey.
    valid = re.findall(rb"^\[GNUPG:\] VALIDSIG (\S+) ", status, re.MULTILINE)
    invalid = rb"^\[GNUPG:\] (?:BADSIG|ERRSIG|EXPSIG|EXPKEYSIG|REVKEYSIG|KEYEXPIRED|SIGEXPIRED|KEYREVOKED)\b"
    if valid != [fingerprint.upper().encode()] or re.search(invalid, status, re.MULTILINE):
        raise ValueError("OpenPGP signature does not match the authorized signing key")


def verify(tag, commit, ssh_key, openpgp_fingerprint, remote_object):
    if not tag.startswith("v") or not re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", commit):
        raise ValueError("expected a release tag starting with v and a full reviewed commit ID")
    ref = "refs/tags/" + tag
    git("check-ref-format", ref)
    oid = git("show-ref", "--verify", "--hash", ref).stdout.decode("ascii").strip()
    if git("cat-file", "-t", oid).stdout != b"tag\n":
        raise ValueError("expected an annotated release tag")
    data = git("cat-file", "tag", oid).stdout
    header = f"object {commit}\ntype commit\ntag {tag}\n".encode()
    if not data.startswith(header) or git("cat-file", "-t", commit).stdout != b"commit\n":
        raise ValueError("tag name or direct target differs from the reviewed release")
    signatures = re.findall(rb"^-----BEGIN (.*SIGNATURE|PGP MESSAGE)-----$", data, re.MULTILINE)
    if ssh_key is not None:
        if signatures != [b"SSH SIGNATURE"]:
            raise ValueError("expected a single SSH signature")
        verify_ssh(oid, ssh_key)
    else:
        if signatures != [b"PGP SIGNATURE"]:
            raise ValueError("expected a single OpenPGP signature")
        verify_openpgp(oid, openpgp_fingerprint)

    if remote_object is not None:
        if remote_object != oid:
            raise ValueError("local tag differs from the object verified before push")
        advertised = git("ls-remote", "--exit-code", "--refs", "origin", ref).stdout
        if advertised != f"{oid}\t{ref}\n".encode():
            raise ValueError("origin does not advertise the exact verified tag object")
    return oid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag")
    parser.add_argument("commit", help="full reviewed release commit ID")
    signer = parser.add_mutually_exclusive_group(required=True)
    signer.add_argument("--ssh-key", type=Path, help="one authorized signing public key")
    signer.add_argument("--openpgp-fingerprint", help="authorized signing key or subkey fingerprint")
    parser.add_argument("--remote-object", help="require origin to match this pre-push tag object ID")
    args = parser.parse_args()
    try:
        print(verify(**vars(args)))
    except (OSError, ValueError) as error:
        parser.exit(1, f"Release tag check failed: {error}\n")


if __name__ == "__main__":
    main()
