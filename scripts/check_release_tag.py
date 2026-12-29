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
import tomllib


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


def verify_release_files(tag, commit):
    manifest = tomllib.loads(git("show", f"{commit}:Cargo.toml").stdout.decode())
    if manifest.get("package", {}).get("version") != tag[1:]:
        raise ValueError("release tag differs from Cargo.toml version")
    changes = git("show", f"{commit}:CHANGELOG.md").stdout.decode()
    if not re.search(rf"^## {re.escape(tag[1:])} — [0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}}$", changes, re.M):
        raise ValueError("missing version heading in tagged CHANGELOG.md")


def authorized_signer(tag, commit, criteria_commit):
    # The release operator supplies a reviewed, earlier revision out of band.
    if criteria_commit == commit or not re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", criteria_commit):
        raise ValueError("expected a separate full release criteria commit")
    git("merge-base", "--is-ancestor", criteria_commit, commit)
    return git("show", f"{criteria_commit}:release/{tag}-signer.txt").stdout.strip()


def read_tag(tag, commit):
    """Read an annotated tag and bind its exact name and direct commit."""
    number = r"(?:0|[1-9][0-9]*)"
    if not re.fullmatch(rf"v{number}\.{number}\.{number}(?:-(?:alpha|beta|rc)(?:\.[1-9][0-9]*)?)?", tag) or not re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", commit):
        raise ValueError("expected a versioned release tag and a full reviewed commit ID")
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
    return oid, signatures


def verify_candidate(tag, commit, approval_commit):
    """Pin the independently reviewed approval, never the tagged tree's copy.

    Release readiness authenticates the owner's decision. The offline tag
    check consumes the exact approval revision pinned by that review.
    """
    from check_ratification_packet import json_object
    from stable_readiness import approval_reference, bound_release_requirements

    if (not re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", approval_commit)
            or approval_commit == commit or git("cat-file", "-t", approval_commit).stdout != b"commit\n"):
        raise ValueError("expected a separate full release approval commit")
    approval_path = f"release/{tag}-requirements-approval.json"
    requirements_path = f"release/{tag}-requirements.json"
    record = json_object(git("show", f"{approval_commit}:{approval_path}").stdout, approval_path)
    _, raw, approval = bound_release_requirements(
        Path.cwd(), record.get("requirements_base"), approval_commit,
        product_version=tag[1:], requirements_path=requirements_path,
        approval_path=approval_path, candidate=commit)
    approval_reference(approval, tag[1:])
    if json_object(raw, requirements_path).get("candidate") != commit:
        raise ValueError("tag target differs from the approved release candidate")


def verify(tag, commit, ssh_key, openpgp_fingerprint, remote_object, criteria_commit, approval_commit):
    oid, signatures = read_tag(tag, commit)
    verify_release_files(tag, commit)
    signer = authorized_signer(tag, commit, criteria_commit)
    verify_candidate(tag, commit, approval_commit)
    if openpgp_fingerprint is None:
        if signatures != [b"SSH SIGNATURE"]:
            raise ValueError("expected a single SSH signature")
        if ssh_key is not None:
            supplied = ssh_key.read_bytes().strip()
            if b"\n" in supplied or b"\r" in supplied:
                raise ValueError("supply one OpenSSH public key")
            if supplied.split()[:2] != signer.split()[:2]:
                raise ValueError("SSH key differs from the reviewed release signer")
        with tempfile.TemporaryDirectory() as directory:
            key = Path(directory) / "signer.pub"
            key.write_bytes(signer)
            verify_ssh(oid, key)
    else:
        if signatures != [b"PGP SIGNATURE"]:
            raise ValueError("expected a single OpenPGP signature")
        if signer != openpgp_fingerprint.upper().encode():
            raise ValueError("OpenPGP key differs from the reviewed release signer")
        verify_openpgp(oid, openpgp_fingerprint)

    if remote_object is not None:
        ref = "refs/tags/" + tag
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
    parser.add_argument("--criteria-commit", required=True,
                        help="reviewed ancestor containing release/TAG-signer.txt")
    parser.add_argument("--approval-commit", required=True,
                        help="independent reviewed commit containing the requirements approval")
    signer = parser.add_mutually_exclusive_group()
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
