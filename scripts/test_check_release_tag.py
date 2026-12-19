#!/usr/bin/env python3
"""Release checks against temporary local Git repositories and test keys.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_release_tag as release

CHECK = Path(release.__file__).resolve()
TAG = "v9.8.7"


class ReleaseTag(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.env = dict(HOME=str(self.root), GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_CONFIG_NOSYSTEM="1", PATH=os.environ["PATH"])
        self.git("init", "-q", "--initial-branch=main")
        self.git("config", "user.name", "Release test")
        self.git("config", "user.email", "release@example.invalid")
        self.git("commit", "--allow-empty", "-qm", "Candidate")
        self.commit = self.git("rev-parse", "HEAD")
        self.key = self.public_key("approved")
        self.git("config", "gpg.format", "ssh")
        self.git("config", "user.signingkey", str(self.root / "approved"))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, env=self.env, text=True).strip()

    def public_key(self, name):
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", name],
                       cwd=self.root, env=self.env, check=True)
        return self.root / (name + ".pub")

    def signed(self):
        self.git("tag", "-s", TAG, "-m", "Signed release fixture")
        return self.git("rev-parse", TAG)

    def check(self, *flags, tag=TAG, commit=None, key=None, error=None):
        result = subprocess.run(
            [sys.executable, CHECK, tag, commit or self.commit, "--ssh-key", key or self.key, *flags],
            cwd=self.root, env=self.env, text=True, capture_output=True,
        )
        if error:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertIn(error, result.stderr)
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout.strip()

    def test_verified_object_before_push_and_on_origin(self):
        oid = self.signed()
        allowed = self.root / "authorized"
        allowed.write_text("release@example.invalid " + self.key.read_text())
        self.git("-c", f"gpg.ssh.allowedSignersFile={allowed}", "tag", "-v", TAG)
        self.assertEqual(self.check(), oid)
        self.git("clone", "-q", "--bare", "--local", ".", "remote")
        self.git("remote", "add", "origin", str(self.root / "remote"))
        self.assertEqual(self.check("--remote-object", oid), oid)
        self.check("--remote-object", self.commit, error="verified before push")

    def test_distinct_remote_tag_on_same_commit(self):
        self.git("clone", "-q", "--bare", "--local", ".", "remote")
        self.git("remote", "add", "origin", str(self.root / "remote"))
        oid = self.signed()
        self.check("--remote-object", oid, error="ls-remote")
        self.git("-C", "remote", "-c", "user.name=Release test",
                 "-c", "user.email=release@example.invalid", "tag", "-a", TAG, "-m", "Different")
        self.assertEqual(self.git("-C", "remote", "rev-parse", TAG + "^{}"), self.commit)
        self.check("--remote-object", oid, error="exact verified tag object")

    def test_unsigned_and_lightweight(self):
        self.git("tag", "-a", TAG, "-m", "Unsigned")
        self.check(error="single SSH signature")
        self.git("tag", "v1")
        self.check(tag="v1", error="annotated release tag")

    def test_authorization_is_narrower_than_the_ordinary_signers_file(self):
        self.signed()
        ordinary = self.root / "ordinary"
        ordinary.write_text("contributor@example.invalid " + self.key.read_text())
        self.git("config", "gpg.ssh.allowedSignersFile", str(ordinary))
        other = self.public_key("other")
        self.check(key=other, error="verify-tag failed")
        other.write_bytes(other.read_bytes() + self.key.read_bytes())
        self.check(key=other, error="one OpenSSH public key")

    def test_mismatched_name_and_target(self):
        oid = self.signed()
        self.git("update-ref", "refs/tags/v1", oid)
        self.check(tag="v1", error="tag name")
        self.git("commit", "--allow-empty", "-qm", "Other")
        self.check(commit=self.git("rev-parse", "HEAD"), error="direct target")
        self.check(commit=self.commit[:8], error="full reviewed commit")

    def test_openpgp_requires_one_current_authorized_signing_key(self):
        fingerprint = "AB" * 20
        valid = b"[GNUPG:] VALIDSIG " + fingerprint.encode() + b" 2026-12-19 ...\n"
        with patch.object(release, "git") as git:
            git.return_value.stderr = valid
            release.verify_openpgp("oid", fingerprint.lower())
            with self.assertRaises(ValueError):
                release.verify_openpgp("oid", "FF" * 20)
            for status in (b"", valid * 2, b"[GNUPG:] REVKEYSIG fixture\n" + valid,
                           b"[GNUPG:] EXPKEYSIG fixture\n" + valid):
                git.return_value.stderr = status
                with self.assertRaises(ValueError):
                    release.verify_openpgp("oid", fingerprint)


if __name__ == "__main__":
    unittest.main()
