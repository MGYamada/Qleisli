#!/usr/bin/env python3
"""Release checks against temporary local Git repositories and test keys.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
from contextlib import chdir
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_release_tag as release
import render_install
import v034_public

CHECK = Path(release.__file__).resolve()
TAG = "v9.8.7"


class InstallationGuide(unittest.TestCase):
    def test_corrected_guide_matches_the_034_book_section(self):
        root = render_install.ROOT
        book = (root / "docs/src/learn/install.md").read_text()
        section = book.split("### Verifying v0.3.4\n", 1)[1].split("\n### ", 1)[0]
        path = "release/v0.3.4/INSTALL.md"
        guide = (root / path).read_text()
        guidance = guide.split("## Verify the download\n\n", 1)[1].split("\n\n", 1)[0]
        self.assertIn("no independently authenticated package", guidance)
        self.assertIn(guidance, section)
        self.assertIn(f"/{path})", section)
        self.assertIn("/blob/v0.3.4/CONTRIBUTING.md", section)
        self.assertNotIn("Verify the installed inventory before use", guide)
        self.assertNotIn("Until v0.3.4 is published", section)

    def test_book_and_staged_downloads(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        with self.assertRaises(FileNotFoundError):
            render_install.render("0.3.4", "a" * 40, root)
        for _, suffix in render_install.PACKAGES:
            (root / f"qleisli-0.3.4-{suffix}").write_bytes(b"abc")
        guide = render_install.render("0.3.4", "a" * 40, root)
        self.assertEqual(guide.count(" | 3 | \x60ba7816bf8f01cfea"), 3)
        self.assertIn("no independently authenticated package", guide)
        self.assertIn("a" * 40, guide)
        self.assertNotIn("@VERSION@", guide)

    def test_installer_signer_and_tag_key_have_distinct_checks(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for _, suffix in render_install.PACKAGES:
            (root / f"qleisli-0.3.5-{suffix}").write_bytes(b"abc")
        guide = render_install.render("0.3.5", "a" * 40, root)
        self.assertIn(f"/blob/{'a' * 40}/release/v0.3.5-signer.txt", guide)
        self.assertIn("[release notes](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.5)", guide)
        self.assertIn("This guide does not specify an approved Apple team", guide)
        self.assertIn("pkgutil --check-signature", guide)
        self.assertIn("spctl --assess", guide)
        self.assertNotIn("Check the approved Developer ID", guide)
        self.assertNotIn("approved signing-key fingerprint", guide)


class ReleaseTag(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.env = dict(HOME=str(self.root), GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_CONFIG_NOSYSTEM="1", PATH=os.environ["PATH"])
        self.git("init", "-q", "--initial-branch=main")
        self.git("config", "user.name", "Release test")
        self.git("config", "user.email", "release@example.invalid")
        self.key = self.public_key("approved")
        (self.root / "release").mkdir()
        (self.root / f"release/{TAG}-signer.txt").write_bytes(self.key.read_bytes())
        self.git("add", "release")
        self.git("commit", "-qm", "Reviewed criteria")
        self.criteria = self.git("rev-parse", "HEAD")
        (self.root / "Cargo.toml").write_text('[package]\nversion = "9.8.7"\n')
        (self.root / "CHANGELOG.md").write_text("## 9.8.7 — 2026-12-20\n")
        self.git("add", "Cargo.toml", "CHANGELOG.md")
        self.git("commit", "-qm", "Candidate")
        self.commit = self.git("rev-parse", "HEAD")
        self.approval = self.approve(self.commit)
        self.git("config", "gpg.format", "ssh")
        self.git("config", "user.signingkey", str(self.root / "approved"))

    def approve(self, candidate, *, digest=None):
        raw = json.dumps(dict(candidate=candidate, product_version=TAG[1:], lineage="independent-review")).encode()
        (self.root / f"release/{TAG}-requirements.json").write_bytes(raw)
        self.git("add", "release")
        self.git("commit", "-qm", "Review separate candidate requirements")
        record = dict(format="qleisli.stable-requirements-approval", version=1, product_version=TAG[1:],
                      requirements_base=self.git("rev-parse", "HEAD"),
                      requirements_sha256=digest or hashlib.sha256(raw).hexdigest(),
                      decision="approved-before-release", approver="MGYamada",
                      record="https://github.com/MGYamada/Qleisli/pull/1#issuecomment-1")
        (self.root / f"release/{TAG}-requirements-approval.json").write_text(json.dumps(record))
        self.git("add", "release")
        self.git("commit", "-qm", "Record fixture approval")
        approval = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "--detach", self.commit)
        return approval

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
            [sys.executable, CHECK, tag, commit or self.commit, "--criteria-commit", self.criteria,
             "--approval-commit", self.approval, "--ssh-key", key or self.key, *flags],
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
        self.assertEqual(subprocess.check_output(
            [sys.executable, CHECK, TAG, self.commit, "--criteria-commit", self.criteria,
             "--approval-commit", self.approval],
            cwd=self.root, env=self.env, text=True).strip(), oid)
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

    def test_same_version_and_signer_still_require_the_exact_approved_candidate(self):
        original = self.commit
        self.git("commit", "--allow-empty", "-qm", "Same version, new candidate")
        self.commit = self.git("rev-parse", "HEAD")
        self.signed()
        self.check(error="approved release candidate")
        self.approval = self.approve(self.commit)
        self.check()
        self.approval = self.approve(original)
        self.check(error="approved release candidate")

    def test_approval_pin_is_separate_and_binds_the_reviewed_bytes(self):
        self.signed()
        self.approval = self.approve(self.commit, digest="0" * 64)
        self.check(error="exact requirements base and digest")
        for value in (self.commit, self.commit[:8], "", "HEAD"):
            self.approval = value
            self.check(error="separate full release approval commit")

    def test_unsigned_and_lightweight(self):
        self.git("tag", "-a", TAG, "-m", "Unsigned")
        self.check(error="single SSH signature")
        self.git("tag", "v1.0.0")
        self.check(tag="v1.0.0", error="annotated release tag")

    def test_authorization_is_narrower_than_the_ordinary_signers_file(self):
        self.signed()
        ordinary = self.root / "ordinary"
        ordinary.write_text("contributor@example.invalid " + self.key.read_text())
        self.git("config", "gpg.ssh.allowedSignersFile", str(ordinary))
        other = self.public_key("other")
        self.check(key=other, error="reviewed release signer")
        other.write_bytes(other.read_bytes() + self.key.read_bytes())
        self.check(key=other, error="one OpenSSH public key")

    def test_immutable_public_tag_uses_the_dispatch_key_and_object(self):
        # The original tag predates the publication gate's new release records.
        tag = v034_public.TAG
        self.git("tag", "-s", tag, "-m", "Historical public download")
        key = " ".join(self.key.read_text().split()[:2])
        digest = hashlib.sha256(base64.b64decode(key.split()[1])).digest()
        selection = dict(
            id=1, tag_object=self.git("rev-parse", tag), tag_key=key,
            tag_fingerprint="SHA256:" + base64.b64encode(digest).decode().rstrip("="),
            assets={name: dict(id=i, bytes=1, sha256=f"sha256:{i:064x}")
                    for i, name in enumerate(sorted(v034_public.NAMES), 1)},
        )
        with chdir(self.root), patch.dict(os.environ, self.env, clear=True):
            v034_public.tag(selection, self.commit)
            with self.assertRaisesRegex(ValueError, "direct target"):
                v034_public.tag(selection, self.criteria)
            with self.assertRaisesRegex(ValueError, "unexpected signed release tag"):
                v034_public.tag(dict(selection, tag_object="0" * 40), self.commit)
            with self.assertRaisesRegex(ValueError, "verify-tag failed"):
                v034_public.verify_tag(tag, self.commit, self.public_key("other"))
        self.check(tag=tag, error="Cargo.toml version")

    def test_tag_syntax_and_version(self):
        for invalid in ["v", "vfoo/bar", "v9.8.7-x", "v09.8.7"]:
            self.check(tag=invalid, error="versioned release tag")
        self.git("tag", "-s", "v1.2.3", "-m", "Wrong version")
        self.check(tag="v1.2.3", error="Cargo.toml version")

    def test_missing_heading_at_tagged_commit(self):
        (self.root / "CHANGELOG.md").write_text("## Unreleased\n")
        self.git("commit", "-qam", "No release heading")
        self.commit = self.git("rev-parse", "HEAD")
        self.signed()
        self.check(error="missing version heading")

    def test_wrong_signer_even_when_caller_supplies_its_key(self):
        other = self.public_key("other")
        self.git("config", "user.signingkey", str(self.root / "other"))
        self.signed()
        self.check(key=other, error="reviewed release signer")
        self.check(error="verify-tag failed")
        self.criteria = self.commit
        self.check(error="separate full release criteria commit")

    def test_mismatched_name_and_target(self):
        oid = self.signed()
        self.git("update-ref", "refs/tags/v1.0.0", oid)
        self.check(tag="v1.0.0", error="tag name")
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
