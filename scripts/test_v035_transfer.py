#!/usr/bin/env python3
"""Test v0.3.5 and v0.3.6 distribution guards and a dummy CMS transfer without Apple credentials.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from base64 import b64encode
from contextlib import redirect_stderr
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import github_macos_signing_rehearsal as signing
from test_macos_distribution import encoded, mac_inputs
import v035_transfer as transfer
from v035_transfer import digest, openssl


class DistributionRoute(unittest.TestCase):
    version = "0.3.5"
    label = "v035"

    def test_neither_rehearsal_nor_installation_alone_can_request_a_signature(self):
        env = dict(APPROVAL="a" * 40, DISTRIBUTION="true", INSTALL="true", RECIPIENT="b" * 64,
                   VERIFICATION_SHA256="c" * 64)
        with patch.object(transfer, "protected_controller") as dispatch, \
                patch.object(transfer.PROFILES[self.version], "environment_identity") as check:
            for change in (dict(APPROVAL="main"), dict(APPROVAL=""), dict(INSTALL="false"),
                           dict(DISTRIBUTION="false"), dict(RECIPIENT=""), dict(VERIFICATION_SHA256=""),
                           dict(VERIFICATION_SHA256=env["RECIPIENT"]),
                           dict(VERIFICATION_SHA256=transfer.prior.PIN)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    transfer.route(self.version, env | change)
            dispatch.assert_not_called()
            check.assert_not_called()
            self.assertEqual(transfer.route(self.version, env), self.label)
            dispatch.assert_called_once_with()
            check.assert_called_once_with(env)
            check.side_effect = ValueError("environment")
            with self.assertRaisesRegex(ValueError, "environment"):
                transfer.route(self.version, env)
            self.assertEqual(transfer.route("0.3.4", env), "v034")
            with self.assertRaises(ValueError):
                transfer.route("0.3.3", env)


class DistributionRoute036(DistributionRoute):
    version = "0.3.6"
    label = "v036"

    def test_only_distribution_mode_can_select_this_source(self):
        from stage_github_macos_signing_input import source_product
        manifest = b'[package]\nname="qleisli"\nversion="0.3.6"\npublish=false\n'
        with patch("stage_github_macos_signing_input.git", side_effect=[manifest, manifest, b"b" * 40]):
            with self.assertRaisesRegex(ValueError, "unsupported unsigned"):
                source_product("a" * 40)
            self.assertEqual(source_product("a" * 40, distribution=True), (self.version, "b" * 40))
        with self.assertRaisesRegex(ValueError, "unsupported transfer"):
            transfer.route("0.3.7", {"VERIFICATION_SHA256": ""})


class VerificationEnvelope(unittest.TestCase):
    version = "0.3.5"
    label = "v035"
    other = "v036"

    @classmethod
    def setUpClass(cls):
        def fixture():
            key = openssl("genpkey", "-quiet", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:3072")
            return key, cls.cert(key, "Test")
        cls.key, cls.der = fixture()
        cls.owner_der = fixture()[1]

    @staticmethod
    def cert(key, label):
        return openssl("req", "-x509", "-key", "/dev/stdin", "-days", "10", "-subj",
                       "/CN=" + label, "-outform", "DER", data=key)

    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.records = self.work / "receipts"
        self.records.mkdir()
        (self.work / "staged").mkdir()
        self.source = "a" * 40
        self.target = transfer.TARGETS[1]
        self.rows = mac_inputs(self.source, "b" * 40, self.version)
        self.enterContext(patch("macos_distribution.read_file", return_value=encoded(self.rows)))
        self.row = self.rows[self.target]
        self.env = dict(SOURCE_COMMIT=self.source, TARGET=self.target, OWNER_SHA256=digest(self.owner_der),
                        VERIFICATION_SHA256=digest(self.der), VERIFICATION_DER_BASE64=b64encode(self.der).decode(),
                        DISTRIBUTION_CANDIDATE="true", VERIFY_INSTALLED="true", TRANSFER_PROFILE=self.label)
        self.checked = self.work / f"checked-{self.label}.json"
        self.output = self.work / f"qleisli-{self.version}-{self.target}.pkg"
        self.package = self.work / f"qualification-{self.label}.cms"
        self.clear = b"test installer\0" * 128
        (self.work / "recipient.der").write_bytes(self.owner_der)
        (self.work / "staged/selection.json").write_bytes(encoded(self.row))
        (self.records / "source-selection.json").write_bytes(encoded(self.row))

    def test_receipts_and_output_are_bound_to_the_installed_owner_archive(self):
        transfer.transfer(self.work, "check", self.env)
        transfer.require_prepared(self.work, self.row, self.env)
        (self.records / "distribution-input.json").write_bytes(encoded(transfer.signing_input(self.row)))
        (self.work / "stapled-distribution.pkg").write_bytes(self.clear)
        retained = b"fixture owner envelope"
        (self.work / "stapled.pkg.cms").write_bytes(retained)
        archive = dict(size=len(self.clear), sha256=digest(self.clear))
        for name in ("stapled-product", "native-installation"):
            (self.records / (name + ".json")).write_bytes(encoded(dict(archive=archive)))
        owner = dict(format="qleisli.encrypted-macos-package", version=1, source_commit=self.source,
                     target=self.target, archive=archive, recipient_der_sha256=self.env["OWNER_SHA256"],
                     cms_sha256=digest(retained), purpose="distribution-candidate", filename=self.output.name)
        receipt = self.records / "encrypted-package.json"
        receipt.write_bytes(encoded(owner | {"filename": self.output.name.replace(self.version, "0.3.4")}))
        with self.assertRaises(ValueError):
            transfer.transfer(self.work, "seal", self.env)
        self.assertFalse(self.package.exists())
        receipt.write_bytes(encoded(owner))
        transfer.transfer(self.work, "seal", self.env)
        report = json.loads((self.records / "qualification-transfer.json").read_bytes())
        self.assertEqual(report["format"], f"qleisli.{self.label}-verification-transfer")
        self.assertEqual(report["retention_sha256"], digest(retained))
        self.assertNotIn(self.clear, self.package.read_bytes())
        pem = transfer.certificate(self.env["VERIFICATION_DER_BASE64"], digest(self.der), before_signing=False)
        for change in (dict(format="qleisli.v034-verification-transfer"), dict(target=transfer.TARGETS[0]),
                       dict(format=f"qleisli.{self.other}-verification-transfer"),
                       dict(source_commit="f" * 40), dict(archive={}), dict(version=True),
                       dict(cms_sha256="0" * 64), dict(recipient_der_sha256=self.env["OWNER_SHA256"])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                transfer.open_transfer(self.work, report | change, pem, self.key, self.env, version=self.version)
            self.assertFalse(self.output.exists())
        raw = (self.records / "qualification-transfer.json").read_bytes()
        (self.work / "transfer.json").write_bytes(raw)
        selected = self.env | {"TRANSFER_SHA256": digest(raw)}
        argv = ["transfer", "open", "--work", str(self.work)]
        other = "0.3.5" if self.version == "0.3.6" else "0.3.6"
        with patch("os.umask"), patch.dict(os.environ, selected, clear=True):
            with patch("sys.argv", argv + ["--open-version", other]), self.assertRaisesRegex(ValueError, "release"):
                transfer.main()
            if self.version != "0.3.5":
                argv += ["--open-version", self.version]
            with patch("sys.argv", argv):
                os.environ[transfer.KEYS[self.version]] = b64encode(self.key).decode()
                transfer.main()
                self.assertNotIn(transfer.KEYS[self.version], os.environ)
        self.assertEqual(self.output.read_bytes(), self.clear)
        with self.assertRaises(ValueError):
            transfer.open_transfer(self.work, report, pem, self.key, self.env, version=self.version)

    def test_missing_wrong_or_reused_recipients_are_rejected(self):
        same_key = self.cert(self.key, "Another certificate for the same key")
        for change in (dict(DISTRIBUTION_CANDIDATE="false"), dict(VERIFY_INSTALLED="false"),
                       dict(TRANSFER_PROFILE="v034"), dict(TRANSFER_PROFILE=self.other),
                       {transfer.SECRET: "forbidden"}, {transfer.KEYS["0.3.6"]: "forbidden"},
                       dict(OWNER_SHA256=digest(self.der)), dict(OWNER_SHA256="e" * 64),
                       dict(VERIFICATION_SHA256=transfer.prior.PIN), dict(VERIFICATION_DER_BASE64=""),
                       dict(VERIFICATION_SHA256="d" * 64), dict(TARGET=transfer.TARGETS[0])):
            with self.subTest(fields=list(change)), self.assertRaises(ValueError):
                transfer.transfer(self.work, "check", self.env | change)
        (self.work / "recipient.der").write_bytes(same_key)
        with self.assertRaisesRegex(ValueError, "separate"):
            transfer.transfer(self.work, "check", self.env | dict(OWNER_SHA256=digest(same_key)))
        self.assertFalse(self.checked.exists())

    def test_every_stage_refuses_before_credential_access(self):
        with patch.object(signing, "require_native_target"), patch.object(signing, "read_inputs") as read, \
                patch.object(signing, "sign_checker") as checker, redirect_stderr(io.StringIO()):
            for stage in ("sign-checker", "sign-product", "notarize"):
                with patch("sys.argv", ["workflow", stage, "--work", str(self.work)]):
                    for changes in ({}, dict(DISTRIBUTION_CANDIDATE="false")):
                        with patch.dict(os.environ, self.env | changes, clear=True), self.assertRaises(SystemExit):
                            signing.main()
            read.assert_not_called()
            checker.assert_not_called()
            transfer.transfer(self.work, "check", self.env)
            with patch("sys.argv", ["workflow", "sign-checker", "--work", str(self.work)]):
                with patch.dict(os.environ, self.env | dict(VERIFICATION_SHA256="e" * 64), clear=True), \
                        self.assertRaises(SystemExit):
                    signing.main()
                checker.assert_not_called()
                with patch.dict(os.environ, self.env, clear=True):
                    signing.main()
                checker.assert_called_once()
                self.assertEqual(checker.call_args.args[1]["install_location"], f"/Library/Qleisli/{self.version}")
                self.assertEqual(json.loads((self.records / "distribution-input.json").read_bytes()),
                                 transfer.signing_input(self.row))
                read.assert_not_called()


class VerificationEnvelope036(VerificationEnvelope):
    version = "0.3.6"
    label = "v036"
    other = "v035"

    def test_recipient_checks_are_bound_to_the_exact_product(self):
        transfer.transfer(self.work, "check", self.env)
        for env in (dict(TRANSFER_PROFILE=self.other), {transfer.SECRET: "forbidden"},
                    {transfer.KEYS[self.version]: "forbidden"}):
            with self.assertRaises(ValueError):
                transfer.require_prepared(self.work, self.row, self.env | env)
        changed = json.loads(self.checked.read_bytes()) | {"product_version": "0.3.5"}
        self.checked.write_bytes(encoded(changed))
        with self.assertRaisesRegex(ValueError, "checked recipients"):
            transfer.require_prepared(self.work, self.row, self.env)


if __name__ == "__main__":
    unittest.main()
