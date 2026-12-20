#!/usr/bin/env python3
"""Exercise the encrypted host handoff without a signing identity or an installed package.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import v034_transfer as transfer


class TransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.key = transfer.openssl("genpkey", "-quiet", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:3072")
        der = transfer.openssl("req", "-x509", "-key", "/dev/stdin", "-days", "10", "-subj",
                               "/CN=Qualification Test", "-outform", "DER", data=cls.key)
        cls.pin = transfer.digest(der)
        cls.pem = transfer.recipient(der, cls.pin)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.records = self.work / "receipts"
        self.records.mkdir()
        self.source = "c" * 40
        self.target = transfer.TARGETS[0]
        self.owner = "e" * 64
        self.output = self.work / f"qleisli-0.3.4-{self.target}.pkg"
        self.sealed = self.work / transfer.ENVELOPE
        self.keyfile = self.work / "fixture.pem"
        self.keyfile.write_bytes(self.pem)
        self.args = (self.work, self.source, self.target, self.owner, self.pin)
        self.payload = b"test package\0" * 1024
        self.installer = self.work / "stapled-distribution.pkg"
        self.installer.write_bytes(self.payload)
        retained = b"prior owner envelope"
        (self.work / "stapled.pkg.cms").write_bytes(retained)
        archive = dict(sha256=transfer.digest(self.payload), size=len(self.payload))
        self.selected = dict(target=self.target, source_commit=self.source, product_version="0.3.4")
        self.write("source-selection", self.selected)
        self.write("stapled-product", dict(archive=archive))
        self.write("native-installation", dict(archive=archive))
        self.write("encrypted-package", dict(format="qleisli.encrypted-macos-package", version=1,
                   source_commit=self.source, target=self.target, archive=archive, recipient_der_sha256=self.owner,
                   cms_sha256=transfer.digest(retained), purpose="distribution-candidate", filename=self.output.name))

    def write(self, name, value):
        (self.records / (name + ".json")).write_text(json.dumps(value))

    def trust_fixture(self):
        self.enterContext(patch.object(transfer, "CERT", self.keyfile))
        self.enterContext(patch.object(transfer, "PIN", self.pin))

    def seal(self):
        transfer.seal(*self.args)
        return json.loads((self.records / "qualification-transfer.json").read_text())

    def test_checked_in_file_is_only_the_pinned_public_certificate(self):
        pem = transfer.CERT.read_bytes()
        der = transfer.openssl("x509", "-outform", "DER", data=pem)
        self.assertEqual(transfer.digest(der), transfer.PIN)
        self.assertEqual(pem, transfer.openssl("x509", "-inform", "DER", data=der))

    def test_independent_envelopes_and_byte_identical_recovery(self):
        self.trust_fixture()
        before = {p: p.read_bytes() for p in self.work.rglob("*") if p.is_file()}
        report = self.seal()
        self.assertNotIn(self.payload, self.sealed.read_bytes())
        for path, value in before.items():
            self.assertEqual(path.read_bytes(), value)
        transfer.open_transfer(self.sealed, self.output, report, self.key)
        self.assertEqual(self.output.read_bytes(), self.payload)
        with self.assertRaises(ValueError):
            transfer.open_transfer(self.sealed, self.output, report, self.key)
        with self.assertRaises(FileExistsError):
            self.seal()

    def test_wrong_inputs_cannot_create_a_transfer(self):
        self.trust_fixture()
        for field, value in (("source_commit", "d" * 40), ("target", transfer.TARGETS[1]),
                             ("product_version", "0.3.3")):
            self.write("source-selection", self.selected | {field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.seal()
        self.write("source-selection", self.selected)
        with self.assertRaises(ValueError):
            transfer.seal(*self.args[:3], self.pin, self.pin)
        with self.assertRaises(ValueError):
            transfer.seal(*self.args[:-1], "0" * 64)
        self.installer.write_bytes(self.payload[::-1])
        with self.assertRaises(ValueError):
            self.seal()
        self.installer.write_bytes(self.payload)
        (self.work / "stapled.pkg.cms").write_bytes(b"changed")
        with self.assertRaises(ValueError):
            self.seal()
        self.assertFalse(self.sealed.exists())

    def test_certificate_replacement_or_trailing_data(self):
        self.trust_fixture()
        self.keyfile.write_bytes(self.pem * 2)
        with self.assertRaises(ValueError):
            self.seal()
        self.assertFalse(self.sealed.exists())

    def test_wrong_key_and_tampering_leave_no_package(self):
        self.trust_fixture()
        report = self.seal()
        wrong = transfer.openssl("genpkey", "-quiet", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:3072")
        with self.assertRaises(ValueError):
            transfer.open_transfer(self.sealed, self.output, report, wrong)
        for changes in (dict(recipient_der_sha256=self.owner), dict(archive={}),
                        dict(target=transfer.TARGETS[1]), dict(cms_sha256="b" * 64)):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                transfer.open_transfer(self.sealed, self.output, report | changes, self.key)
        raw = self.sealed.read_bytes()
        self.sealed.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
        report["cms_sha256"] = transfer.digest(self.sealed.read_bytes())
        with self.assertRaises((subprocess.CalledProcessError, ValueError)):
            transfer.open_transfer(self.sealed, self.output, report, self.key)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
