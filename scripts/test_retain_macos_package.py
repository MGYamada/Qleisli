"""Exercise encrypted retention without signing, Apple credentials or a real package.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from base64 import b64encode
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from retain_macos_package import openssl, prepare, seal


class RetentionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        keys = tempfile.TemporaryDirectory()
        cls.addClassCleanup(keys.cleanup)
        cls.key = Path(keys.name) / "key.pem"
        cls.der = openssl("req", "-newkey", "rsa:3072", "-nodes", "-x509", "-days", "10",
                          "-keyout", cls.key, "-subj", "/CN=Fixture", "-outform", "DER")
        cls.pin = sha256(cls.der).hexdigest()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.records = self.work / "receipts"
        self.records.mkdir()
        self.payload = b"\x00\xffpkg\r\n" * 4096
        self.pkg = self.work / "stapled-rehearsal.pkg"
        self.pkg.write_bytes(self.payload)
        self.output = self.work / "stapled.pkg.cms"
        self.source = "a" * 40
        self.target = "aarch64-apple-darwin"
        self.write("source-selection", dict(source_commit=self.source, target=self.target))
        identity = dict(version=1, route=dict(target=self.target, team="fixture", minimum_macos="15.0"),
                        archive=dict(sha256=sha256(self.payload).hexdigest(), size=len(self.payload)))
        self.write("stapled-product", dict(format="qleisli.stapled-macos-product", **identity))
        controls = dict(refusals=dict(wrong_release="rejected"))
        self.install = dict(format="qleisli.native-macos-installation", **identity, checker_selection=controls,
                            offline_first_use=dict(checker_selection=controls, isolation=dict(control_denied=True)))
        self.write("native-installation", self.install)

    def write(self, name, value):
        (self.records / (name + ".json")).write_text(json.dumps(value))

    def test_round_trip_tamper_refusal_and_no_overwrite(self):
        prepare(self.work, b64encode(self.der), self.pin)
        seal(self.work, self.pin, self.source, self.target)
        encrypted = self.output.read_bytes()
        self.assertNotIn(self.payload, encrypted)
        decrypt = ("cms", "-decrypt", "-binary", "-inform", "DER", "-inkey", self.key)
        self.assertEqual(openssl(*decrypt, data=encrypted), self.payload)
        receipt = json.loads((self.records / "encrypted-package.json").read_bytes())
        self.assertEqual(receipt["cms_sha256"], sha256(encrypted).hexdigest())
        self.assertEqual(receipt["archive"]["sha256"], sha256(self.payload).hexdigest())
        with self.assertRaises(subprocess.CalledProcessError):
            openssl(*decrypt, data=encrypted[:-1] + bytes([encrypted[-1] ^ 1]))
        with self.assertRaises(FileExistsError):
            seal(self.work, self.pin, self.source, self.target)
        self.assertEqual(self.output.read_bytes(), encrypted)

    def test_distribution_requires_a_distinct_package_and_matching_receipts(self):
        from v032_distribution import reviewed, signing_input
        prepare(self.work, b64encode(self.der), self.pin)
        selected = reviewed(self.target)
        source = selected["source_commit"]
        self.write("source-selection", selected)
        staged = signing_input(selected)
        self.write("distribution-input", staged)
        with self.assertRaises(ValueError):
            seal(self.work, self.pin, source, self.target, distribution=True)
        self.pkg.rename(self.work / "stapled-distribution.pkg")
        product = dict(component=dict(identifier=staged["identifier"], version="0.3.2"),
                       target=self.target, minimum_macos="15.0", payload={"bin/qleisli": "test"},
                       install_location=staged["install_location"])
        stapled = json.loads((self.records / "stapled-product.json").read_text())
        self.write("stapled-product", stapled | product)
        self.write("native-installation", self.install | product | {"payload": {}})
        with self.assertRaises(ValueError):
            seal(self.work, self.pin, source, self.target, distribution=True)
        self.write("native-installation", self.install | product)
        seal(self.work, self.pin, source, self.target, distribution=True)
        result = json.loads((self.records / "encrypted-package.json").read_text())
        self.assertEqual(result["purpose"], "distribution-candidate")
        self.assertEqual(result["filename"], "qleisli-0.3.2-aarch64-apple-darwin.pkg")

    def test_v033_requires_matching_product_and_uses_the_staged_version(self):
        from test_macos_distribution import encoded, mac_inputs
        from macos_distribution import signing_input

        prepare(self.work, b64encode(self.der), self.pin)
        self.pkg.rename(self.work / "stapled-distribution.pkg")
        records = mac_inputs(self.source, "e" * 40)
        selected = records[self.target]
        self.write("source-selection", selected)
        with patch("macos_distribution.read_file", return_value=encoded(records)):
            staged = signing_input(selected)
            self.write("distribution-input", staged)
            product = dict(component=dict(identifier=staged["identifier"], version="0.3.3"),
                           target=self.target, minimum_macos="15.0", payload={"bin/qleisli": "test"},
                           install_location=staged["install_location"])
            stapled = json.loads((self.records / "stapled-product.json").read_text())
            self.write("stapled-product", stapled | product)
            self.write("native-installation", self.install | product | {"install_location": "/Library/Qleisli/0.3.2"})
            with self.assertRaisesRegex(ValueError, "distribution component"):
                seal(self.work, self.pin, self.source, self.target, distribution=True)
            self.assertFalse(self.output.exists())
            self.write("native-installation", self.install | product)
            seal(self.work, self.pin, self.source, self.target, distribution=True)
        result = json.loads((self.records / "encrypted-package.json").read_text())
        self.assertEqual(result["purpose"], "distribution-candidate")
        self.assertEqual(result["filename"], "qleisli-0.3.3-aarch64-apple-darwin.pkg")

    def test_mismatches_fail_before_output(self):
        with self.assertRaises(ValueError):
            prepare(self.work, b64encode(self.der), "b" * 64)
        prepare(self.work, b64encode(self.der), self.pin)
        for pin, source, target in (("b" * 64, self.source, self.target),
                                    (self.pin, "b" * 40, self.target),
                                    (self.pin, self.source, "x86_64-apple-darwin")):
            with self.assertRaises(ValueError):
                seal(self.work, pin, source, target)
        self.pkg.write_bytes(self.payload[::-1])
        with self.assertRaises(ValueError):
            seal(self.work, self.pin, self.source, self.target)
        self.pkg.write_bytes(self.payload)
        self.install["offline_first_use"]["isolation"]["control_denied"] = False
        self.write("native-installation", self.install)
        with self.assertRaises(ValueError):
            seal(self.work, self.pin, self.source, self.target)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
