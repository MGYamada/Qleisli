"""Fail-closed checks for the read-only archive controller.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import unittest
from unittest.mock import patch

import audit_v033_linux_archive as runner
from check_distribution import DistributionError


class ReviewedLinuxArchive(unittest.TestCase):
    def test_exact_build(self):
        record = runner.approved_input()
        self.assertEqual(record["package"]["name"], "qleisli-0.3.3-x86_64-unknown-linux-gnu.tar.gz")
        self.assertEqual(record["package"]["sha256"],
                         "5854ed574e1b48ee8f2941d1327c19d498874a0da83026396de4d8b0bd4c81d2")
        self.assertEqual(record["package"]["size"], 42962539)
        self.assertEqual(set(record["executables"]), {"qleisli", "qleisli-kernel"})

    def test_approval_cannot_be_replaced(self):
        for field in ("REQUIREMENTS", "APPROVAL", "SOURCE", "TREE", "ARCHIVE"):
            with self.subTest(field=field), patch.object(runner, field, "0" * len(getattr(runner, field))):
                with self.assertRaises(DistributionError):
                    runner.approved_input()

    def test_refuse_before_unpack(self):
        with patch.object(runner, "ZipFile") as unzip:
            for data in (b"", b"fake archive", bytes(43429367)):
                with self.assertRaisesRegex(DistributionError, "wrong Linux input ZIP"):
                    runner.load_archive(data)
            unzip.assert_not_called()

    def test_operator_environment(self):
        runner.check_environment({"HOME": "/tmp", "PATH": "/usr/bin:/bin"})
        for field in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "QLEISLI_KERNEL", "GITHUB_TOKEN", "GH_TOKEN"):
            with self.subTest(field=field), self.assertRaises(DistributionError):
                runner.check_environment({field: "substitute"})


if __name__ == "__main__":
    unittest.main()
