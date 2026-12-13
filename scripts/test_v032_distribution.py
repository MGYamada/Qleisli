#!/usr/bin/env python3
"""Exercise the candidate selection, signing constraints and detached acquisition signatures.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import v032_distribution as dist
import verify_v032_acquisition as acquisition
from check_ratification_packet import ROOT


class MacDistribution(unittest.TestCase):
    def test_only_selected_builds_change_component(self):
        for target in dist.TARGETS:
            actual = dist.reviewed(target)
            signed = dist.signing_input(actual)
            self.assertNotEqual(signed["identifier"], actual["identifier"])
            self.assertEqual(signed["install_location"], "/Library/Qleisli/0.3.2")
            product = dict(target=target, minimum_macos="15.0", install_location=signed["install_location"],
                           component=dict(identifier=signed["identifier"], version="0.3.2"))
            dist.check_product(product, target)
            for field in ("source_commit", "artifact", "checker", "minimum_macos", "gmp", "source_tree"):
                with self.subTest(target=target, field=field), self.assertRaises(ValueError):
                    dist.signing_input(actual | {field: "changed"})
            with self.assertRaises(ValueError):
                dist.signing_input(signed)
            with self.assertRaises(ValueError):
                dist.check_product(product | {"install_location": actual["install_location"]}, target)
            with self.assertRaises(ValueError):
                dist.check_product(product, next(arch for arch in dist.TARGETS if arch != target))

    def test_wrong_artifact_refused_before_owner_lookup(self):
        selection = dist.reviewed("aarch64-apple-darwin")
        with self.assertRaisesRegex(ValueError, "unsigned artifact selection"):
            dist.preflight(selection | {"run_id": "1"}, api=self.fail)

    def test_workflow_requires_approval_install_and_encryption(self):
        workflow = (ROOT / ".github/workflows/macos-signing-rehearsal.yml").read_text()
        self.assertIn("default: false", workflow.split("      distribution_candidate:")[1].split("      source_commit:")[0])
        before, after = workflow.split("  sign-and-notarize:\n")
        for condition in ('test "$INSTALL" = true', '[[ "$RECIPIENT" =~ ^[0-9a-f]{64}$ ]]',
                          'scripts/v032_distribution.py --selection "$evidence"'):
            self.assertIn(condition, before)
        self.assertIn("DISTRIBUTION_CANDIDATE: ${{ inputs.distribution_candidate }}", after)
        self.assertIn("encrypted-macos-candidate", after)
        self.assertNotIn("contents: write", workflow)


class AuthenticatedInput(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = root
        self.enterContext(patch.object(acquisition.time, "time", return_value=100))
        self.private = root / "test"
        subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", self.private], check=True)
        self.args = SimpleNamespace(records=root, signature=root / "statement.sig", key=root / "test.pub",
                                    policy=root / "policy", upstream=root / "pkg", companion=root / "companion",
                                    support=root / "support")
        target = "aarch64-apple-darwin"
        route = dict(route="candidate", target=target, companion_target=target, schema=1, issued_at=90, expires_at=110)
        self.rev = dict(**route, revoked=[])
        self.snap = dict(**route, os_abi="test", product_version="0.3.2", candidate_id=acquisition.digest(b"candidate"),
                         compatibility_id=acquisition.digest(b"fixture"))
        (root / "compatibility.json").write_bytes(b"fixture")
        for name, file in (("upstream_asset", self.args.upstream), ("companion_asset", self.args.companion),
                           ("support_crate", self.args.support)):
            file.write_bytes(name.encode())
            self.snap[name] = dict(bytes=len(name), sha256=acquisition.digest(name.encode()))
        self.policy = dict(route="candidate", os_abi="test", target=target, clock="system_utc", max_offline_seconds=9,
                           key_sha256=acquisition.digest(self.args.key.read_bytes()))
        self.sign()

    def pin(self):
        self.args.policy.write_text(json.dumps(self.policy))
        self.args.policy_sha256 = acquisition.digest(self.args.policy.read_bytes())

    def sign(self):
        snapshot, revocations = json.dumps(self.snap).encode(), json.dumps(self.rev).encode()
        (self.root / "snapshot.json").write_bytes(snapshot)
        (self.root / "revocations.json").write_bytes(revocations)
        self.policy["revocations_sha256"] = acquisition.digest(revocations)
        self.pin()
        signed = subprocess.run(["/usr/bin/ssh-keygen", "-Y", "sign", "-f", self.private, "-n", acquisition.NAMESPACE],
                                input=acquisition.statement(snapshot, revocations), capture_output=True, check=True)
        self.args.signature.write_bytes(signed.stdout)

    def test_verified_pins_and_rejection_after_mutation(self):
        result = acquisition.verify(self.args)
        self.assertEqual(result["acquired_at"], 100)
        self.assertEqual(result["snapshot_sha256"], acquisition.digest((self.root / "snapshot.json").read_bytes()))
        for file in (self.args.policy, self.args.key, self.root / "snapshot.json", self.root / "revocations.json",
                     self.root / "compatibility.json", self.args.upstream, self.args.companion, self.args.support):
            data = file.read_bytes()
            file.write_bytes(bytes([data[0] ^ 1]) + data[1:])
            with self.subTest(file=file.name), self.assertRaises(ValueError):
                acquisition.verify(self.args)
            file.write_bytes(data)

    def test_seven_day_offline_ceiling(self):
        self.policy["max_offline_seconds"] = 604800
        self.pin()
        self.assertEqual(acquisition.verify(self.args)["max_offline_seconds"], 604800)
        self.policy["max_offline_seconds"] += 1
        self.pin()
        with self.assertRaisesRegex(ValueError, "policy"):
            acquisition.verify(self.args)

    def test_missing_records_wrong_signer_and_unknown_policy_fail(self):
        self.args.signature.write_bytes(b"invalid signature")
        with self.assertRaisesRegex(ValueError, "signature"):
            acquisition.verify(self.args)
        self.sign()
        for field, value in (("clock", ""), ("max_offline_seconds", 0), ("max_offline_seconds", True),
                             ("key_sha256", acquisition.digest(b"other key")),
                             ("revocations_sha256", acquisition.digest(b"other list"))):
            old = self.policy[field]
            self.policy[field] = value
            self.pin()
            with self.subTest(field=field), self.assertRaises(ValueError):
                acquisition.verify(self.args)
            self.policy[field] = old
        self.pin()
        (self.root / "revocations.json").unlink()
        with self.assertRaises(FileNotFoundError):
            acquisition.verify(self.args)

    def test_signed_revocation_route_and_time_failures(self):
        for field, value in (("revoked", [self.snap["candidate_id"]]), ("route", "crates_io"),
                             ("expires_at", 100), ("issued_at", 101), ("target", "x86_64-apple-darwin")):
            old = self.rev[field]
            self.rev[field] = value
            self.sign()
            with self.subTest(field=field), self.assertRaises(ValueError):
                acquisition.verify(self.args)
            self.rev[field] = old
        self.snap.update(route="crates_io", public_id=acquisition.digest(b"public"), pair_id=acquisition.digest(b"pair"))
        self.rev["route"] = "crates_io"
        self.sign()
        with self.assertRaises(ValueError):
            acquisition.verify(self.args)
        self.policy["route"] = "crates_io"
        self.pin()
        self.assertEqual(acquisition.verify(self.args)["route"], "crates_io")
        self.rev["revoked"] = [self.snap["public_id"]]
        self.sign()
        with self.assertRaisesRegex(ValueError, "revoked"):
            acquisition.verify(self.args)


if __name__ == "__main__":
    unittest.main()
