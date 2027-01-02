"""Exercise each public pair route with temporary keys and synthetic public receipts.

Copyright 2027 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import unittest
from unittest.mock import patch

import test_v034_native as native
import test_v035_pair as previous
import v034_install as install
import v034_pair_use as paired
import v035_pair
import v036_pair as pair
import v036_public as public
from native_companion import ARCHIVE, GNU, TARGETS, pin
import verify_v036_acquisition as auth


class PublishedPair(unittest.TestCase):
    def prepare(self, route="crates_io", target=GNU, phase="pair_initial"):
        return previous.PublishedPair.prepare(self, route, target, phase, auth=auth, pair=pair, public=public)

    def test_each_route_target_and_phase_requires_its_own_signature(self):
        for target in TARGETS:
            for route in ("crates_io", "prebuilt"):
                for phase in ("pair_initial", "pair_replay", "installed"):
                    with self.subTest(target=target, route=route, phase=phase):
                        f = self.prepare(route, target, phase)
                        self.assertEqual(install.trial_version(self.report, f.snap), "0.3.6")
                        if phase != "pair_replay":
                            other = dict(self.report, mode="fresh_offline")
                            self.assertEqual(install.trial_version(other, f.snap), "0.3.6")
                        with self.assertRaises(ValueError):
                            auth.verify_public(f.args)
                        f.sign("qleisli-v035-acquisition")
                        with self.assertRaisesRegex(ValueError, "signature"):
                            auth.verify_pair(f.args, **self.select)

    def test_reject_cross_release_or_changed_public_ancestry_before_installation(self):
        f = self.prepare("prebuilt", TARGETS[0], "pair_replay")
        for row, changes in (
            (self.report, dict(format=v035_pair.FORMAT, source="b" * 40, release_authority=True,
                               mode="online", route="crates_io", installer_sha256=pin(b"helper"))),
            (self.report["public"], dict(release_id=v035_pair.RELEASE_ID, tag_object=v035_pair.TAG_OBJECT,
                                          anonymous=False, url=public.DOWNLOAD + "wrong.pkg")),
            (self.receipt, dict(product_version="0.3.5", max_offline_seconds=3600,
                                requirements_sha256=pin(b"old requirements"))),
            (f.snap, dict(public_id=pin(b"other"), candidate_id=pin(b"different"),
                          support_crate=dict(bytes=1, sha256=pin(b"changed")))),
            (f.snap["test_scope"], dict(previous_replay_id=pin(b"other"), max_offline_seconds=86_401)),
        ):
            for key, value in changes.items():
                with self.subTest(key=key), patch.dict(row, {key: value}), self.assertRaises(ValueError):
                    install.trial_version(self.report, f.snap)
        with self.assertRaisesRegex(ValueError, "missing"):
            install.trial_version(self.report)
        with patch.dict(f.snap["test_scope"], previous_replay_id=pin(b"other")), \
                patch.object(install.trial, "private"), patch.object(install, "mac_install") as start:
            with self.assertRaises(ValueError):
                install.launch(f.root, self.report, f.snap)
            start.assert_not_called()

    def test_deadline_and_replay_identity(self):
        f = self.prepare(phase="pair_replay")
        for row, change in ((f.policy, dict(max_offline_seconds=3600)),
                            (f.rev, dict(expires_at=f.rev["issued_at"] + 86_401)),
                            (f.snap, dict(expires_at=f.snap["issued_at"] + 86_401)),
                            (f.rev, dict(revoked=[f.snap["public_id"]]))):
            with patch.dict(row, change):
                f.sign()
                with self.assertRaises(ValueError):
                    auth.verify_pair(f.args, **self.select)
        f.sign()
        with patch.object(f.now, "return_value", f.rev["expires_at"]), self.assertRaises(ValueError):
            auth.verify_pair(f.args, **self.select)
        f.put("issued.json", b"different")
        with self.assertRaises(ValueError):
            auth.verify_pair(f.args, **self.select)

    def test_copy_only_after_matching_the_exact_release_support(self):
        f = self.prepare()
        for name, content in ((self.report["package"], b"upstream"), (ARCHIVE, b"companion"),
                              (v035_pair.SUPPORT, b"support"), (pair.SUPPORT, b"other")):
            f.put(name, content)
        self.report["build"] = {}
        with patch.object(paired, "install", side_effect=InterruptedError) as copy:
            with self.assertRaisesRegex(ValueError, "changed approved archive"):
                paired.run(f.root, self.report, f.snap, f.root)
            copy.assert_not_called()
            f.put(pair.SUPPORT, b"support")
            with self.assertRaises(InterruptedError):
                paired.run(f.root, self.report, f.snap, f.root)
            copy.assert_called_once()

    def test_native_decisions_require_both_tools_and_the_exact_subject(self):
        for route in ("crates_io", "prebuilt"):
            self.prepare(route)
            native.AcquiredTrial.check_trial_bytes(self, "pair")
            for change in (dict(product_version="0.3.5"), dict(stage="installed")):
                with patch.dict(self.receipt, change), self.assertRaises(ValueError):
                    native.AcquiredTrial.check_trial_bytes(self, "pair")

    def test_distinct_installed_operation(self):
        f = self.prepare(phase="installed")
        for change in (dict(installer_source_sha256=v035_pair.INSTALLER), dict(installer_target="other"),
                       dict(phase="pair_initial")):
            with patch.dict(self.report, change), self.assertRaises(ValueError):
                install.trial_version(self.report, f.snap)


if __name__ == "__main__":
    unittest.main()
