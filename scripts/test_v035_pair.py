"""Exercise public pair gates with synthetic archives and disposable fixture keys.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import unittest
from unittest.mock import patch

import test_v033_acquisition as fixtures
import test_v034_native as native_tests
import v034_install as install
import v034_pair_use as paired
import v035_pair as pair
import v035_public as public
from v034_transfer import digest
from v035_companion import ARCHIVE, GNU, TARGETS, VERSION, encode, pin
import verify_v033_acquisition as shared
import verify_v035_acquisition as auth


class PublishedPair(unittest.TestCase):
    def prepare(self, route="crates_io", target=GNU, phase="pair_initial", *,
                auth=auth, pair=pair, public=public):
        f = self.fixture = fixtures.Acquisition()
        self.addCleanup(f.doCleanups)
        f.verifier = auth
        f.setUp()
        if auth.VERSION == "0.3.6":
            f.policy["max_offline_seconds"] = f.snap["test_scope"]["max_offline_seconds"] = 86_400
        f.policy.update(source_commit=public.SOURCE, requirements_sha256="sha256:" + pair.REQUIREMENTS)
        f.advance("public", "candidate")
        f.route("candidate", target, target)
        f.advance("pair", route)
        f.route(route, target, shared.MUSL if route == "prebuilt" and target == GNU else target)
        f.snap["executables"]["qlirgo"] = fixtures.identity("published " + route)
        self.select = dict(phase=phase, route=route, target=target)
        previous = f.snap["test_scope"]["previous_replay_id"]
        if phase == "pair_replay":
            self.issued = dict(schema=1, issued_at=130)
            for name, mode in (("online", "online"), ("offline", "fresh_offline")):
                receipt = f.receipt("pair", mode, 125, f.snap["candidate_id"])
                receipt["subject"]["public_id"] = f.snap["public_id"]
                self.issued[name] = receipt
            f.policy["replay_sha256"] = f.put("issued.json", encode(self.issued))
        if phase == "installed":
            f.policy["stage"] = "installed"
            for name in shared.BUILDS:
                del f.policy[name]
            del f.snap["test_scope"]
            f.snap.update(schema=1, pair_id=pin(b"issued pair"))
        f.sign()
        self.receipt = auth.verify_pair(f.args, **self.select)
        self.assertEqual(auth.signed_pair_inputs(f.args, **self.select)[:2], (f.policy, f.snap))
        name = pair.upstream(target, version=auth.VERSION)
        download = dict(tag=public.TAG, tag_object=pair.TAG_OBJECT, release_id=pair.RELEASE_ID, anonymous=True,
                        signer_sha256=public.SIGNER, package=f.snap["upstream_asset"], url=public.DOWNLOAD + name)
        self.report = dict(**self.select, source=public.SOURCE, requirements_sha256=pair.REQUIREMENTS, package=name,
                           controller="a" * 40, run_id=12, attempt=1, platform={}, challenge="b" * 32, plan_sha256="c" * 64,
                           mode="replay" if phase == "pair_replay" else "online", acquisition=self.receipt,
                           format=pair.FORMAT, version=1, release_authority=False, public=download)
        if phase == "installed":
            self.report.update(installer_sha256=pin(b"helper"), installer_source_sha256=pair.INSTALLER,
                               installer_target=f.snap["companion_target"])
        self.enterContext(patch.dict(pair.SELECTIONS, {target: digest(encode(pair.selection(f.snap)))}))
        self.enterContext(patch.dict(pair.REPLAYS, {target: previous}))
        return f

    def test_hosts_routes_and_operations_are_selected_independently(self):
        for target in TARGETS:
            for route in ("crates_io", "prebuilt"):
                for phase in ("pair_initial", "pair_replay", "installed"):
                    with self.subTest(target=target, route=route, phase=phase):
                        f = self.prepare(route, target, phase)
                        self.assertEqual(install.trial_version(self.report, f.snap), VERSION)
                        if phase != "pair_replay":
                            self.assertEqual(install.trial_version(dict(self.report, mode="fresh_offline"), f.snap), VERSION)
                        for other in (auth.verify, auth.verify_public):
                            with self.assertRaisesRegex(ValueError, "only native"):
                                other(f.args)
                        for change in (dict(phase="pair_replay" if phase == "pair_initial" else "pair_initial"),
                                       dict(route="prebuilt" if route == "crates_io" else "crates_io"),
                                       dict(target=TARGETS[0] if target == GNU else GNU), dict(phase="public_initial")):
                            with self.assertRaises(ValueError):
                                auth.signed_pair_inputs(f.args, **(self.select | change))

    def test_only_the_new_explicit_call_can_select_a_published_pair(self):
        f = self.prepare()
        for version, published in (("0.3.5", True), ("0.3.4", False), ("0.3.3", False)):
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                shared.check_policy(f.policy, version, published=published, pair=("pair_initial", "crates_io", GNU))
        for route, companion in (("crates_io", shared.MUSL), ("prebuilt", GNU)):
            f.route(route, GNU, companion)
            f.sign()
            with self.assertRaisesRegex(ValueError, "route or target"):
                auth.verify_pair(f.args, **dict(self.select, route=route))

    def test_no_archive_substitution_or_inherited_signature(self):
        f = self.prepare()
        for path in (f.args.upstream, f.args.companion, f.args.support, f.args.signature, f.args.key,
                     f.root / "previous-replay.json", f.root / "revocations.json", f.root / "snapshot.json"):
            original = path.read_bytes()
            path.write_bytes(b"different")
            with self.subTest(name=path.name), self.assertRaises(ValueError):
                auth.verify_pair(f.args, **self.select)
            path.write_bytes(original)
        f.sign("qleisli-v034-acquisition")
        with self.assertRaisesRegex(ValueError, "signature"):
            auth.verify_pair(f.args, **self.select)

    def test_pair_replay_requires_the_exact_issued_record_and_public_parent(self):
        f = self.prepare(phase="pair_replay")
        for row, key, value in ((self.issued["offline"], "environment_id", self.issued["online"]["environment_id"]),
                                (self.issued["online"]["subject"], "public_id", pin(b"different public")),
                                (self.issued["offline"]["subject"], "input_id", pin(b"different snapshot"))):
            with patch.dict(row, {key: value}):
                f.policy["replay_sha256"] = f.put("issued.json", encode(self.issued))
                f.sign()
                with self.assertRaises(ValueError):
                    auth.signed_pair_inputs(f.args, **self.select)

    def test_deadlines_revocations_and_self_issuance(self):
        for phase in ("pair_initial", "installed"):
            f = self.prepare(phase=phase)
            f.now.return_value = 180
            with self.assertRaisesRegex(ValueError, "expired"):
                auth.verify_pair(f.args, **self.select)
            f.now.return_value = 137
            parent = f.snap.get("pair_id", f.snap["public_id"])
            f.rev["revoked"] = [parent]
            f.sign()
            with self.assertRaisesRegex(ValueError, "revoked"):
                auth.verify_pair(f.args, **self.select)
            f.rev["revoked"] = []
            f.snap["pair_id"] = f.snap["candidate_id"]
            f.sign()
            with self.assertRaisesRegex(ValueError, "prerequisites"):
                auth.verify_pair(f.args, **self.select)

    def test_reviewed_inputs_and_helper_cannot_cross_profiles(self):
        for phase in ("pair_initial", "installed"):
            f = self.prepare("prebuilt", TARGETS[0], phase)
            report = self.report
            for row, changes in (
                (report, dict(format="qleisli.v035-public-observation", release_authority=True, version=True,
                              route="crates_io", package="old.pkg", phase="pair_replay", installer_target=GNU,
                              installer_source_sha256=pin(b"foreign helper"))),
                (report["public"], dict(tag="v0.3.4", tag_object="1" * 40, anonymous=False, release_id=3,
                                        package=fixtures.identity("different download"))),
                (self.receipt, dict(product_version="0.3.4", version=True, source_commit="a" * 40,
                                    requirements_sha256=pin(b"different criteria"), format="old")),
                (f.snap, dict(candidate_id=pin(b"other"), public_id=pin(b"other"), product_version="0.3.4",
                              os_abi="other", compatibility_id=pin(b"changed"), support_crate=fixtures.identity("old"))),
                (f.snap["executables"], dict(kernel=fixtures.identity("old"), qleisli=fixtures.identity("old"))),
            ):
                for key, value in changes.items():
                    with self.subTest(phase=phase, key=key), patch.dict(row, {key: value}), self.assertRaises(ValueError):
                        install.trial_version(report, f.snap)
            with self.assertRaisesRegex(ValueError, "missing"):
                install.trial_version(report)
            if phase == "installed":
                f.snap["test_scope"] = dict(stage="pair")
            else:
                f.snap["test_scope"]["previous_replay_id"] = pin(b"different public receipt")
            with patch.object(install.trial, "private"), patch.object(install, "mac_install") as start:
                with self.assertRaises(ValueError):
                    install.launch(f.root, report, f.snap)
                start.assert_not_called()

    def test_uses_exact_support_archive_before_copying_the_companion(self):
        f = self.prepare()
        for name, data in ((self.report["package"], b"upstream"), (ARCHIVE, b"companion"),
                           (paired.SUPPORT, b"support"), (pair.SUPPORT, b"other")):
            f.put(name, data)
        self.report["build"] = {}
        with patch.object(paired, "install", side_effect=InterruptedError) as copy:
            with self.assertRaisesRegex(ValueError, "changed approved archive"):
                paired.run(f.root, self.report, f.snap, f.root)
            copy.assert_not_called()
            f.put(pair.SUPPORT, b"support")
            with self.assertRaises(InterruptedError):
                paired.run(f.root, self.report, f.snap, f.root)
            copy.assert_called_once()

    def test_native_doctor_check_and_receipt_bytes_on_both_routes(self):
        for route in ("crates_io", "prebuilt"):
            self.prepare(route)
            native_tests.AcquiredTrial.check_trial_bytes(self, "pair")
            for change in (dict(product_version="0.3.4"), dict(stage="installed")):
                with patch.dict(self.receipt, change), self.assertRaises(ValueError):
                    native_tests.AcquiredTrial.check_trial_bytes(self, "pair")


if __name__ == "__main__":
    unittest.main()
