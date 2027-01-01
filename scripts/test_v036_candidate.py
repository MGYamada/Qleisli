#!/usr/bin/env python3
"""Check candidate qualification with disposable acquisition records and no production access.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
import unittest
from unittest.mock import patch

from check_ratification_packet import ROOT
from native_companion import GNU, TARGETS, encode, pin
import review_v035_candidate as review
import test_v035_candidate as trials
import test_v035_hosts as hosts
import v034_inputs as hosted
import v034_install as install
import v034_native as native
from v034_transfer import digest
import v035_candidate as candidate
import v035_inputs as inputs
import v035_transfer as transfer
import v036_candidate as current
import verify_v036_acquisition as verifier


class Candidate(trials.TrialFixture, unittest.TestCase):
    profile = current.PROFILE
    verifier = verifier

    def dispatch(self, **changes):
        raw = encode(self.plan | changes)
        return inputs.dispatch(raw, digest(raw), self.plan["controller"], profile=self.profile)

    def test_candidate_only_from_the_current_workflow(self):
        plan, rows = self.dispatch()
        self.assertEqual([x["mode"] for x in rows], ["online", "fresh_offline"])
        with self.assertRaises(ValueError):
            trials.dispatch(plan)
        for bad in (dict(format="qleisli.v035-candidate-plan"), dict(format="qleisli.v036-native-plan"),
                    dict(phase="public_initial"), dict(phase="installed"), dict(phase="replay"),
                    dict(controller="0" * 40), dict(hosts={}), dict(release={})):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.dispatch(**bad)
        for modes in (["online"], ["fresh_offline"], ["replay"], ["fresh_offline", "online"]):
            with patch.dict(self.host, modes=modes), self.assertRaises(ValueError):
                self.dispatch()
        with self.assertRaises(ValueError):
            inputs.dispatch(encode(plan), digest(encode(plan)), plan["controller"], profile=self.profile, published=True)
        with patch.dict(os.environ, GITHUB_WORKFLOW_REF="other"), self.assertRaises(ValueError):
            current.main("plan")
        main = dict(ref="refs/heads/main", object=dict(sha=plan["controller"], type="commit"))
        with (patch.object(hosted, "api", return_value=main), patch.object(candidate, "main") as run,
              patch.dict(os.environ, GITHUB_WORKFLOW_REF=current.WORKFLOW, GITHUB_SHA=plan["controller"])):
            current.main("plan")
            run.assert_called_once_with("plan", profile=self.profile)
            with patch.dict(main["object"], sha="1" * 40), self.assertRaises(ValueError):
                current.main("fetch")

    def test_authenticate_a_distinct_namespace_and_one_day(self):
        self.assertEqual(self.acquired["format"], "qleisli.v036-acquisition-input")
        self.assertEqual(self.acquired["max_offline_seconds"], 86_400)
        self.assertEqual(verifier.NAMESPACE, "qleisli-v036-acquisition")
        f = self.fixture
        f.sign("qleisli-v035-acquisition")
        with self.assertRaisesRegex(ValueError, "signature verification"):
            verifier.verify(f.args)
        with patch.dict(f.policy, max_offline_seconds=86_401):
            f.reject("offline lifetime")
        for record in (f.snap, f.rev):
            with patch.dict(record, expires_at=record["issued_at"] + 86_401):
                f.reject("record validity")
        with patch.object(f.now, "return_value", f.rev["expires_at"]):
            f.reject("expired record")

    def test_selected_inventories_and_measurements(self):
        plan, rows = self.dispatch()
        self.assertEqual(self.build["remap_root"], "/qleisli-v036")
        self.assertEqual(set(self.profile.selections), set(TARGETS))
        self.assertEqual(len(set(self.profile.selections.values())), 3)
        self.assertTrue(set(self.profile.selections.values()).isdisjoint(inputs.SELECTIONS.values()))
        with self.assertRaises(ValueError):
            inputs.documents(plan, GNU, profile=self.profile)
        scope = dict(companion=dict(tree=plan["companion_tree"]), source_audit=dict(std_content_id=pin(b"stdlib")))
        with (patch.dict(self.profile.selections, {GNU: self.expected}),
              patch.object(self.profile.measurement, "review", return_value=scope),
              patch.object(inputs, "job", return_value=(GNU, "online", self.root)),
              patch.object(hosted, "fetch_support") as fetch, patch.dict(os.environ, AUTHORITY_SHA256=pin(b"other"))):
            result = inputs.prepare("plan", plan, rows, profile=self.profile)
            self.assertEqual(json.loads(result["matrix"]), dict(include=rows))
            with self.assertRaisesRegex(ValueError, "independent environment pin"):
                inputs.prepare("fetch", plan, rows, profile=self.profile)
            fetch.assert_not_called()
            for item, key in ((plan["hosts"][GNU], "build_sha256"), (plan["hosts"][GNU], "platform_sha256"),
                              (plan["support"], "zip_sha256"), (self.fixture.snap, "upstream_asset"),
                              (self.fixture.snap["executables"], "qleisli"), (self.fixture.snap["executables"], "kernel")):
                with self.subTest(field=key), patch.dict(item, {key: "changed"}), self.assertRaises(ValueError):
                    inputs.check_selection(plan, GNU, self.fixture.snap, profile=self.profile)

    def test_check_pass_and_snapshot_before_installation(self):
        for replay in (False, True):
            if replay:
                self.select(replay=True)
            for mode in self.host["modes"]:
                report = candidate.context(self.plan, "a" * 64, GNU, mode, 9, profile=self.profile)
                report["acquisition"] = self.acquired
                snap = self.fixture.snap
                self.assertEqual(install.trial_version(report, snap), "0.3.6")
                for change in (dict(mode="online" if replay else "replay"), dict(target="x86_64-apple-darwin"),
                               dict(phase="initial" if replay else "replay")):
                    with self.subTest(mode=mode, change=change), self.assertRaises(ValueError):
                        install.trial_version(report | change, snap)
                for change in (dict(product_version="0.3.5"), dict(route="crates_io"),
                               dict(companion_target="x86_64-unknown-linux-musl"), dict(test_scope=dict(stage="pair"))):
                    with self.subTest(mode=mode, change=change), self.assertRaises(ValueError):
                        install.trial_version(report, snap | change)

    def test_linux_requires_original_artifact_and_signed_inventory(self):
        name = native.upstream(GNU, version="0.3.6")
        item = hosts.artifact(5) | dict(package=dict(name=name, sha256=digest(b"upstream"), size=8))
        scope = dict(distribution=dict(unsigned_rehearsals={GNU: item}))
        def fetch():
            return inputs.installer(self.plan, scope, GNU, self.root, self.fixture.snap, profile=self.profile)
        with patch.object(hosted, "download", return_value=b"changed"), self.assertRaises(ValueError):
            fetch()
        with patch.object(hosted, "download", return_value=b"upstream") as archive:
            self.assertEqual(fetch(), {})
            self.assertEqual(archive.call_args.args[-1], "output/" + name)
        self.assertEqual((self.root / name).read_bytes(), b"upstream")

    def test_versioned_mac_receipt_and_transfer(self):
        target = "x86_64-apple-darwin"
        recipient = digest(b"verification")
        record = dict(format="qleisli.v036-verification-transfer", version=1, source_commit=self.plan["source"],
                      target=target, filename=native.upstream(target, version="0.3.6"), recipient_der_sha256=recipient,
                      archive=dict(size=8, sha256=digest(b"upstream")), retention_sha256=digest(b"owner"),
                      cms_sha256=digest(b"encrypted"))
        host = dict(self.host, signed_controller="a" * 40, apple_team="T" * 10, transfer_sha256=digest(encode(record)),
                    envelope=hosts.artifact(7), receipts=dict(hosts.artifact(7), artifact_id=20))
        self.plan["hosts"] = {target: host}
        self.dispatch()
        with patch.dict(host["receipts"], attempt=2), self.assertRaises(ValueError):
            self.dispatch()
        def fetch(item):
            raw = encode(item)
            with (patch.dict(host, transfer_sha256=digest(raw)), patch.object(hosted, "git"),
                  patch.object(hosted, "download", side_effect=[raw, b"encrypted"]) as download,
                  patch.dict(os.environ, VERIFICATION_DER_BASE64="public")):
                inputs.installer(self.plan, {}, target, self.root, self.fixture.snap, profile=self.profile)
                return download.call_args.args[-2:]
        with patch.object(transfer, "certificate") as cert:
            for bad in (dict(format="qleisli.v035-verification-transfer"), dict(target=GNU),
                        dict(filename="wrong.pkg"), dict(retention_sha256=record["cms_sha256"])):
                with self.assertRaises(ValueError):
                    fetch(record | bad)
            cert.assert_not_called()
            self.assertEqual(fetch(record), (f"verification-v036-{target}-7-1", "qualification-v036.cms"))
            cert.assert_called_once_with("public", recipient, before_signing=False)
        self.assertEqual((self.root / "qualification-v036.cms").read_bytes(), b"encrypted")

    def test_profile_and_no_transfer_key_outside_the_mac_step(self):
        for key in ("GITHUB_TOKEN", "GH_TOKEN", "QLEISLI_KERNEL", "QLEISLI_V034_TRANSFER_KEY", *transfer.KEYS.values()):
            with patch.dict(os.environ, {key: "fixture"}), self.assertRaisesRegex(ValueError, "unexpected"):
                candidate.main("run", profile=self.profile)
        report = candidate.context(self.plan, "a" * 64, GNU, "online", 9, profile=self.profile)
        report["acquisition"] = self.acquired
        self.assertEqual(install.trial_version(report), "0.3.6")
        for change in (dict(release_authority=True), dict(phase="public_initial"), dict(public={}),
                       dict(format="qleisli.v035-candidate-observation"), dict(acquisition=self.acquired | {"stage": "pair"})):
            with self.assertRaises(ValueError):
                install.trial_version(report | change)
        args = self.review_fixture()
        with self.assertRaises(ValueError):
            review.prepare(args)
        with self.assertRaises(ValueError):
            review.prepare(args, profile=self.profile, published=True)


class Workflow(unittest.TestCase):
    def test_manual_first_attempt_and_version_specific_transfer(self):
        path = ROOT / ".github/workflows/v036-candidate-qualification.yml"
        workflow = path.read_text()
        self.assertIn("\non:\n  workflow_dispatch:\n", workflow)
        for required in ("github.actor_id == '26708589'", "github.run_attempt == '1'", "github.ref_protected",
                         "github.ref == 'refs/heads/main'", "github.triggering_actor == 'MGYamada'",
                         "vars.QLEISLI_V036_AUTHORITY_SHA256", "vars.QLEISLI_V036_VERIFICATION_DER_BASE64",
                         "environment: qleisli-v036-qualification", "ref: $" + "{{ needs.plan.outputs.companion }}"):
            self.assertIn(required, workflow)
        for forbidden in ("push:", "pull_request", "write", "continue-on-error", "V035_", "release:", "signing"):
            self.assertNotIn(forbidden, workflow)
        self.assertEqual(workflow.count("persist-credentials: false"), workflow.count("actions/checkout@"))
        self.assertEqual(workflow.count("secrets."), 1)
        secret, = [s for s in workflow.split("      - name: ") if "secrets." in s]
        self.assertIn("if: matrix.target != 'x86_64-unknown-linux-gnu'", secret)
        self.assertIn("secrets.QLEISLI_V036_TRANSFER_KEY", secret)
        self.assertIn("scripts/v035_transfer.py open --open-version 0.3.6", secret)
        self.assertNotIn("GH_TOKEN", workflow[workflow.index("v036_candidate.py fetch"):])
        self.assertEqual(workflow.count("actions/upload-artifact@"), 1)
        self.assertIn("path: $" + "{{ env.MEASURE }}/observation.json", workflow)
        steps = ("v036_candidate.py plan", "v036_candidate.py fetch", "v035_transfer.py open",
                 "v036_candidate.py run", "upload-artifact@")
        self.assertEqual([workflow.index(s) for s in steps], sorted(workflow.index(s) for s in steps))


if __name__ == "__main__":
    unittest.main()
