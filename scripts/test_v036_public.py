"""Exercise public v0.3.6 trial selection, downloads, observed passes and offline review.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_ratification_packet import ROOT
from native_companion import GNU, TARGETS, encode, identity, pin
import review_v035_candidate as review
import test_v033_acquisition as records
import test_v036_candidate as candidate
import v034_clock as clock
import v034_inputs as hosted
import v034_install as install
import v034_public as downloads
from v034_transfer import digest
import v035_inputs as inputs
import v035_public_trial as workflow
import v036_candidate
import v036_public as public
from v036_public_trial import PROFILE


class Public(unittest.TestCase):
    def setUp(self):
        runner = self.runner = candidate.Candidate()
        runner.setUp()
        self.addCleanup(runner.doCleanups)
        runner.profile = PROFILE
        self.plan, self.host, self.f = runner.plan, runner.host, runner.fixture
        self.files = {name: name.encode() for name in public.NAMES - {"SHA256SUMS"}}
        self.files[public.upstream(GNU, version=PROFILE.version)] = b"upstream"
        self.files["SHA256SUMS"] = "".join(
            f"{digest(data)}  {name}\n" for name, data in sorted(self.files.items())).encode()
        assets = {n: dict(id=i, **identity(data)) for i, (n, data) in enumerate(self.files.items(), 1)}
        self.release = dict(id=99, tag_object="4" * 40, assets=assets)
        self.latest = dict(id=499686403, tag_name="v0.3.5", html_url=downloads.ORIGIN + "/releases/tag/v0.3.5",
                           draft=False, prerelease=False, immutable=True)
        self.metadata = dict(id=99, tag_name="v0.3.6", html_url=downloads.ORIGIN + "/releases/tag/v0.3.6",
                             draft=False, prerelease=False, immutable=True, published_at="2027-01-01T23:54:45Z",
                             assets=[dict(name=n, id=a["id"], size=a["bytes"], digest=a["sha256"], state="uploaded",
                                          browser_download_url=public.DOWNLOAD + n) for n, a in assets.items()])
        self.plan.update(format="qleisli.v036-public-plan", phase="public_initial", release=self.release)
        self.f.advance("public", "candidate")
        selected = digest(encode(public.selection(self.plan, GNU, self.f.snap)))
        self.assertNotIn(selected, public.SELECTIONS.values())
        self.enterContext(patch.dict(public.SELECTIONS, {GNU: selected}))
        self.enterContext(patch.object(public, "INVENTORY", digest(encode(public.inventory(assets)))))
        with self.assertRaisesRegex(ValueError, "release or asset IDs"):
            public.decision(self.release)
        self.enterContext(patch.object(public, "RELEASE_SHA256", digest(encode(self.release))))
        self.enterContext(patch.object(public, "SOURCE", self.plan["source"]))
        self.enterContext(patch.object(public, "git", side_effect=self.checkout))
        self.verify = self.enterContext(patch.object(public.tags, "verify", return_value=self.release["tag_object"]))
        self.fetch = self.enterContext(patch.object(public, "anonymous", side_effect=self.remote))
        root = public.trust_root(self.release, GNU, self.host["authority_sha256"])
        for obj in (self.f.policy, self.f.snap["test_scope"]):
            obj.update(trust_root_id=pin(encode(root)), time_source_id=clock.source_id("public"))
        self.sign()

    def checkout(self, *args):
        if args == ("remote", "get-url", "origin"):
            return (downloads.ORIGIN + ".git\n").encode()
        self.assertEqual(args, ("show", public.CRITERIA + ":release/v0.3.6-signer.txt"))
        return (ROOT / "release/v0.3.6-signer.txt").read_bytes()

    def remote(self, url, limit):
        if url == downloads.API + "latest":
            return encode(self.latest)
        if url == public.RELEASE:
            return encode(self.metadata)
        self.assertTrue(url.startswith(public.DOWNLOAD))
        name = url.removeprefix(public.DOWNLOAD)
        self.assertEqual(limit, self.release["assets"][name]["bytes"])
        return self.files[name]

    def sign(self):
        f = self.f
        f.sign()
        files = {name: f.root / name for name in hosted.PUBLIC | {"previous-replay.json"}}
        files.update({"authority.pub": f.args.key, "policy.sig": f.args.signature})
        if "replay_sha256" in f.policy:
            files["issued.json"] = f.root / "issued.json"
        self.host.update(policy_sha256=f.args.policy_sha256,
                         documents={n: base64.b64encode(path.read_bytes()).decode() for n, path in files.items()})

    def dispatch(self, **options):
        raw = encode(self.plan)
        return inputs.dispatch(raw, digest(raw), self.plan["controller"], **options)

    def test_reject_other_profiles_reroutes_and_missing_passes(self):
        _, rows = self.dispatch(published=True, profile=PROFILE)
        self.assertEqual([x["mode"] for x in rows], ["online", "fresh_offline"])
        for profile in (PROFILE, inputs.V035, v036_candidate.PROFILE):
            for published in (False, True):
                if profile is PROFILE and published:
                    continue
                with self.assertRaises(ValueError):
                    self.dispatch(profile=profile, published=published)
        for changes in (dict(modes=["online"]), dict(modes=["replay"]), dict(transfer_sha256="0" * 64),
                        dict(receipts={}), dict(envelope={}), dict(signed_controller="0" * 40)):
            with patch.dict(self.host, changes), self.assertRaises(ValueError):
                self.dispatch(published=True, profile=PROFILE)
        for field in ("id", "tag_object"):
            with patch.dict(self.release, {field: "7" * 40}), self.assertRaises(ValueError):
                self.dispatch(published=True, profile=PROFILE)
        with patch.dict(self.release["assets"]["INSTALL.md"], id=100), self.assertRaises(ValueError):
            self.dispatch(published=True, profile=PROFILE)
        for k in ("platform_sha256", "build_sha256"):
            with patch.dict(self.host, {k: pin(b"different")}), self.assertRaisesRegex(ValueError, "candidate"):
                inputs.documents(self.plan, GNU, published=True, profile=PROFILE)
        for key in ("trust_root_id", "previous_replay_id", "time_source_id"):
            with patch.dict(self.f.snap["test_scope"], {key: pin(b"other")}):
                self.sign()
                with self.assertRaises(ValueError):
                    inputs.documents(self.plan, GNU, published=True, profile=PROFILE)

    def test_seven_file_audit_and_independent_native_downloads(self):
        raw = encode(self.release)
        selection = self.f.root / "selection.json"
        selection.write_bytes(raw)
        with patch.dict(os.environ, {}, clear=True):
            with patch.dict(os.environ, GH_TOKEN="unexpected"), self.assertRaisesRegex(ValueError, "credentials"):
                public.check_local(selection)
            result = public.check_local(selection)
        self.assertEqual(result["release"], self.release)
        self.assertEqual({c.args[0] for c in self.fetch.call_args_list}, public.URLS)
        self.assertEqual(self.fetch.call_count, 9)
        self.verify.assert_called_once_with("v0.3.6", self.plan["source"], ssh_key=None, openpgp_fingerprint=None,
                                            remote_object=self.release["tag_object"], criteria_commit=public.CRITERIA,
                                            approval_commit=public.APPROVAL)
        audit = public.audit(self.plan, "a" * 64, 11)
        for t in TARGETS:
            with self.subTest(t=t), tempfile.TemporaryDirectory() as td:
                w = Path(td)
                with self.assertRaisesRegex(ValueError, "seven-file"):
                    public.acquire(self.plan, t, w, "a" * 64, 12, digest(audit))
                self.fetch.reset_mock()
                public.acquire(self.plan, t, w, "a" * 64, 11, digest(audit))
                n = public.upstream(t, version=PROFILE.version)
                self.assertEqual([c.args[0] for c in self.fetch.call_args_list],
                                 [downloads.API + "latest", public.RELEASE, public.DOWNLOAD + "SHA256SUMS", public.DOWNLOAD + n])
                self.assertEqual(public.observation(self.plan, t, w, "a" * 64, 11)["package"], self.release["assets"][n])
                (w / n).write_bytes(b"different")
                with self.assertRaises(ValueError):
                    public.observation(self.plan, t, w, "a" * 64, 11)
        for obj, changes in ((self.latest, dict(tag_name="v0.3.6")), (self.latest, dict(id=12)),
                             (self.metadata, dict(immutable=False)), (self.metadata, dict(id=100)),
                             (self.metadata["assets"][0], dict(browser_download_url=downloads.DOWNLOAD))):
            with patch.dict(obj, changes), self.assertRaises(ValueError):
                public.verify_all(self.release, self.plan["source"])
        for name in self.files:
            with patch.dict(self.files, {name: b"different"}), self.assertRaises(ValueError):
                public.verify_all(self.release, self.plan["source"])

    def test_protected_selection_precedes_separate_anonymous_download(self):
        plan, rows = self.dispatch(published=True, profile=PROFILE)
        scope = dict(companion=dict(tree=plan["companion_tree"]), source_audit=dict(std_content_id=pin(b"stdlib")),
                     distribution=dict(signer_record=dict(commit=public.CRITERIA, sha256=public.SIGNER,
                                                          path="release/v0.3.6-signer.txt")))
        head = dict(ref="refs/heads/main", object=dict(type="commit", sha=plan["controller"]))

        def execute(action):
            return workflow.execute(action, plan, rows, digest(encode(plan)), 11, profile=PROFILE)

        with (patch.object(PROFILE.measurement, "review", return_value=scope),
              patch.object(hosted, "api", return_value=head),
              patch.object(inputs, "job", return_value=(GNU, "online", self.f.root)),
              patch.object(inputs, "installer", side_effect=AssertionError("unexpected transfer")),
              patch.object(hosted, "fetch_support") as support,
              patch.dict(os.environ, RUNNER_TEMP=str(self.f.root), AUTHORITY_SHA256=pin(b"other"))):
            self.assertEqual(json.loads(execute("plan")["matrix"]), dict(include=rows))
            with patch.dict(head["object"], sha="1" * 40), self.assertRaisesRegex(ValueError, "main changed"):
                execute("plan")
            with patch.dict(scope["distribution"], signer_record={}), self.assertRaisesRegex(ValueError, "signer"):
                execute("plan")
            with self.assertRaisesRegex(ValueError, "independent environment pin"):
                execute("fetch")
            support.assert_not_called()
            self.fetch.assert_not_called()
            receipt = execute("audit")
            with patch.dict(os.environ, AUTHORITY_SHA256=self.host["authority_sha256"], AUDIT_SHA256=receipt["audit_sha256"]):
                execute("fetch")
                support.assert_called_once()
                execute("download")
            self.assertEqual((self.f.root / public.upstream(GNU, version=PROFILE.version)).read_bytes(), b"upstream")

    def review(self, replay):
        args = self.runner.review_fixture(published=True)
        self.fetch.reset_mock()
        files = review.prepare(args, published=True, profile=PROFILE)
        self.fetch.assert_not_called()
        self.assertIsNone(self.verify.call_args.kwargs["remote_object"])
        self.assertEqual(files["previous-replay.json"], (self.f.root / "previous-replay.json").read_bytes())
        self.assertEqual(len(files), 9 if replay else 11)
        control = json.loads(files["review.json"])
        self.assertEqual(control["stage"], "public")
        self.assertEqual(control["review"]["kind"], "replay" if replay else "draft")
        for _, path, _ in args.observation:
            report = json.loads(path.read_bytes())
            self.assertEqual(install.trial_version(report, self.f.snap), "0.3.6")
            for change in (dict(mode="online" if replay else "replay"), dict(phase="initial"),
                           dict(format="qleisli.v036-candidate-observation"), dict(target="not-this-host")):
                with self.assertRaises(ValueError):
                    install.trial_version(report | change, self.f.snap)
        with patch.dict(vars(args), run_id=31), self.assertRaisesRegex(ValueError, "seven-file"):
            review.prepare(args, published=True, profile=PROFILE)
        mode, path, _ = args.observation[0]
        report = json.loads(path.read_bytes())
        report["public"]["audit_sha256"] = "0" * 64
        path.write_bytes(encode(report))
        args.observation[0] = (mode, path, digest(path.read_bytes()))
        with self.assertRaisesRegex(ValueError, "public package"):
            review.prepare(args, published=True, profile=PROFILE)

    def test_initial(self):
        self.review(False)

    def test_replay(self):
        f = self.f
        record = dict(schema=1, issued_at=130, online=f.receipt("public", "online", 119, f.snap["candidate_id"]),
                      offline=f.receipt("public", "fresh_offline", 124, f.snap["candidate_id"]))
        f.policy["replay_sha256"] = f.put("issued.json", records.encode(record))
        self.plan.update(phase="public_replay", challenge="3" * 32)
        self.host.update(modes=["replay"])
        self.sign()
        self.review(True)


class ProtectedWorkflow(unittest.TestCase):
    def test_versioned_public_workflow_preserves_the_reviewed_isolation(self):
        folder = ROOT / ".github/workflows"
        text = (folder / "v036-public-qualification.yml").read_text()
        previous = (folder / "v035-public-qualification.yml").read_text()
        self.assertEqual(text, previous.replace("v035", "v036").replace("V035", "V036").replace("v0.3.5", "v0.3.6"))
        for action in ("audit", "download", "run"):
            for name in ("QLEISLI_V036_TRANSFER_KEY", "GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL"):
                with patch.dict(os.environ, {name: "unexpected"}), self.assertRaisesRegex(ValueError, "unexpected"):
                    workflow.main(action, profile=PROFILE)
        for wrong in ("v035-public", "v036-candidate"):
            other = f"{hosted.REPO}/.github/workflows/{wrong}-qualification.yml@refs/heads/main"
            with patch.dict(os.environ, GITHUB_WORKFLOW_REF=other), self.assertRaisesRegex(ValueError, "controller"):
                workflow.main("plan", profile=PROFILE)


if __name__ == "__main__":
    unittest.main()
