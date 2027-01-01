"""Exercise anonymous v0.3.5 downloads and public trials with disposable inputs only.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from check_ratification_packet import ROOT
import review_v035_candidate as review
import test_v033_acquisition as records
import test_v035_candidate as trials
import test_v035_hosts as hosts
import v034_clock as clock
import v034_inputs as hosted
import v034_install as install
import v034_native as native
import v034_public as old
from v034_transfer import digest
from v035_companion import GNU, TARGETS, VERSION, encode, identity, pin
import v035_inputs as inputs
import v035_public as public
import v035_public_trial as workflow
import verify_v035_acquisition as acquisition


def package(target):
    return native.upstream(target, version=VERSION)


def dispatch(plan):
    raw = encode(plan)
    return inputs.dispatch(raw, digest(raw), plan["controller"], published=True)


class ReleaseFixture(unittest.TestCase):
    def setUp(self):
        self.files = {n: n.encode() for n in public.NAMES - {"SHA256SUMS"}}
        self.files[package(GNU)] = b"upstream"
        self.files["SHA256SUMS"] = "".join(
            f"{digest(data)}  {n}\n" for n, data in sorted(self.files.items())).encode()
        assets = {n: dict(id=i, **identity(data)) for i, (n, data) in enumerate(self.files.items(), 1)}
        self.release = dict(id=99, tag_object="4" * 40, assets=assets)
        self.plan = dict(hosts.plan(), release=self.release)
        self.latest = dict(tag_name="v0.3.4", html_url=old.ORIGIN + "/releases/tag/v0.3.4",
                           draft=False, prerelease=False)
        self.metadata = dict(id=99, tag_name="v0.3.5", html_url=old.ORIGIN + "/releases/tag/v0.3.5",
                             draft=False, prerelease=False, immutable=True, published_at="2026-12-31T00:00:00Z",
                             assets=[dict(name=n, id=a["id"], size=a["bytes"], digest=a["sha256"], state="uploaded",
                                          browser_download_url=public.DOWNLOAD + n) for n, a in assets.items()])
        self.inventory = digest(encode(public.inventory(assets)))
        self.assertNotEqual(public.INVENTORY, self.inventory)
        self.enterContext(patch.object(public, "INVENTORY", self.inventory))
        self.enterContext(patch.object(public, "SOURCE", self.plan["source"]))
        self.signer = (ROOT / "release/v0.3.5-signer.txt").read_bytes()
        self.git = self.enterContext(patch.object(public, "git", side_effect=self.checkout))
        self.verify = self.enterContext(patch.object(public.tags, "verify", return_value=self.release["tag_object"]))
        self.fetch = self.enterContext(patch.object(public, "anonymous", side_effect=self.remote))

    def checkout(self, *args):
        if args == ("remote", "get-url", "origin"):
            return (old.ORIGIN + ".git\n").encode()
        self.assertEqual(args, ("show", public.CRITERIA + ":release/v0.3.5-signer.txt"))
        return self.signer

    def remote(self, url, limit):
        if url == old.API + "latest":
            return encode(self.latest)
        if url == public.RELEASE:
            return encode(self.metadata)
        self.assertTrue(url.startswith(public.DOWNLOAD))
        name = url.removeprefix(public.DOWNLOAD)
        self.assertEqual(limit, self.release["assets"][name]["bytes"])
        return self.files[name]


class Downloads(ReleaseFixture):
    def test_every_asset_then_an_independent_native_download_on_each_host(self):
        plan_sha = digest(encode(self.plan))
        audit = public.audit(self.plan, plan_sha, 80)
        self.assertEqual(set(json.loads(audit)["urls"]), set(self.files))
        self.assertFalse(json.loads(audit)["release_authority"])
        self.assertCountEqual([call.args[0] for call in self.fetch.call_args_list], list(public.URLS))
        self.verify.assert_called_once_with("v0.3.5", self.plan["source"], ssh_key=None, openpgp_fingerprint=None,
                                            remote_object=self.release["tag_object"], criteria_commit=public.CRITERIA,
                                            approval_commit=public.APPROVAL)
        for target in TARGETS:
            with self.subTest(target=target), tempfile.TemporaryDirectory() as tmp:
                directory = Path(tmp)
                with self.assertRaisesRegex(ValueError, "seven-file"):
                    public.acquire(self.plan, target, directory, plan_sha, 81, digest(audit))
                self.fetch.reset_mock()
                public.acquire(self.plan, target, directory, plan_sha, 80, digest(audit))
                self.assertEqual([c.args[0] for c in self.fetch.call_args_list],
                                 [old.API + "latest", public.RELEASE, public.DOWNLOAD + "SHA256SUMS",
                                  public.DOWNLOAD + package(target)])
                record = public.observation(self.plan, target, directory, plan_sha, 80)
                self.assertEqual(record["audit_sha256"], digest(audit))
                self.assertEqual(record["package"], self.release["assets"][package(target)])
                self.assertTrue(record["anonymous"])
                (directory / package(target)).write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "changed public download"):
                    public.observation(self.plan, target, directory, plan_sha, 80)
                (directory / "public-download.json").write_bytes(encode(dict(record, anonymous=1)))
                with self.assertRaisesRegex(ValueError, "changed public download receipt"):
                    public.observation(self.plan, target, directory, plan_sha, 80)

    def test_local_readback_checks_the_reviewed_selection_before_network_use(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {}, clear=True):
            path = Path(tmp) / "release.json"
            raw = encode(self.release)
            path.write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "different reviewed"):
                public.check_local(path, "0" * 64)
            with patch.dict(os.environ, GH_TOKEN="unexpected"), self.assertRaisesRegex(ValueError, "credentials"):
                public.check_local(path, digest(raw))
            with self.assertRaisesRegex(ValueError, "product commit"):
                public.preflight(self.release, "e" * 40)
            self.fetch.assert_not_called()
            checked = public.check_local(path, digest(raw))
            self.assertEqual(checked["release"], self.release)
            self.assertFalse(checked["release_authority"])
            self.assertCountEqual([call.args[0] for call in self.fetch.call_args_list], list(public.URLS))
            self.assertEqual(list(Path(tmp).iterdir()), [path])

    def test_reject_changed_signed_object_signer_origin_and_default(self):
        with patch.object(public.tags, "verify", return_value="7" * 40), self.assertRaisesRegex(ValueError, "object"):
            public.preflight(self.release, self.plan["source"])
        with patch.object(public, "SIGNER", "f" * 64), self.assertRaisesRegex(ValueError, "signer"):
            public.preflight(self.release, self.plan["source"])
        with patch.object(public, "git", side_effect=[self.signer, b"other\n"]), self.assertRaisesRegex(ValueError, "origin"):
            public.preflight(self.release, self.plan["source"])
        self.fetch.assert_not_called()
        with patch.dict(self.latest, tag_name=public.TAG), self.assertRaisesRegex(ValueError, "default"):
            public.preflight(self.release, self.plan["source"])

    def test_refuse_unapproved_inventories_including_consistent_replacements(self):
        for change in (dict(id=True), dict(tag_object="main"), dict(tag_key="other"), dict(assets={})):
            with self.assertRaises(ValueError):
                public.decision(self.release | change)
        assets = self.release["assets"]
        for change in (dict(id=True), dict(id=assets["SHA256SUMS"]["id"]), dict(bytes=3.0),
                       dict(sha256=pin(b"other")), dict(url=public.DOWNLOAD)):
            with patch.dict(assets["INSTALL.md"], change), self.assertRaises(ValueError):
                public.decision(self.release)
        with patch.dict(assets, extra={}), self.assertRaises(ValueError):
            public.decision(self.release)
        with patch.dict(assets["INSTALL.md"], identity(b"other")), self.assertRaisesRegex(ValueError, "D12"):
            public.decision(self.release)
        self.fetch.assert_not_called()

    def test_reject_metadata_and_byte_changes_in_every_file(self):
        for item, changes in (
            (self.metadata, [dict(immutable=False), dict(draft=True), dict(prerelease=True), dict(tag_name=old.TAG),
                             dict(id=100), dict(assets=self.metadata["assets"][:-1]), dict(published_at=None)]),
            (self.metadata["assets"][0], [dict(id=True), dict(state="new"), dict(size=True), dict(name="other"),
                                          dict(digest=pin(b"other")), dict(browser_download_url=old.DOWNLOAD)]),
        ):
            for change in changes:
                with patch.dict(item, change), self.assertRaises(ValueError):
                    public.preflight(self.release, self.plan["source"])
        for name in sorted(self.files):
            with patch.dict(self.files, {name: b"substitute"}), self.assertRaisesRegex(ValueError, "changed public"):
                public.audit(self.plan, digest(encode(self.plan)), 80)
        raw = b"\n".join(reversed(self.files["SHA256SUMS"].splitlines())) + b"\n"
        with patch.object(public, "asset", return_value=raw), self.assertRaisesRegex(ValueError, "coverage"):
            public.checksums(self.release)

    def test_only_fixed_anonymous_https_urls(self):
        with patch.dict(os.environ, GH_TOKEN="not-forwarded"), patch.object(subprocess, "check_output", return_value=b"file") as get:
            for url in public.URLS:
                self.assertEqual(anonymous(url, 4), b"file")
                args = get.call_args.args[0]
                self.assertEqual(args[0:3], ["/usr/bin/curl", "--disable", "--no-netrc"])
                self.assertEqual(args.count("=https"), 2)
                self.assertEqual(args[-1], url)
                self.assertEqual(get.call_args.kwargs["env"], {"LC_ALL": "C"})
                self.assertNotIn("not-forwarded", args)
            for url in (old.DOWNLOAD + "INSTALL.md", "https://example.org", public.DOWNLOAD + "../INSTALL.md"):
                with self.assertRaises(ValueError):
                    anonymous(url, 4)
            with self.assertRaises(ValueError):
                anonymous(public.RELEASE, 3)


# Keep the real transport's URL checks for the isolated curl test.
anonymous = public.anonymous


class PublicTrial(ReleaseFixture):
    def setUp(self):
        super().setUp()
        self.runner = trials.Candidate()
        self.runner.setUp()
        self.addCleanup(self.runner.doCleanups)
        self.host = self.runner.host
        self.plan = self.runner.plan
        self.plan.update(format="qleisli.v035-public-plan", phase="public_initial", release=self.release)
        f = self.f = self.runner.fixture
        f.advance("public", "candidate")
        selection = digest(encode(public.selection(self.plan, GNU, f.snap)))
        self.assertNotIn(selection, public.SELECTIONS.values())
        self.enterContext(patch.dict(public.SELECTIONS, {GNU: selection}))
        root = public.trust_root(self.release, GNU, self.host["authority_sha256"])
        for obj in (f.policy, f.snap["test_scope"]):
            obj.update(trust_root_id=pin(encode(root)), time_source_id=clock.source_id("public"))
        self.sign()

    def sign(self):
        f = self.f
        f.sign()
        files = {name: f.root / name for name in hosted.PUBLIC | {"previous-replay.json"}}
        files.update({"authority.pub": f.args.key, "policy.sig": f.args.signature})
        if "replay_sha256" in f.policy:
            files["issued.json"] = f.root / "issued.json"
        self.host.update(policy_sha256=f.args.policy_sha256,
                         documents={n: base64.b64encode(path.read_bytes()).decode() for n, path in files.items()})

    def replay(self):
        f = self.f
        record = dict(schema=1, issued_at=130, online=f.receipt("public", "online", 119, f.snap["candidate_id"]),
                      offline=f.receipt("public", "fresh_offline", 124, f.snap["candidate_id"]))
        f.policy["replay_sha256"] = f.put("issued.json", records.encode(record))
        self.plan.update(phase="public_replay", challenge="3" * 32)
        self.host.update(modes=["replay"])
        self.sign()

    def test_separate_entry_points_modes_and_installation_layout(self):
        self.assertEqual([r["mode"] for r in dispatch(self.plan)[1]], ["online", "fresh_offline"])
        self.assertEqual(inputs.documents(self.plan, GNU, published=True), self.f.snap)
        with self.assertRaises(ValueError):
            trials.dispatch(self.plan)
        with self.assertRaises(ValueError):
            inputs.documents(self.plan, GNU)
        with self.assertRaises(ValueError):
            acquisition.verify(self.f.args)
        for change in (dict(phase="initial"), dict(phase="public_replay"), dict(phase="pair_initial"),
                       dict(format="qleisli.v035-candidate-plan"), dict(hosts={}), dict(version=True)):
            with self.assertRaises(ValueError):
                dispatch(self.plan | change)
        for target in TARGETS:
            host = deepcopy(self.host)
            if target != GNU:
                host["apple_team"] = "ABCDEFGHIJ"
            hosted.host_inputs(target, host, self.plan["phase"])
            for field in ("envelope", "signed_controller", "receipts", "transfer_sha256"):
                with self.assertRaises(ValueError):
                    hosted.host_inputs(target, host | {field: {}}, self.plan["phase"])
        for change in (dict(modes=["online"]), dict(modes=["replay"]), dict(modes=[])):
            with patch.dict(self.host, change), self.assertRaises(ValueError):
                dispatch(self.plan)
        report = dict(format="qleisli.v035-public-observation", release_authority=False, phase="public_initial",
                      acquisition=acquisition.verify_public(self.f.args), public={})
        self.assertEqual(install.trial_version(report), VERSION)
        for change in (dict(release_authority=True), dict(phase="initial"), dict(format="qleisli.v035-candidate-observation"),
                       dict(acquisition=dict(report["acquisition"], stage="installed"))):
            with self.assertRaises(ValueError):
                install.trial_version(report | change)
        self.replay()
        self.assertEqual([r["mode"] for r in dispatch(self.plan)[1]], ["replay"])
        self.assertEqual(inputs.documents(self.plan, GNU, published=True), self.f.snap)

    def test_signed_policy_requires_the_original_lineage_public_clock_and_inventory(self):
        f = self.f
        for parent, change in (
                (self.plan, dict(companion_tree="8" * 40)), (self.host, dict(platform_sha256=pin(b"other"))),
                (self.plan["support"], dict(artifact_id=77)), (self.release, dict(id=90)),
                (self.release["assets"]["INSTALL.md"], dict(id=98)),
                (f.snap, dict(candidate_id=pin(b"other"))), (f.snap, dict(public_id=pin(b"self"))),
                (f.snap, dict(upstream_asset=identity(b"wrong"))),
                (f.snap["executables"], dict(qlidoc=identity(b"wrong"))),
                (f.snap["test_scope"], dict(previous_replay_id=pin(b"other"))),
                (f.rev, dict(issued_at=99)), (f.rev, dict(revoked=[f.snap["candidate_id"]])),
                (f.rev, dict(revoked=[f.snap["test_scope"]["previous_replay_id"]])),
                (f.rev, dict(expires_at=137))):
            with patch.dict(parent, change):
                self.sign()
                with self.assertRaises(ValueError):
                    inputs.documents(self.plan, GNU, published=True)
        for change in (dict(time_source_id=clock.TIME_SOURCE), dict(trust_root_id=pin(b"other")),
                       dict(stage="pair"), dict(stage="candidate"), dict(stage="installed")):
            with patch.dict(f.policy, change), patch.dict(f.snap["test_scope"], change):
                self.sign()
                with self.assertRaises(ValueError):
                    inputs.documents(self.plan, GNU, published=True)
        self.sign()
        self.assertEqual(inputs.documents(self.plan, GNU, published=True), f.snap)
        for name in ("previous-replay.json", "policy.sig"):
            with patch.dict(self.host["documents"], {name: "e30="}), self.assertRaises(ValueError):
                inputs.documents(self.plan, GNU, published=True)

    def test_approval_and_support_precede_uncredentialed_acquisition(self):
        plan, rows = dispatch(self.plan)
        scope = dict(companion=dict(tree=plan["companion_tree"]), source_audit=dict(std_content_id=pin(b"stdlib")),
                     distribution=dict(signer_record=dict(commit=public.CRITERIA, sha256=public.SIGNER,
                                                          path="release/v0.3.5-signer.txt")))
        head = dict(ref="refs/heads/main", object=dict(type="commit", sha=plan["controller"]))
        sha, run = digest(encode(plan)), 30

        def execute(action):
            return workflow.execute(action, plan, rows, sha, run)

        with (patch.object(inputs.V035.measurement, "review", return_value=scope), patch.object(hosted, "api", return_value=head),
              patch.object(inputs, "job", return_value=(GNU, "online", self.f.root)),
              patch.object(inputs, "installer", side_effect=AssertionError("transfer")),
              patch.object(hosted, "fetch_support") as support,
              patch.dict(os.environ, RUNNER_TEMP=str(self.f.root), AUTHORITY_SHA256=pin(b"other"))):
            self.assertEqual(json.loads(execute("plan")["matrix"]), dict(include=rows))
            with patch.dict(head["object"], sha="1" * 40), self.assertRaisesRegex(ValueError, "main changed"):
                execute("plan")
            with patch.dict(scope["distribution"], signer_record={}), self.assertRaisesRegex(ValueError, "signer"):
                execute("plan")
            with self.assertRaisesRegex(ValueError, "environment pin"):
                execute("fetch")
            support.assert_not_called()
            self.fetch.assert_not_called()
            audited = execute("audit")
            self.assertEqual(audited["audit_sha256"], digest((self.f.root / "downloads.json").read_bytes()))
            with patch.dict(os.environ, AUTHORITY_SHA256=self.host["authority_sha256"], AUDIT_SHA256=audited["audit_sha256"]):
                execute("fetch")
                support.assert_called_once()
                execute("download")
                self.assertEqual((self.f.root / package(GNU)).read_bytes(), b"upstream")

    def test_public_draft_and_independent_offline_review(self):
        args = self.runner.review_fixture(published=True)
        self.fetch.reset_mock()
        files = review.prepare(args, published=True)
        self.fetch.assert_not_called()
        self.assertIsNone(self.verify.call_args.kwargs["remote_object"])
        self.assertEqual(len(files), 11)
        self.assertEqual(files["previous-replay.json"], (self.f.root / "previous-replay.json").read_bytes())
        control = json.loads(files["review.json"])
        self.assertEqual((control["stage"], control["route"], control["review"]["kind"]), ("public", "candidate", "draft"))
        self.assertFalse(files["online-check.json"].endswith(b"\n"))
        with self.assertRaises(ValueError):
            review.prepare(args)
        with patch.dict(vars(args), downloads_sha256="1" * 64), self.assertRaisesRegex(ValueError, "seven-file"):
            review.prepare(args, published=True)
        for raw in (b"{}", encode(public.audit_record(self.plan, args.plan_sha256, args.run_id + 1))):
            args.downloads.write_bytes(raw)
            with patch.dict(vars(args), downloads_sha256=digest(raw)), self.assertRaisesRegex(ValueError, "seven-file"):
                review.prepare(args, published=True)

    def test_review_checks_download_evidence_even_when_local_report_digest_matches(self):
        args = self.runner.review_fixture(published=True)
        mode, path, _ = args.observation[0]
        report = json.loads(path.read_bytes())
        for change in (dict(audit_sha256="1" * 64), dict(url=old.DOWNLOAD), dict(anonymous=1), dict(package={})):
            with patch.dict(report["public"], change):
                raw = encode(report)
                path.write_bytes(raw)
                args.observation[0] = mode, path, digest(raw)
                with self.assertRaisesRegex(ValueError, "wrong public package"):
                    review.prepare(args, published=True)

    def test_public_replay_requires_both_the_candidate_receipt_and_the_new_issued_record(self):
        self.replay()
        args = self.runner.review_fixture(published=True)
        files = review.prepare(args, published=True)
        self.assertEqual(len(files), 9)
        self.assertEqual(json.loads(files["review.json"])["review"]["issued_sha256"], pin(files["issued.json"]))
        for name in ("previous-replay.json", "issued.json"):
            self.assertEqual(files[name], (self.f.root / name).read_bytes())
            with patch.dict(self.host["documents"], {name: "e30="}), self.assertRaises(ValueError):
                inputs.documents(self.plan, GNU, published=True)
        self.host["documents"].pop("previous-replay.json")
        with self.assertRaises(ValueError):
            dispatch(self.plan)


class Workflow(unittest.TestCase):
    def test_only_owner_on_protected_main_and_no_transfer_or_release_path(self):
        text = (ROOT / ".github/workflows/v035-public-qualification.yml").read_text()
        for field in ("\non:\n  workflow_dispatch:\n", "github.actor_id == '26708589'", "github.run_attempt == '1'",
                      "github.ref_protected", "github.ref == 'refs/heads/main'", "github.triggering_actor == 'MGYamada'",
                      "environment: qleisli-v035-qualification", "vars.QLEISLI_V035_AUTHORITY_SHA256",
                      "needs.plan.outputs.audit_sha256", "public-v035-downloads-", "public-v035-$" + "{{ matrix.target }}"):
            self.assertIn(field, text)
        for bad in ("secrets.", "TRANSFER", "VERIFICATION_DER", "push:", "pull_request", "write", "continue-on-error",
                    "v035_candidate.py", "v035_transfer.py", "release:"):
            self.assertNotIn(bad, text)
        self.assertEqual(text.count("persist-credentials: false"), text.count("actions/checkout@"))
        self.assertEqual(text.count("actions/upload-artifact@"), 2)
        self.assertEqual(text.count("github.token"), 2)
        steps = text.split("      - name: ")
        actions = []
        for step in steps:
            if "v035_public_trial.py " in step:
                action = step.split("v035_public_trial.py ")[1].split()[0]
                actions.append(action)
                self.assertEqual("GH_TOKEN" in step, action in ("plan", "fetch"))
        self.assertEqual(actions, ["plan", "audit", "fetch", "download", "run"])

    def test_credentials_refused_before_public_network_or_execution(self):
        for action in ("audit", "download", "run"):
            for name in ("QLEISLI_V035_TRANSFER_KEY", "GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL", "VERIFICATION_DER_BASE64"):
                with patch.dict(os.environ, {name: "unexpected"}), self.assertRaisesRegex(ValueError, "unexpected"):
                    workflow.main(action)


if __name__ == "__main__":
    unittest.main()
