#!/usr/bin/env python3
"""Exercise candidate selection, acquisition and independent review with disposable fixtures.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
import json
import os
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from check_ratification_packet import ROOT
import review_v035_candidate as review
import test_v033_acquisition as fixtures
import test_v034_native as prior
import test_v035_hosts as hosts
import v034_clock as clock
import v034_inputs as hosted
import v034_install as install
import v034_native as native
from v034_transfer import digest, put
import v034_trial as trial
import v035_candidate as candidate
from v035_companion import ARCHIVE, GNU, TARGETS, TOOLS, VERSION, encode, identity, pin
import v035_inputs as inputs
import v035_transfer as transfer
import verify_v034_acquisition as previous
import verify_v035_acquisition as current

tick = prior.AcquisitionClock.tick


def dispatch(plan):
    raw = encode(plan)
    return inputs.dispatch(raw, digest(raw), hosts.plan()["controller"])


def measurement(plan, profile=inputs.V035):
    locks = {k: dict(original_lock_sha256=v, linked_lock_sha256=v) for k, v in hosts.LOCKS.items()}
    command = ["cargo", "build", "--frozen", "--release"]
    graphs = {name: dict(packages=1, sha256="sha256:" + sha) for name, sha in hosts.LOCKS.items()}
    build = dict(source=plan["companion"], tree=plan["companion_tree"], upstream=plan["source"],
                 target=GNU, locks=locks, support_crate=identity(b"support"), graphs=graphs,
                 rustc=f"release: 1.99.1\nhost: {GNU}", cargo="cargo 1.99.1 (test)",
                 commands=[[*command, "--bins"], [*command, "--example", "review_pair_trial"]],
                 strip="none", remap_root=f"/qleisli-{profile.label}", executables={k: identity(k.encode()) for k in TOOLS},
                 companion_asset=identity(b"companion"), reviewer=identity(b"reviewer"))
    return build, dict(os="Ubuntu 24.04", architecture="x86_64", libc="2.39", baseline=pin(b"images"),
                       libraries=["libc"])


class TrialFixture:
    profile = inputs.V035
    verifier = current

    def setUp(self):
        fixture = self.fixture = fixtures.Acquisition()
        fixture.verifier = self.verifier
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.root = fixture.root.resolve()
        fixture.policy["time_source_id"] = fixture.snap["test_scope"]["time_source_id"] = clock.TIME_SOURCE
        if self.profile.version == "0.3.6":
            fixture.policy["max_offline_seconds"] = fixture.snap["test_scope"]["max_offline_seconds"] = 86_400
        self.plan = dict(hosts.plan(), format=f"qleisli.{self.profile.label}-candidate-plan", phase="initial", hosts={})
        self.build, self.platform = measurement(self.plan, self.profile)
        self.select()

    def select(self, replay=False):
        f = self.fixture
        if replay:
            record = dict(schema=1, issued_at=130, online=f.receipt("candidate", "online", 110),
                          offline=f.receipt("candidate", "fresh_offline", 120))
            f.policy["replay_sha256"] = f.put("issued.json", fixtures.encode(record))
            self.plan.update(phase="replay", challenge="2" * 32)
        self.acquired = f.verify()
        paths = {name: self.root / name for name in hosted.PUBLIC}
        paths.update({"authority.pub": f.args.key, "policy.sig": f.args.signature})
        if replay:
            paths["issued.json"] = self.root / "issued.json"
        self.host = self.plan["hosts"][GNU] = dict(
            authority_sha256=self.acquired["key_sha256"], policy_sha256=self.acquired["policy_sha256"],
            build_sha256=pin(encode(self.build)), platform_sha256=pin(encode(self.platform)), os_abi="test",
            modes=["replay"] if replay else ["online", "fresh_offline"],
            documents={name: base64.b64encode(p.read_bytes()).decode() for name, p in paths.items()})
        self.expected = digest(encode(inputs.selection(self.plan, GNU, f.snap)))

    def observation(self, work, report, snapshot):
        self.assertEqual(snapshot, install.snapshot_file(work, report))
        self.assertEqual(install.trial_version(report), self.profile.version)
        self.fixture.now.return_value = 140
        control = trial.trial_control(report, "/prefix", "/tools", "/project/Qlirgo.toml")
        mode, acquired = report["mode"], report["acquisition"]
        run = {"replay": acquired["replay_sha256"]} if mode == "replay" else mode
        receipt = self.fixture.receipt(acquired["stage"], run, 138, snapshot.get("candidate_id"))
        receipt["environment_id"] = control["environment_id"]
        files = {"/bin/" + k: v["sha256"] for k, v in snapshot["executables"].items()}
        path = "/prefix/bin/qleisli-kernel"
        qualification = dict(checker_path=path, checker_sha256=files["/bin/kernel"], route="candidate",
                             verification_time=138, native_requests=1, upstream_target=GNU, companion_target=GNU,
                             compatibility_sha256=snapshot["compatibility_id"], declared_rinfty_write_profile="wide_gmp",
                             components=[dict(path=k, sha256=v) for k, v in files.items()],
                             **{k: acquired[k] for k in ("snapshot_sha256", "revocations_sha256", "revocations_as_of")})
        probes = [dict(name=k, status="ready", tool=dict(executable_sha256=files["/bin/" + k]))
                  for k in ("qlilint", "qlifmt", "qlidoc")]
        probes.append(dict(name="native_checker", status="ready"))
        doctor = dict(qualification=qualification, checks=probes)
        check = dict(qualification=qualification, input_id=receipt["qrate_input_id"], source_count=1,
                     qleisli_check=dict(status="passed"), effective_std=dict(std=dict(content_id=pin(b"stdlib"))),
                     native_decisions=dict(complete=True, count=1, requests_checked=1, checker_paths=[path]))
        inner = dict(doctor=encode(doctor).decode(), check=encode(check).decode().rstrip())
        receipt.update({k + "_sha256": pin(v.encode()) for k, v in inner.items()})
        result = dict(**inner, receipt=encode(receipt).decode(), receipt_sha256=pin(encode(receipt)), trial_only=True,
                      release_authority=False, control_sha256=pin(encode(control)))
        tests = dict(wide_compatibility=True, matrices=True, checker_selection=True,
                     companion_native=True, book_qft=dict(product_version=self.profile.version))
        return dict(network="connected" if mode == "online" else "denied", selection=pin(encode(report)),
                    tests=tests, control=control, project=trial.FIRST, installed=files, result=result,
                    rejected=dict(doctor="pair_qualification", check="pair_qualification"))

    def run_fixture(self, mode, args, published):
        work = self.root / mode
        work.mkdir(mode=0o700)
        path = work / "product" / candidate.PIN
        path.parent.mkdir(parents=True)
        put(path, hosts.pairing(self.profile.version))
        put(work / self.profile.support, b"support")
        put(work / ARCHIVE, b"companion")
        if published:
            self.profile.publication.acquire(self.plan, GNU, work, args.plan_sha256, args.run_id, args.downloads_sha256)
        else:
            put(work / native.upstream(GNU, version=self.profile.version), b"upstream")
        put(work / "scope.json", encode(dict(source_audit=dict(std_content_id=pin(b"stdlib")))))
        policy, env, _ = prior.legacy_fixture(work)
        env.update(GITHUB_RUN_ID=str(args.run_id), RUST_BIN="bin", PLAN_SHA256=args.plan_sha256)
        self.fixture.now.return_value = 137
        ref = dict(start=tick(136), end=tick(137), date="Thu, 01 Jan 1970 00:02:17 GMT", age=0,
                   source_id=self.fixture.policy["time_source_id"])
        with (patch.dict(os.environ, env), patch.object(inputs, "job", return_value=(GNU, mode, work)),
              patch.object(candidate, "clean_candidate", return_value=hosts.SOURCE),
              patch.object(candidate, "build", return_value=self.build),
              patch.object(native, "platform_record", return_value=self.platform),
              patch.object(native, "load_pins", return_value=policy),
              patch.object(clock, "reference", return_value=ref), patch.object(clock, "sample", side_effect=[tick(138), tick(139)]),
              patch.object(install, "launch", side_effect=self.observation)):
            candidate.run(self.plan, published=published, profile=self.profile)
        path = work / "observation.json"
        args.observation.append((mode, path, digest(path.read_bytes())))
        return policy

    def review_fixture(self, *, published=False):
        raw = encode(self.plan)
        args = SimpleNamespace(run_id=23, plan=self.root / "plan.json", controller=self.plan["controller"],
                               plan_sha256=digest(raw), target=GNU, authority_sha256=self.host["authority_sha256"],
                               observation=[], issued_at=140 if "online" in self.host["modes"] else None)
        put(args.plan, raw)
        if published:
            args.downloads = self.root / "downloads.json"
            record = self.profile.publication.audit(self.plan, args.plan_sha256, args.run_id)
            put(args.downloads, record)
            args.downloads_sha256 = digest(record)
        else:
            self.enterContext(patch.dict(self.profile.selections, {GNU: self.expected}))
        policies = {mode: self.run_fixture(mode, args, published) for mode in self.host["modes"]}
        self.enterContext(patch.object(hosted, "git", return_value=hosts.pairing(self.profile.version)))
        def check_legacy(target, receipt, checker, sha):
            with patch.object(native, "load_pins", return_value=policies[checker.parents[2].name]):
                return check(target, receipt, checker, sha)
        check = native.legacy_identity
        self.enterContext(patch.object(native, "legacy_identity", side_effect=check_legacy))
        return args

    def test_offline_review_preserves_exact_inner_bytes_and_checks_every_pass(self):
        args = self.review_fixture()
        files = review.prepare(args, profile=self.profile)
        request = json.loads(files["review.json"])["review"]
        self.assertEqual(request["kind"], "draft")
        self.assertNotEqual(request["online"]["environment_id"], request["fresh_offline"]["environment_id"])
        self.assertFalse(files["fresh-offline-check.json"].endswith(b"\n"))
        self.assertTrue(files["online-doctor.json"].endswith(b"\n"))
        for change in (dict(run_id=24), dict(issued_at=None), dict(observation=args.observation[:1]),
                       dict(observation=args.observation * 2), dict(authority_sha256=pin(b"other"))):
            with patch.dict(vars(args), change), self.assertRaises(ValueError):
                review.prepare(args, profile=self.profile)
        mode, path, sha = args.observation[1]
        report = json.loads(path.read_bytes())
        path.write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "changed observation"):
            review.prepare(args, profile=self.profile)
        for value, change in ((report["trial"], dict(network="connected")), (report["trial"]["result"], dict(check="{}")),
                              (report, dict(release_authority=True)), (report["clock_finished"], tick(130)),
                              (report["trial"]["control"], dict(environment_id=request["online"]["environment_id"]))):
            with patch.dict(value, change), self.assertRaises(ValueError):
                path.write_bytes(encode(report))
                args.observation[1] = (mode, path, digest(path.read_bytes()))
                review.prepare(args, profile=self.profile)

    def test_replay_review_checks_third_environment_and_same_project(self):
        self.select(replay=True)
        args = self.review_fixture()
        files = review.prepare(args, profile=self.profile)
        request = json.loads(files["review.json"])["review"]
        self.assertEqual(request["kind"], "replay")
        self.assertEqual(request["issued_sha256"], pin(files["issued.json"]))
        third = json.loads(files["replay-receipt.json"])
        for change in (dict(environment_id=json.loads(files["issued.json"])["offline"]["environment_id"]),
                       dict(qrate_input_id=pin(b"other")), dict(acquired_at=129)):
            with self.assertRaises(ValueError):
                review.request(files | {"replay-receipt.json": encode(third | change)}, request, None)


class Candidate(TrialFixture, unittest.TestCase):
    def test_distinct_release_namespace_and_candidate_only(self):
        self.assertEqual(current.NAMESPACE, "qleisli-v035-acquisition")
        self.assertNotEqual(current.trial_subject(self.fixture.snap), previous.trial_subject(self.fixture.snap))
        self.fixture.sign(previous.NAMESPACE)
        with self.assertRaisesRegex(ValueError, "signature verification"):
            current.verify(self.fixture.args)
        self.fixture.route("candidate", GNU, fixtures.acq.MUSL)
        self.fixture.reject("only native")
        self.fixture.route("candidate", GNU, GNU)
        self.fixture.advance("public", "candidate")
        self.fixture.reject("only native")

    def test_only_complete_initial_or_replay_on_approved_hosts(self):
        plan, rows = dispatch(self.plan)
        self.assertEqual(rows, [dict(mode=k, runner="ubuntu-24.04", target=GNU) for k in ("online", "fresh_offline")])
        for change in (dict(phase="measure"), dict(phase="replay"), dict(phase="public_initial"), dict(release={}),
                       dict(version=True), dict(format="qleisli.v035-native-plan"), dict(controller="a" * 40),
                       dict(hosts={}), dict(hosts={"other": self.host}), dict(companion_tree="main")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                dispatch(plan | change)
        for modes in (["online"], ["fresh_offline"], ["online", "online"], ["replay"], []):
            with patch.dict(self.host, modes=modes), self.assertRaises(ValueError):
                dispatch(self.plan)
        with patch.dict(self.host["documents"], extra=""), self.assertRaises(ValueError):
            dispatch(self.plan)
        self.select(replay=True)
        self.assertEqual(dispatch(self.plan)[1], [dict(mode="replay", target=GNU, runner="ubuntu-24.04")])
        with patch.dict(inputs.SELECTIONS, {GNU: self.expected}):
            self.assertEqual(inputs.documents(self.plan, GNU), self.fixture.snap)
            self.host["documents"]["issued.json"] = base64.b64encode(b"{}").decode()
            with self.assertRaisesRegex(ValueError, "different issued"):
                inputs.documents(self.plan, GNU)

    def test_preflight_binds_environment_authority_before_artifact_access(self):
        plan, rows = dispatch(self.plan)
        scope = dict(companion=dict(tree=plan["companion_tree"]), source_audit=dict(std_content_id=pin(b"stdlib")))
        with (patch.object(inputs.V035.measurement, "review", return_value=scope), patch.object(hosted, "fetch_support") as fetch,
              patch.object(inputs, "job", return_value=(GNU, "online", self.root)),
              patch.dict(os.environ, AUTHORITY_SHA256=pin(b"unreviewed")),
              patch.dict(inputs.SELECTIONS, {GNU: self.expected})):
            self.assertEqual(json.loads(inputs.prepare("plan", plan, rows)["matrix"]), dict(include=rows))
            with self.assertRaisesRegex(ValueError, "independent environment pin"):
                inputs.prepare("fetch", plan, rows)
            fetch.assert_not_called()
            with patch.dict(scope["companion"], tree="0" * 40), self.assertRaises(ValueError):
                inputs.prepare("plan", plan, rows)
            with patch.dict(plan["hosts"][GNU], platform_sha256=pin(b"changed")), self.assertRaises(ValueError):
                inputs.prepare("plan", plan, rows)

    def test_reviewed_inventory_covers_both_tools_support_transfer_and_host(self):
        self.assertEqual(set(inputs.SELECTIONS), set(TARGETS))
        self.assertEqual(len(set(inputs.SELECTIONS.values())), 3)
        with self.assertRaises(ValueError):
            inputs.documents(self.plan, GNU)
        with patch.dict(inputs.SELECTIONS, {GNU: self.expected}):
            inputs.check_selection(self.plan, GNU, self.fixture.snap)
            for item, key in ((self.host, "build_sha256"), (self.host, "platform_sha256"),
                              (self.plan["support"], "zip_sha256"), (self.fixture.snap, "upstream_asset"),
                              (self.fixture.snap["executables"], "qleisli"), (self.fixture.snap["executables"], "kernel")):
                with patch.dict(item, {key: "changed"}), self.assertRaises(ValueError):
                    inputs.check_selection(self.plan, GNU, self.fixture.snap)
        self.fixture.rev["revoked"] = [pin(b"upstream")]
        self.fixture.reject("revoked")

    def test_isolate_credentials_and_old_profile(self):
        for secret in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL", transfer.SECRET):
            with patch.dict(os.environ, {secret: "unexpected"}), self.assertRaisesRegex(ValueError, "unexpected"):
                candidate.main("run")
        for target in TARGETS:
            self.assertIn("0.3.4", native.upstream(target))
            self.assertIn("0.3.5", native.upstream(target, version=VERSION))
        report = candidate.context(self.plan, "f" * 64, GNU, "online", 13)
        report["acquisition"] = self.acquired
        self.assertEqual(install.trial_version(report), VERSION)
        for change in (dict(release_authority=True), dict(phase="public_initial"), dict(format="other"),
                       dict(acquisition=dict(self.acquired, stage="installed"))):
            with self.assertRaises(ValueError):
                install.trial_version(report | change)

    def test_approved_gnu_package_matches_authenticated_bytes(self):
        name = native.upstream(GNU, version=VERSION)
        item = hosts.artifact(5) | dict(package=dict(name=name, sha256=digest(b"upstream"), size=8))
        scope = dict(distribution=dict(unsigned_rehearsals={GNU: item}))
        with patch.object(hosted, "download", return_value=b"wrong"), self.assertRaises(ValueError):
            inputs.installer(self.plan, scope, GNU, self.root, self.fixture.snap)
        self.assertFalse((self.root / name).exists())
        with patch.object(hosted, "download", return_value=b"upstream") as download:
            self.assertEqual(inputs.installer(self.plan, scope, GNU, self.root, self.fixture.snap), {})
        self.assertEqual(download.call_args.args[-1], "output/" + name)
        self.assertEqual((self.root / name).read_bytes(), b"upstream")

    def test_mac_receipt_recipient_and_ciphertext_before_key_step(self):
        target = TARGETS[0]
        recipient = digest(b"verification")
        record = dict(format="qleisli.v035-verification-transfer", version=1, source_commit=self.plan["source"],
                      target=target, filename=native.upstream(target, version=VERSION), recipient_der_sha256=recipient,
                      archive=dict(size=8, sha256=digest(b"upstream")), retention_sha256=digest(b"owner"),
                      cms_sha256=digest(b"encrypted"))
        host = dict(self.host, signed_controller="a" * 40, apple_team="T" * 10, transfer_sha256=digest(encode(record)),
                    envelope=hosts.artifact(7), receipts=dict(hosts.artifact(7), artifact_id=20))
        self.plan["hosts"] = {target: host}
        dispatch(self.plan)
        with patch.dict(host["receipts"], run_id=1), self.assertRaises(ValueError):
            dispatch(self.plan)
        def fetch(raw, data):
            with (patch.object(hosted, "git"), patch.object(hosted, "download", side_effect=[raw, data]),
                  patch.dict(os.environ, VERIFICATION_DER_BASE64="public")):
                return inputs.installer(self.plan, {}, target, self.root, self.fixture.snap)
        with patch.object(transfer, "certificate") as cert:
            with self.assertRaises(ValueError):
                fetch(b"{}", b"encrypted")
            for change in (dict(version=True), dict(target=GNU), dict(archive={}), dict(cms_sha256=digest(b"owner"))):
                raw = encode(record | change)
                with patch.dict(host, transfer_sha256=digest(raw)), self.assertRaises(ValueError):
                    fetch(raw, b"encrypted")
            cert.assert_not_called()
            with self.assertRaises(ValueError):
                fetch(encode(record), b"other")
            self.assertFalse((self.root / transfer.ENVELOPE).exists())
            self.assertEqual(fetch(encode(record), b"encrypted"), dict(transfer=host["transfer_sha256"], recipient=recipient))
            cert.assert_called_with("public", recipient, before_signing=False)
        self.assertEqual((self.root / transfer.ENVELOPE).read_bytes(), b"encrypted")


class Workflow(unittest.TestCase):
    def test_manual_read_only_and_single_mac_step_with_temporary_key(self):
        path = ROOT / ".github/workflows/v035-candidate-qualification.yml"
        workflow = path.read_text()
        self.assertIn("\non:\n  workflow_dispatch:\n", workflow)
        self.assertIn("environment: qleisli-v035-qualification", workflow)
        for required in ("github.actor_id == '26708589'", "github.run_attempt == '1'", "github.ref_protected",
                         "github.ref == 'refs/heads/main'", "github.triggering_actor == 'MGYamada'",
                         "vars.QLEISLI_V035_AUTHORITY_SHA256", "ref: $" + "{{ needs.plan.outputs.companion }}"):
            self.assertIn(required, workflow)
        for forbidden in ("push:", "pull_request", "write", "continue-on-error", "v034", "release:", "signing"):
            self.assertNotIn(forbidden, workflow)
        self.assertEqual(workflow.count("persist-credentials: false"), workflow.count("actions/checkout@"))
        self.assertEqual(workflow.count("secrets."), 1)
        steps = workflow.split("      - name: ")
        secret, = [s for s in steps if "secrets." in s]
        self.assertIn("if: matrix.target != 'x86_64-unknown-linux-gnu'", secret)
        self.assertIn("secrets.QLEISLI_V035_TRANSFER_KEY", secret)
        self.assertIn("scripts/v035_transfer.py open", secret)
        self.assertNotIn("GH_TOKEN", workflow[workflow.index("v035_candidate.py fetch"):])
        self.assertEqual(workflow.count("actions/upload-artifact@"), 1)
        self.assertIn("path: $" + "{{ env.MEASURE }}/observation.json", workflow)
        ordered = [workflow.index(s) for s in ("v035_candidate.py plan", "v035_candidate.py fetch",
                                               "v035_transfer.py open", "v035_candidate.py run", "upload-artifact@")]
        self.assertEqual(ordered, sorted(ordered))


if __name__ == "__main__":
    unittest.main()
