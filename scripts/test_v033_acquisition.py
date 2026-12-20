"""Exercise acquisition with synthetic archives, times and ephemeral test keys.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify_v033_acquisition as acq
import verify_v034_acquisition as v034
from verify_v032_acquisition import NAMESPACE as OLD_NAMESPACE, digest


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def identity(name):
    return dict(sha256=digest(name.encode()), bytes=len(name))


class Acquisition(unittest.TestCase):
    verifier = acq

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.now = self.enterContext(patch.object(acq.time, "time", return_value=137))
        self.signer = root / "fixture"
        subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", self.signer], check=True)
        self.args = SimpleNamespace(policy=root / "policy.json", records=root, key=root / "fixture.pub",
                                    signature=root / "statement.sig", upstream=root / "upstream",
                                    companion=root / "companion", support=root / "support")
        for path in (self.args.upstream, self.args.companion, self.args.support):
            path.write_bytes(path.name.encode())
        host = dict(route="candidate", target=acq.GNU, companion_target=acq.GNU)
        scope = dict(stage="candidate", trust_root_id=digest(b"root"), time_source_id=digest(b"time"),
                     upstream_build_id=digest(b"upstream build"), companion_build_id=digest(b"companion build"),
                     max_offline_seconds=15)
        self.policy = dict(**host, **scope, source_commit="a" * 40, requirements_sha256=digest(b"criteria"),
                           key_sha256=digest(self.args.key.read_bytes()), os_abi="test", clock="system_utc")
        self.rev = dict(schema=1, **host, issued_at=101, expires_at=180, revoked=[])
        self.compat = dict(format="qlirgo.pair-compatibility", schema=2, qleisli_version=self.verifier.VERSION, qlirgo_version=self.verifier.VERSION,
                           profile="finite-v0", edition="2026", qrate_schema=2, std_content_id=digest(b"stdlib"),
                           support_crate_sha256=digest(b"support"),
                           native=dict(request="QLR1", response="qleisli.native-result 4"),
                           rinfty=dict(format="rinfty-sparse-v1", read=["word_u64", "wide_gmp"], write="wide_gmp",
                                       max_wire_bytes=262144, max_terms=4096, max_exponent=1000000),
                           runtime=dict(finite_matrix=dict(format="qleisli.finite-matrix", domain="rinfty-dyadic",
                                                           read=[2], write=2, max_dimension=256),
                                        gmp="static", tooling_requires_gmp=False))
        self.snap = dict(schema=2, **host, issued_at=100, expires_at=200, product_version=self.verifier.VERSION, os_abi="test",
                         test_scope=scope, profile="finite-v0", edition="2026", qrate_schema=2,
                         std_content_id=digest(b"stdlib"), upstream_asset=identity("upstream"),
                         companion_asset=identity("companion"), support_crate=identity("support"),
                         compatibility_id=digest(encode(self.compat)),
                         executables={k: identity("qleisli-kernel" if k == "kernel" else k) for k in acq.EXECUTABLES})

    def put(self, name, data):
        (self.root / name).write_bytes(data)
        return digest(data)

    def sign(self, namespace=None):
        if namespace is None:
            namespace = self.verifier.NAMESPACE
        self.snap["compatibility_id"] = self.put("compatibility.json", encode(self.compat))
        snapshot, revocations = encode(self.snap), encode(self.rev)
        self.policy["snapshot_sha256"] = self.put("snapshot.json", snapshot)
        self.policy["revocations_sha256"] = self.put("revocations.json", revocations)
        policy = encode(self.policy)
        self.args.policy_sha256 = self.put("policy.json", policy)
        signed = subprocess.run(["/usr/bin/ssh-keygen", "-Y", "sign", "-f", self.signer, "-n", namespace],
                                input=self.verifier.statement(policy, snapshot, revocations), capture_output=True, check=True)
        self.args.signature.write_bytes(signed.stdout)

    def verify(self):
        self.sign()
        return self.verifier.verify(self.args)

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            self.verify()

    def receipt(self, stage, run, time, candidate=None):
        upstream, companion = self.verifier.trial_subject(self.snap)
        subject = dict(stage=stage, input_id=digest(encode(self.snap)), upstream_id=upstream, companion_id=companion,
                       candidate_id=candidate, public_id=None)
        return dict(schema=1, subject=subject, run=run, environment_id=digest(encode(run)), acquired_at=time - 1,
                    revocations_as_of=101, revocations_sha256=digest(encode(self.rev)), verified_at=time,
                    qrate_input_id=digest(b"first qrate"), doctor_sha256=digest(b"doctor"), check_sha256=digest(b"check"))

    def advance(self, stage, route):
        prior = self.policy["stage"]
        record = digest(prior.encode())
        receipt = self.receipt(prior, dict(replay=record), self.snap["issued_at"] + 5, self.snap.get("candidate_id"))
        receipt["subject"] = {k: v for k, v in receipt["subject"].items() if v is not None}
        scope = self.snap["test_scope"]
        scope["previous_replay_id"] = self.put("previous-replay.json", encode(receipt))
        self.snap[prior + "_id"] = record
        self.snap["issued_at"] += 10
        self.policy["stage"] = scope["stage"] = stage
        self.route(route, acq.GNU, acq.GNU)

    def route(self, route, upstream, companion):
        for obj in (self.policy, self.snap, self.rev):
            obj.update(route=route, target=upstream, companion_target=companion)

    def test_candidate_matches_qlirgo_vector(self):
        # qlirgo #281's review_pair_trial sample with the v0.3.3 support pair.
        result = self.verify()
        self.assertEqual(result["snapshot_sha256"],
                         "sha256:cbfd8b06fcb2250ee659c2f92df6e01a68cd6cc828bcadaa3ca4b93f2f4ce8e7")
        self.assertEqual(self.verifier.trial_subject(self.snap), (
            "sha256:68fa5466ad8150c1b38467d9310c8b1813c9327092025c48e574e441b9b979d3",
            "sha256:220f43e104d190c4c72ccdc0739154c01cffdc79ce1bce6b322ba23cbcd3bea4"))
        self.assertEqual((result["stage"], result["acquired_at"], result["expires_at"]), ("candidate", 137, 180))
        self.assertNotIn("candidate_id", result)

    def test_public_then_pair_then_install(self):
        self.advance("public", "candidate")
        self.assertEqual(self.verify()["stage"], "public")
        self.advance("pair", "crates_io")
        self.snap["executables"]["qlirgo"] = identity("registry")
        self.assertEqual(self.verify()["stage"], "pair")
        self.snap["pair_id"] = digest(b"pair")
        self.reject("self-issued")
        self.policy["stage"] = "installed"
        for item in acq.BUILDS:
            del self.policy[item]
        self.snap["schema"] = 1
        self.reject("trial cannot")
        del self.snap["test_scope"]
        self.assertEqual(self.verify()["stage"], "installed")
        self.rev["revoked"] = [self.snap["pair_id"]]
        self.reject("revoked")

    def test_replay_after_separate_issuance(self):
        online = self.receipt("candidate", "online", 110)
        offline = self.receipt("candidate", "fresh_offline", 120)
        record = dict(schema=1, issued_at=130, online=online, offline=offline)
        self.policy["replay_sha256"] = self.put("issued.json", encode(record))
        self.assertEqual(self.verify()["replay_sha256"], digest(encode(record)))
        self.rev["revoked"] = [digest(encode(record))]
        self.rev["issued_at"] += 1
        self.reject("revoked")
        self.rev["revoked"] = []
        offline["environment_id"] = online["environment_id"]
        self.reject_if_reissued(record, "inconsistent")
        record["online"]["subject"]["input_id"] = digest(b"other")
        self.reject_if_reissued(record, "does not cover")
        self.put("issued.json", b"changed")
        self.reject("different issued")

    def reject_if_reissued(self, record, reason):
        self.policy["replay_sha256"] = self.put("issued.json", encode(record))
        self.reject(reason)

    def test_target_matrix(self):
        for mac in ("aarch64-apple-darwin", "x86_64-apple-darwin"):
            self.route("candidate", mac, mac)
            self.assertEqual(self.verify()["target"], mac)
        self.route("candidate", mac, "aarch64-apple-darwin")
        self.reject("unsupported package")
        self.route("candidate", acq.GNU, acq.GNU)
        self.advance("public", "candidate")
        self.advance("pair", "prebuilt")
        self.reject("unsupported package")
        self.route("prebuilt", acq.GNU, acq.MUSL)
        self.assertEqual(self.verify()["companion_target"], acq.MUSL)

    def test_prior_receipt_and_inventory(self):
        self.advance("public", "candidate")
        original = deepcopy(self.snap)
        self.snap["executables"]["qlifmt"] = identity("other")
        self.reject("wrong replay")
        self.snap = original
        self.snap["test_scope"]["previous_replay_id"] = digest(b"unrelated")
        self.reject("wrong prior")
        self.snap["test_scope"]["previous_replay_id"] = self.put("previous-replay.json", b"{}")
        self.reject("trial receipt")

    def test_public_replay_still_needs_the_candidate(self):
        self.advance("public", "candidate")
        self.advance("pair", "crates_io")
        receipt = json.loads((self.root / "previous-replay.json").read_bytes())
        del receipt["subject"]["candidate_id"]
        self.snap["test_scope"]["previous_replay_id"] = self.put("previous-replay.json", encode(receipt))
        self.reject("wrong replay lineage")

    def test_prerequisites_and_scope(self):
        for name in acq.IDENTITIES:
            self.snap[name] = digest(name.encode())
            self.reject("self-issued")
            del self.snap[name]
        scope = self.snap["test_scope"]
        scope["previous_replay_id"] = digest(b"other")
        self.reject("trial scope")
        del scope["previous_replay_id"]
        for name in acq.BUILDS:
            with patch.dict(scope, {name: digest(b"different")}):
                self.reject("unreviewed")
        with patch.dict(scope, max_offline_seconds=True):
            self.reject("unreviewed")
        self.snap["test_scope"] = None
        self.reject("trial scope")

    def test_policy_and_signature_are_independent(self):
        self.sign(OLD_NAMESPACE)
        with self.assertRaisesRegex(ValueError, "signature"):
            self.verifier.verify(self.args)
        self.sign()
        self.args.policy_sha256 = digest(b"different")
        with self.assertRaisesRegex(ValueError, "untrusted acquisition policy"):
            self.verifier.verify(self.args)
        for path in (self.args.key, self.root / "snapshot.json", self.root / "revocations.json",
                     self.root / "compatibility.json", self.args.signature):
            saved = path.read_bytes()
            self.sign()
            path.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                self.verifier.verify(self.args)
            path.write_bytes(saved)

    def test_policy_restrictions(self):
        for key, value in (("clock", "test"), ("source_commit", "main"), ("max_offline_seconds", True),
                           ("requirements_sha256", ""), ("route", "crates_io"), ("os_abi", "other"),
                           ("stage", "any"), ("unexpected", 1), ("key_sha256", digest(b"other"))):
            with self.subTest(key=key), patch.dict(self.policy, {key: value}), self.assertRaises(ValueError):
                self.verify()

    def test_incompatible_release(self):
        for key, value in (("schema", 1), ("product_version", "0.3.2"), ("upstream_gmp", {}),
                           ("edition", "2027"), ("qrate_schema", 2.0), ("profile", "other")):
            with patch.dict(self.snap, {key: value}), self.assertRaises(ValueError):
                self.verify()
        for field, key, value in (
            (self.compat, "schema", 1), (self.compat, "qlirgo_version", "0.3.2"),
            (self.compat["native"], "request", "other"), (self.compat["runtime"], "gmp", "bundled"),
            (self.compat["runtime"], "tooling_requires_gmp", 0), (self.compat["rinfty"], "read", ["word_u64"]),
            (self.compat["runtime"]["finite_matrix"], "read", [1, 2]),
            (self.compat["runtime"]["finite_matrix"], "write", 2.0)):
            with patch.dict(field, {key: value}):
                self.reject(f"unsupported v{self.verifier.VERSION}")

    def test_stale_revoked_and_expired_during_read(self):
        self.rev["issued_at"] = 138
        self.reject("expired")
        self.rev["issued_at"] = 101
        ids = [self.snap[name]["sha256"] for name in acq.ARCHIVES]
        ids.extend(v["sha256"] for v in self.snap["executables"].values())
        ids.extend(self.policy[k] for k in acq.BUILDS | {"requirements_sha256", "key_sha256"})
        ids.extend([self.snap["compatibility_id"], self.snap["std_content_id"], digest(encode(self.snap))])
        for item in ids:
            self.rev["revoked"] = [item]
            self.reject("revoked")
        self.rev["revoked"] = []
        for end in (136, 180):
            self.now.side_effect = [137, end]
            self.reject("during acquisition")

    def test_archive_and_file_types(self):
        for path in (self.args.upstream, self.args.companion, self.args.support):
            original = path.read_bytes()
            path.write_bytes(b"X" * len(original))
            self.reject("archive digest")
            path.write_bytes(original)
        for size in (True, 0, 1.0, (256 << 20) + 1):
            self.snap["executables"]["kernel"]["bytes"] = size
            self.reject("file size")


class Acquisition034(Acquisition):
    verifier = v034

    def test_candidate_matches_qlirgo_vector(self):
        # Generated independently with qlirgo 0.3.4's Rust review_pair_trial fixture.
        result = self.verify()
        self.assertEqual(result["format"], "qleisli.v034-acquisition-input")
        self.assertEqual(result["product_version"], "0.3.4")
        self.assertEqual(result["snapshot_sha256"],
                         "sha256:dea67f6c009bf81c4cc35273c406c27292cf1b477272c8b46065aa3430bbf235")
        self.assertEqual(self.verifier.trial_subject(self.snap), (
            "sha256:073e7453c7c44b3b886e26287ca917cd04fca2e88cb6a1b66e1ac90deb1b6a25",
            "sha256:7251ff5239e45881217262a9260c2d702f8321b5f80fc5cb5ed714820ac1ff77"))
        self.assertEqual((result["stage"], result["acquired_at"], result["expires_at"]), ("candidate", 137, 180))
        self.assertNotIn("candidate_id", result)

    def test_previous_namespace_cannot_authorize_the_new_release(self):
        self.sign(acq.NAMESPACE)
        with self.assertRaises(ValueError):
            self.verifier.verify(self.args)
        self.sign()
        with self.assertRaises(ValueError):
            acq.verify(self.args)


if __name__ == "__main__":
    unittest.main()
