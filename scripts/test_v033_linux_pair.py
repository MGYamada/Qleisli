"""Isolated checks of the GNU trial controller, using no product install or release key.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from copy import deepcopy
from pathlib import Path
import tempfile
import time
import unittest

import rehearse_v033_linux_pair as flow
import v033_pair_fixture as fx
from v033_pair_fixture import enc, sha


class Fixture(unittest.TestCase):
    def setUp(self):
        self.info = fx.context("d" * 40, "101")
        self.obj = fx.seed(self.info)
        self.raw = enc(self.obj)
        self.pin = sha(self.raw)

    def test_exact(self):
        self.assertEqual(self.obj, fx.verify_seed(self.raw, self.pin, self.info))
        self.assertNotIn(b"PRIVATE KEY", self.raw)
        self.assertFalse(self.obj["release_authority"])
        self.assertTrue(self.obj["public"].startswith("ssh-ed25519 "))
        self.assertEqual(set(self.obj["snapshot"]["executables"]), fx.acq.EXECUTABLES)
        self.assertEqual(fx.acq.lineage(self.obj["policy"], self.obj["snapshot"], Path.cwd()),
                         [self.obj["snapshot"]["test_scope"][k] for k in fx.acq.BUILDS])

    def test_runner_and_revocations(self):
        for data, pin, info in [(self.raw, sha(b"x"), self.info), (self.raw, self.pin, fx.context("e" * 40, "101")),
                                (self.raw, self.pin, fx.context("d" * 40, "102"))]:
            with self.assertRaises(ValueError):
                fx.verify_seed(data, pin, info)
        for k in ("snapshot", "revocations", "policy"):
            altered = deepcopy(self.obj)
            altered[k]["route"] = "prebuilt"
            raw = enc(altered)
            with self.assertRaises(ValueError):
                fx.verify_seed(raw, sha(raw), self.info)

    def test_refuse_changed_signer_and_contents(self):
        other = fx.seed(self.info)
        for key in ("signature", "public"):
            value = enc(self.obj | {key: other[key]})
            with self.assertRaises(ValueError):
                fx.verify_seed(value, sha(value), self.info)
        for name in fx.INPUTS["executables"]:
            changed = deepcopy(self.obj)
            changed["snapshot"]["executables"][name]["bytes"] += 1
            raw = enc(changed)
            with self.assertRaises(ValueError):
                fx.verify_seed(raw, sha(raw), self.info)

    def test_expired_fresh_signature(self):
        for start in [int(time.time()) - fx.LIMIT, int(time.time()) + 3600]:
            sn, rev = fx.inputs(self.info, start)
            raw = enc(dict(**self.info, snapshot=sn, revocations=rev, **fx.disposable(sn, rev)))
            with self.assertRaises(ValueError):
                fx.verify_seed(raw, sha(raw), self.info)

    def test_isolated_replay(self):
        snap, rev = self.obj["snapshot"], self.obj["revocations"]
        fixture = fx.disposable(snap, rev, b"fixture only")
        self.assertEqual(fixture["policy"]["replay_sha256"], sha(b"fixture only"))
        self.assertNotEqual(fixture["public"], self.obj["public"])
        self.assertNotIn("replay_sha256", self.obj["policy"])
        with self.assertRaises(ValueError):
            fx.acq.verify_statement(fx.acq.NAMESPACE, fixture["public"].encode(), fixture["signature"].encode(),
                                    fx.acq.statement(enc(self.obj["policy"]), enc(snap), enc(rev)))

    def test_archive_and_images(self):
        with self.assertRaises(ValueError):
            flow.original_zip(b"unreviewed")
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp).resolve() / "file"
            exe.write_bytes(b"\x7fELFfake test")
            exe.chmod(0o755)
            self.assertEqual(flow.image_id(exe), flow.measure.identity(exe.read_bytes()))
            alias = exe.with_name("other")
            alias.symlink_to(exe)
            with self.assertRaises(ValueError):
                flow.image_id(alias)
            exe.chmod(0o644)
            with self.assertRaises(ValueError):
                flow.image_id(exe)

    def test_receipt_references(self):
        snap, rev = self.obj["snapshot"], self.obj["revocations"]
        for case in flow.CASES:
            env_id = sha(enc([case]))
            t = snap["issued_at"]
            control = dict(environment_id=env_id, acquired_at=t)
            control["pass"] = dict(kind=case)
            run = case
            if case == "replay":
                control["pass"]["issued_sha256"] = sha(b"fixture")
                run = {"replay": sha(b"fixture")}
            receipt = dict(environment_id=env_id, acquired_at=t, verified_at=t, run=run,
                           subject=dict(input_id=sha(enc(snap))), revocations_sha256=sha(enc(rev)),
                           doctor_sha256=sha(b"doctor"), check_sha256=sha(b"check"))
            row = dict(context=self.info, authority=False, case=case, control=control,
                       preparation_sha256=fx.PREPARATION, offline_before_unpack=case != "online",
                       network=dict(interfaces=["lo"] if case != "online" else ["eth0", "lo"]),
                       strings=dict(doctor="doctor", check="check", receipt=enc(receipt).decode()),
                       observation=dict(receipt_sha256=sha(enc(receipt)), control_sha256=sha(enc(control)),
                                        trial_only=True, release_authority=False))
            self.assertEqual(flow.evidence(case, row, snap, rev, self.info)["environment_id"], env_id)
            for change in ("receipt", "check", "doctor"):
                altered = deepcopy(row)
                altered["strings"][change] += " "
                with self.assertRaises(ValueError):
                    flow.evidence(case, altered, snap, rev, self.info)
            for change in (dict(offline_before_unpack=case == "online"), dict(authority=True)):
                with self.assertRaises(ValueError):
                    flow.evidence(case, row | change, snap, rev, self.info)


if __name__ == "__main__":
    unittest.main()
