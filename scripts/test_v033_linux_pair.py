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

    def test_bound_exec_windows(self):
        exe = Path("/selected/qlirgo")
        images = fx.INPUTS["executables"]
        allowed = {str(exe.with_name(n)): images[n] for n in flow.TOOLS}
        path = "/proc/109/fd/3"
        sample = f'execve("{path}", ["{path}", "--version", "--format=json"], 0x123 /* 4 vars */) = 0'
        lines, events = flow.timed([f"100.0000{i}2 {sample}" for i in range(3)])
        self.assertEqual(flow.trace_paths(lines), ({path}, set()))
        captured = [({path: [t - 1, t + 1]}, images[n]) for (t, _, _), n in zip(events, flow.TOOLS)]
        def match(entries=events, observations=captured, active=True):
            return flow.match_sealed(entries, observations, exe, allowed, active)
        self.assertEqual(set(match()), set(flow.TOOLS))
        self.assertEqual(match([], [], False), {})
        for changed in [events[1:], events + events[:1], [events[1], events[1], events[2]],
                        [(t, p, c.replace("--version", "--help")) for t, p, c in events],
                        [(t, p.replace("109", "12"), c) for t, p, c in events],
                        [(t, p + "/../9", c) for t, p, c in events]]:
            with self.assertRaises(ValueError):
                match(changed)
        with self.assertRaises(ValueError):
            match(active=False)
        for changed in [captured[1:], captured + captured[:1], captured[:2] + captured[1:2],
                        [({path: [bounds[path][0] + 1, bounds[path][1]]}, ident) for bounds, ident in captured],
                        [({path: [bounds[path][0], bounds[path][1] - 1]}, ident) for bounds, ident in captured],
                        [(bounds, ident | {"bytes": 1}) for bounds, ident in captured]]:
            with self.assertRaises(ValueError):
                match(observations=changed)
        for bad in [sample, "100.281 " + sample, "100.0000001 " + sample]:
            with self.assertRaises(ValueError):
                flow.timed([bad])

    def test_exiting_tracee(self):
        from unittest.mock import patch
        exe = Path("/selected/qlirgo")
        proc = Path("/proc/127")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            self.assertTrue(flow.exited(p))
            for state in ["X", "Z", "S", "R", "D", "T"]:
                (p / "stat").write_text("127 (qlirgo) Z) " + state + " 123")
                self.assertEqual(flow.exited(p), state in ("X", "Z"))
        for state in ("Z", "S"):
            def denied(path):
                if path == proc / "exe":
                    return str(exe)
                self.assertEqual(path, proc / "fd/3")
                raise PermissionError()
            with patch.object(Path, "read_text", lambda p: "127" if p.name == "children" else "127 (qlirgo) " + state), \
                    patch.object(Path, "iterdir", lambda p: [p / f"{n}" for n in range(4)]), \
                    patch.object(flow.os, "readlink", denied):
                held = {}
                if state == "Z":
                    flow.sample(124, exe, held, None)
                else:
                    with self.assertRaises(PermissionError):
                        flow.sample(124, exe, held, None)
                self.assertEqual(held, {})
                with self.assertRaises(ValueError):
                    flow.match_sealed([], [], exe, {}, True)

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
