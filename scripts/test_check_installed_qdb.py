"""Refuse unreviewed QDB package subjects before counting a result."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_installed_qdb as check


def ordinary():
    subject = dict(
        artifact_sha256="5ecea3f00eeb9a03ef7180496a0306e98a21cb0b569c8a3270616e0af0008067",
        coefficient_paradigm="R_3", compiler_release="0.3.6", edition="2026", entry="main::hh",
        instance_sha256="4db468f5b3522825d18e1eebda40f3d1ca1a59ff135be931810329e1ba7a0c6e",
        native_request_sha256="7d9564d0ea37749deec186ce0d07c0881002cd71153e3ced55ddc446e015d5f4",
        source_sha256="3423cf25aacd3f7181b40da826717cef787ca270452aa659e7a205fe0b5baae3",
        stdlib_sha256="a5353fc982ec401d50d8a596e3fa7b09fe51d05474bb6e23b5ae503d0a5abe04")
    goal = dict(subject=subject, assumptions=[], axis_order="low_first", binding="qdb.hierarchy.v1",
                claim="I", matrix_product=["H", "H"], nodes=4, phase="exact", width=1)
    return dict(status="inconclusive", obligation=goal, obligation_sha256=check.GOALS["0.3.6"])


class InstalledQdb(unittest.TestCase):
    def test_wrong_version_or_rehashed_substitution(self):
        check.validate_goal(ordinary(), "0.3.6")
        with self.assertRaisesRegex(ValueError, "identity"):
            check.validate_goal(ordinary(), "0.3.5")
        for key, value in (("assumptions", ["P"]), ("phase", "projective"), ("claim", "X"),
                           ("matrix_product", ["X", "X"]), ("width", True), ("entry", "main::h"),
                           ("artifact_sha256", "a"*64), ("source_sha256", "b"*64),
                           ("instance_sha256", "c"*64), ("native_request_sha256", "d"*64),
                           ("stdlib_sha256", "e"*64), ("coefficient_paradigm", "R_4")):
            with self.subTest(key=key):
                row = ordinary()
                goal = row["obligation"]
                (goal if key in goal else goal["subject"])[key] = value
                canonical = json.dumps(goal, sort_keys=True, separators=(",", ":")) + "\n"
                row["obligation_sha256"] = sha256(canonical.encode()).hexdigest()
                with self.assertRaisesRegex(ValueError, "identity"):
                    check.validate_goal(row, "0.3.6")

    def test_unavailable_requires_no_search_or_reported_provider(self):
        row = dict(ordinary(), mode="live", reason="environment_unavailable", worker_sha256=check.WORKER_SHA256,
                   stats=dict(candidates=0, work=0, applications=0, lemmas=0, reuse=0))
        check.unavailable(row, ordinary(), "live")
        for override in (dict(mode="direct"), dict(status="proved"), dict(api={}), dict(proposal={}),
                         dict(worker_sha256="a"*64), dict(stats=dict(row["stats"], work=False)),
                         dict(obligation=dict(row["obligation"], width=True)),
                         dict(evidence={}), dict(witness={}), dict(environment={}), dict(obligation={}),
                         dict(obligation_sha256="b"*64), dict(stats=dict(row["stats"], candidates=1))):
            with self.subTest(override=override), self.assertRaisesRegex(ValueError, "before search"):
                check.unavailable(dict(row, **override), ordinary(), "live")
        changed = deepcopy(row)
        changed["obligation"]["assumptions"].append("P")
        with self.assertRaisesRegex(ValueError, "before search"):
            check.unavailable(changed, ordinary(), "live")

    def test_never_launch_unpinned_binary_or_link(self):
        with TemporaryDirectory() as tmp, patch.object(check.subprocess, "run", side_effect=AssertionError):
            root = Path(tmp).resolve()
            (root/"bin").mkdir()
            cli, kernel = [root/"bin"/name for name in ("qleisli", "qleisli-kernel")]
            for path in (cli, kernel):
                path.write_bytes(path.name.encode())
                path.chmod(0o700)
            a, b = map(check.sha, (cli, kernel))
            self.assertEqual(check.verify_pair(root, a, b), [cli, kernel])
            for left, right in ((a, "changed"), (b, a), ("", b), ("0"*64, b)):
                with self.assertRaisesRegex(ValueError, "package member"):
                    check.check(root, "0.3.6", left, right)
            kernel.unlink()
            kernel.symlink_to(cli)
            with self.assertRaisesRegex(ValueError, "package member"):
                check.check(root, "0.3.6", a, a)

    def test_ambiguous_response(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            json.loads('{"result":{"status":"proved","status":"inconclusive"}}',
                       object_pairs_hook=check.unique_object)


if __name__ == "__main__":
    unittest.main()
