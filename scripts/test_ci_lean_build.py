"""Exercise the real pinned Lake frontend in a small isolated package.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import ci_lean_build as ci
from check_lean_kernel import CHECKER_FIXTURES, METADATA, ROOT


class BuildDiagnostics(unittest.TestCase):
    def test_successful_exit_with_compiler_panic_rejects(self):
        for stdout, stderr in (("", "PANIC at compiler"), ("info: stderr: PANIC at compiler", "")):
            result = subprocess.CompletedProcess([], 0, stdout, stderr)
            with (patch.object(ci.subprocess, "run", return_value=result),
                  patch.object(ci.sys, "stdout"), patch.object(ci.sys, "stderr"),
                  self.assertRaisesRegex(ValueError, "PANIC")):
                ci.checked_build(["lake", "build"], ROOT, {})


class CheckedLakeBuild(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="checked Lake ")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.package = self.root / "lean-kernel"
        self.package.mkdir()
        (self.package / "Cli").mkdir()
        for name in METADATA:
            shutil.copyfile(ROOT / "lean-kernel" / name, self.package / name)
        self.write("QleisliKernel", "import QleisliKernel.Interference")
        self.write("QleisliKernel.Interference", "import QleisliKernel.Check")
        self.write("QleisliKernel.Check", "def check := true")
        self.write("Protocol", "import Protocol.Qirf")
        self.write("Protocol.Qirf", "import Lean.Data.Json.Parser")
        self.write("Main", "import QleisliKernel\nimport Protocol\ndef main : IO Unit := IO.println check")
        self.write("Audit", "import Main\nimport QleisliKernel\nimport QleisliKernel.Tests.Probe")
        self.write("Tests", "import QleisliKernel\nimport QleisliKernel.Tests.Probe")
        lines = ["import QleisliKernel.Check"]
        for index, relative in enumerate(CHECKER_FIXTURES):
            target = self.root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(f"fixture {index}")
            lines.append(f'def fixture{index} := include_str "../../../{relative}"')
        self.write("QleisliKernel.Tests.Probe", "\n".join(lines))
        self.report = {}

    def write(self, name, text):
        path = self.package / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text + "\n")

    def test_native_frontend_and_stock_lake_match(self):
        self.write("QleisliKernel.Check", "def check := true\n#check check\n#print axioms check")
        reference = self.root / "ordinary"
        shutil.copytree(self.package, reference)
        # Keep the fixture paths identical in both temporary packages.
        ci.build(self.root, True, self.report, jobs=2)
        subprocess.run(["lake", "build"], cwd=reference, check=True)
        left = self.package / ".lake/build"
        right = reference / ".lake/build"
        self.assertEqual(self.report["status"], "passed")
        self.assertEqual(len(self.report["phases"]), 1)
        calls = self.report["phases"][0]["calls"]
        self.assertEqual(calls, {name: "passed" for name in self.report["modules"]})
        self.assertEqual(len(calls), 7)
        self.assertEqual(set(self.report["commands"]), calls.keys() | {"Tests"})
        self.assertEqual(len(self.report["native"]["objects"]), 6)
        trace = "lib/lean/QleisliKernel/Check.trace"
        messages = json.loads((right / trace).read_bytes())["log"][1:]
        self.assertEqual([m["level"] for m in messages], ["info", "info"])
        self.assertEqual(json.loads((left / trace).read_bytes())["log"][1:], messages)
        for suffix in (".olean", ".ilean", ".c", ".c.o.export", "qleisli-kernel"):
            paths = {p.relative_to(right) for p in right.rglob("*" + suffix)}
            self.assertTrue(paths, suffix)
            self.assertEqual(paths, {p.relative_to(left) for p in left.rglob("*" + suffix)})
            for path in paths:
                self.assertEqual(ci.digest(left / path), ci.digest(right / path), str(path))
        self.assertEqual(subprocess.check_output([left / "bin/qleisli-kernel"]), b"true\n")
        with self.assertRaisesRegex(ValueError, "empty build directory"):
            ci.build(self.root, True, {})

    def test_bootstrap_is_audited_once_and_isolated(self):
        harness = self.root / "experimental/family-induction/run.sh"
        harness.parent.mkdir(parents=True)
        harness.write_text("""set -eu
test "$1" = --proofs
test "$LEAN_NUM_THREADS" = 1
test -f "$2/QleisliKernel/Interference.olean"
test -f "$2/Protocol/Qirf.olean"
test ! -f "$2/Main.olean"
test ! "$2/Protocol/Qirf.olean" -ef .lake/build/lib/lean/Protocol/Qirf.olean
""")
        verify = ci.verify_phase

        def check_receipts(package, receipts, expected, report):
            verify(package, receipts, expected, report)
            receipt = receipts / "Protocol.Qirf"
            hidden = receipts.parent / "missing"
            receipt.rename(hidden)
            with self.assertRaisesRegex(ValueError, "missing or unexpected"):
                verify(package, receipts, expected, report)
            hidden.rename(receipt)
            args = receipt / "args"
            original = args.read_bytes()
            library = package / ".lake/build/lib/lean"

            def rejected(argv, reason):
                result = subprocess.run([receipts.parent / "source-audit", *argv],
                                        cwd=package, env={**os.environ, "LEAN_PATH": str(library)},
                                        capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stderr)

            rejected(json.loads(original), b"duplicate audited Lake frontend invocation")
            if len(report["phases"]) == 1:
                dependent = json.loads((receipts / "QleisliKernel.Interference/args").read_bytes())
                setup = Path(dependent[-2])
                saved = setup.read_bytes()
                data = json.loads(saved)
                dependency = "QleisliKernel.Check"
                self.assertEqual(set(data["importArts"]), {dependency})
                for imports, reason in [
                    ({}, b"incomplete import artifacts"),
                    ({dependency: [["stale.olean"]]}, b"unexpected import artifact"),
                    ({**data["importArts"], "Other": [["extra.olean"]]}, b"unexpected import artifact"),
                ]:
                    setup.write_text(json.dumps({**data, "importArts": imports}))
                    rejected(dependent, reason)
                setup.write_bytes(saved)
                ok = receipts / dependency / "ok"
                ok.rename(hidden)
                rejected(dependent, b"missing audited dependency")
                hidden.rename(ok)
            args.write_text(json.dumps([*json.loads(original), "--unreviewed"]))
            with self.assertRaisesRegex(ValueError, "unexpected Lake command"):
                verify(package, receipts, expected, report)
            args.write_bytes(original)
            compiled = library / "Protocol/Qirf.olean"
            previous = compiled.read_bytes()
            compiled.write_bytes(previous + b"changed")
            with self.assertRaisesRegex(ValueError, "bootstrap result changed"):
                verify(package, receipts, expected, report)
            compiled.write_bytes(previous)

        with patch.object(ci, "verify_phase", side_effect=check_receipts):
            ci.build(self.root, False, self.report, jobs=2)
        early, rest = self.report["phases"]
        self.assertEqual((early["role"], rest["role"]), ("bootstrap", "library"))
        for phase in (early, rest):
            self.assertEqual(phase["expected"], sorted(phase["calls"]))
        self.assertEqual({early["status"], rest["status"]}, {"passed"})
        self.assertEqual(set(early["calls"]), {*ci.BOOTSTRAP, "QleisliKernel.Check"})
        self.assertEqual(len(rest["calls"]), 4)
        self.assertFalse(early["calls"].keys() & rest["calls"].keys())
        self.assertEqual(self.report["family_status"], 0)
        self.assertEqual(set(self.report["commands"]), early["calls"].keys() | rest["calls"].keys())

    def test_native_job_refuses_an_unreviewed_command_in_tests(self):
        self.write("Tests", "import QleisliKernel\nimport QleisliKernel.Tests.Probe\n"
                   '#eval IO.FS.writeFile "unexpected-marker" "ran"')
        with self.assertRaisesRegex(ValueError, "Tests: unreviewed syntax kind Lean.Parser.Command.eval"):
            ci.build(self.root, True, self.report, jobs=2)
        self.assertNotEqual(self.report.get("status"), "passed")
        self.assertFalse(list(self.root.rglob("unexpected-marker")))

    def test_rejected_bootstrap_never_runs_or_starts_dependent_jobs(self):
        self.write("QleisliKernel.Check", '#eval IO.FS.writeFile "unexpected-marker" "ran"')
        with patch.object(ci, "run_family") as family:
            with self.assertRaises(subprocess.CalledProcessError):
                ci.build(self.root, False, self.report, jobs=2)
            family.assert_not_called()
        self.assertFalse(list(self.root.rglob("unexpected-marker")))
        self.assertFalse(list(self.root.rglob("Check.olean")))
        self.assertEqual(len(self.report["phases"]), 1)
        phase = self.report["phases"][0]
        self.assertEqual(phase["status"], "failed")
        self.assertEqual(phase["calls"]["QleisliKernel.Check"], "failed")
        self.assertEqual(phase["calls"]["QleisliKernel.Interference"], "not-run")


if __name__ == "__main__":
    unittest.main()
