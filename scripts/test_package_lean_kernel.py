#!/usr/bin/env python3
"""Fail-closed lane selection for fresh native bundles (Issue #223).
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import contextlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
from package_lean_kernel import (
    CHECKER_FIXTURES, NATIVE_BUILD_SUPPORT, POLICY, ROOT, kernel_line_counts, library_builds, main, parse_args, validate,
)


class NativeBundleLanes(unittest.TestCase):
    @staticmethod
    def review():
        return {"imports": {"Protocol.Core": []}, "toolchain": "/checked"}

    def test_kernel_line_counts_use_the_two_source_trees(self):
        with tempfile.TemporaryDirectory() as temporary:
            package = Path(temporary)
            semantics = package / "QleisliKernel" / "Semantics"
            semantics.mkdir(parents=True)
            (semantics / "Reference.lean").write_text("-- reference\n\n")
            (semantics.parent / "Checker.lean").write_text("-- checker\n")
            (semantics / "notes.md").write_text("-- prose\n")
            (package / "Main.lean").write_text("-- entry point\n")
            self.assertEqual(kernel_line_counts(package), {
                "kernel_lines": 3, "reference_semantics_lines": 2,
            })

    def run_validation(self, lane, results=None):
        with (patch("package_lean_kernel.audit", return_value=self.review()) as audit,
              patch("package_lean_kernel.verify_inputs") as verify,
              patch("package_lean_kernel.subprocess.run", side_effect=results,
                    return_value=subprocess.CompletedProcess([], 0, "checked", "")) as run):
            with contextlib.redirect_stdout(io.StringIO()):
                logs, prefix = validate(Path("fresh-package"), lane)
        self.assertEqual(prefix, Path(self.review()["toolchain"]))
        audit.assert_called_once_with(Path("."), original=ROOT)
        self.assertEqual(verify.call_count, 2)
        for call in verify.call_args_list:
            self.assertEqual(call.args, (Path("."), self.review()))
        for call in run.call_args_list:
            self.assertEqual(call.kwargs["env"]["LEAN_SYSROOT"], "/checked")
        return logs, run.call_args_list

    def test_routine_and_model_also_require_fresh_replay_of_both_roots(self):
        for lane in ("tests", "model"):
            with self.subTest(lane=lane):
                logs, calls = self.run_validation(lane)
                self.assertEqual([row["command"] for row in logs], [
                    ["lake", "build", "+Protocol.Core"],
                    ["lake", "build", "QleisliKernel"],
                    ["lake", "build", "qleisli-kernel"],
                    ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
                    ["lake", "env", "leanchecker", "--fresh", "QleisliKernel"],
                    ["lake", "env", "leanchecker", "--fresh", "Main"],
                ])
                for call in calls:
                    self.assertEqual(call.kwargs["cwd"], Path("fresh-package"))
                    self.assertEqual(call.kwargs["timeout"], 600)
                self.assertTrue(all(row["exit_code"] == 0 and row["seconds"] >= 0 for row in logs))

    def test_full_keeps_independent_replay_of_both_roots(self):
        logs, _ = self.run_validation("full")
        self.assertEqual([row["command"] for row in logs], [
            ["lake", "build", "+Protocol.Core"],
            ["lake", "build", "QleisliKernel"],
            ["lake", "build", "qleisli-kernel"],
            ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
            ["lake", "env", "leanchecker", "--fresh", "QleisliKernel"],
            ["lake", "env", "leanchecker", "--fresh", "Main"],
        ])

    def test_unspecified_lane_is_full_and_unknown_lane_never_falls_back(self):
        self.assertEqual(parse_args(["--output", "new-bundle"]).validation, "full")
        for lane in ("tests", "model", "full"):
            self.assertEqual(parse_args(["--output", "new-bundle", "--validation", lane]).validation, lane)
        for lane in ("", "unknown", "FULL"):
            with self.subTest(lane=lane), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    parse_args(["--output", "new-bundle", "--validation", lane])
                with patch("package_lean_kernel.subprocess.run") as run:
                    with self.assertRaisesRegex(ValueError, "unknown validation lane"):
                        validate(Path("unused"), lane)
                    run.assert_not_called()

    def test_zero_exit_compiler_panic_blocks_packaging(self):
        for stdout, stderr in (("", "PANIC at compiler"), ("info: stderr: PANIC at compiler", "")):
            result = subprocess.CompletedProcess([], 0, stdout, stderr)
            with self.assertRaisesRegex(RuntimeError, "PANIC"):
                self.run_validation("full", [result])

    def test_failed_build_audit_or_replay_never_produces_success(self):
        passed = subprocess.CompletedProcess([], 0, "checked", "")
        failed = subprocess.CompletedProcess([], 1, "", "deliberate rejection")
        for lane in ("tests", "model", "full"):
            for stage in range(6):
                with self.subTest(lane=lane, stage=stage):
                    with (patch("package_lean_kernel.audit", return_value=self.review()),
                          patch("package_lean_kernel.verify_inputs"),
                          patch("package_lean_kernel.subprocess.run", side_effect=[passed] * stage + [failed]) as run):
                        with contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(RuntimeError, "deliberate rejection"):
                            validate(Path("unused"), lane)
                        self.assertEqual(run.call_count, stage + 1)
        for error in (FileNotFoundError("lake"), subprocess.TimeoutExpired("lake", 600)):
            with (patch("package_lean_kernel.audit", return_value=self.review()),
                  patch("package_lean_kernel.subprocess.run", side_effect=error)):
                with self.assertRaises(type(error)):
                    validate(Path("unused"), "tests")

    def test_structural_audit_failure_prevents_every_build(self):
        for lane in ("tests", "model", "full"):
            with self.subTest(lane=lane), patch("package_lean_kernel.audit", side_effect=ValueError("rejected")), \
                    patch("package_lean_kernel.subprocess.run") as run:
                with self.assertRaisesRegex(ValueError, "rejected"):
                    validate(Path("unused"), lane)
                run.assert_not_called()

    def test_cold_batches_cover_every_module_with_dependencies_first(self):
        # A checked graph whose lexical order is opposite to dependency order.
        graph = {f"QleisliKernel.Module{i:03}": [f"QleisliKernel.Module{i + 1:03}"] if i < 129 else ["Init"]
                 for i in range(130)}
        graph.update(QleisliKernel=["QleisliKernel.Module000"], Audit=["QleisliKernel", "Main"],
                     Main=["QleisliKernel"], Tests=["QleisliKernel"])
        commands = library_builds(graph)
        self.assertTrue(all(command[:2] == ["lake", "build"] for command in commands))
        self.assertEqual([len(command) - 2 for command in commands], [64, 64, 3])
        actual = [name for command in commands for name in command[2:]]
        self.assertEqual(actual, [f"+QleisliKernel.Module{index:03}" for index in reversed(range(130))] + ["+QleisliKernel"])

    def test_cyclic_imports_fail_before_any_build(self):
        report = self.review()
        report["imports"] = {"Protocol": ["Protocol.Foo"], "Protocol.Foo": ["Protocol"]}
        with patch("package_lean_kernel.audit", return_value=report), patch("package_lean_kernel.subprocess.run") as run:
            with self.assertRaises(ValueError):
                validate(Path("unused"), "full")
            run.assert_not_called()

    def test_package_binds_the_policy_and_every_explicit_fixture(self):
        self.assertTrue(set(CHECKER_FIXTURES) <= NATIVE_BUILD_SUPPORT)
        self.assertTrue(set(POLICY) <= NATIVE_BUILD_SUPPORT)

    def test_relocated_build_stages_each_external_fixture_and_binds_its_bytes(self):
        for fixture in CHECKER_FIXTURES:
            with self.subTest(fixture=fixture):
                self.check_relocated_fixture(fixture)

    def check_relocated_fixture(self, fixture):
        source = ROOT / fixture
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "source"
            for name in NATIVE_BUILD_SUPPORT:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((ROOT / name).read_bytes())
            module = root / "lean-kernel/QleisliKernel/Tests/SourceRuntimeComputed.lean"
            module.parent.mkdir(parents=True)
            module.write_text(f'def fixture : String := include_str "../../../{fixture}"\n')

            def inspect(package, _lane):
                relocated = package / "QleisliKernel/Tests" / "../../../" / fixture
                self.assertEqual(relocated.read_bytes(), source.read_bytes())
                relocated.write_bytes(b"changed during validation")
                return [], Path("/lean")

            bundle = Path(temporary) / "bundle"
            with (
                patch("package_lean_kernel.ROOT", root),
                patch("package_lean_kernel.source_paths"),
                patch("package_lean_kernel.validate", side_effect=inspect),
                self.assertRaisesRegex(ValueError, f"source changed during packaging: {re.escape(fixture)}"),
            ):
                main(["--output", str(bundle)])
            self.assertFalse(bundle.exists())

    def test_local_bundle_keeps_full_replay_and_relocation_tests(self):
        local = (ROOT / 'scripts/validate_local.sh').read_text()
        bundle = local.split('bundle() {')[1].split('\n}')[0]
        commands = ['package_lean_kernel.py --validation full', 'test_native_verification.py',
                    'test_source_kernel.py', 'test_interop_native.py', 'archive_lean_kernel.py']
        positions = [bundle.index(command) for command in commands]
        self.assertEqual(positions, sorted(positions))
        self.assertIn('QLEISLI_KERNEL="$kernel"', bundle)
        shared = (ROOT / '.github/actions/native-bundle-smoke/action.yml').read_text()
        self.assertIn('BUNDLE_KERNEL: ${{ runner.temp }}/qleisli-native-bundle/bin/qleisli-kernel', shared)
        self.assertIn('RECORD_PATH: ${{ inputs.record }}', shared)
        self.assertIn('python3 scripts/test_native_verification.py --kernel "$BUNDLE_KERNEL" --record "$RECORD_PATH"', shared)
        self.assertIn('QLEISLI_KERNEL="$BUNDLE_KERNEL" python3 scripts/test_source_kernel.py', shared)


if __name__ == "__main__":
    unittest.main()
