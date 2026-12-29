"""Package metadata tests and independent compiled declaration mutations.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from check_lean_kernel import (CHECKER_FIXTURES, POLICY, ROOT, TOOLCHAIN, Auditor, audit, bind_inputs,
                               layout_errors, verify_inputs)


COMPILED = "--compiled" in sys.argv
if COMPILED:
    sys.argv.remove("--compiled")

LAKEFILE = (ROOT / "lean-kernel/lakefile.toml").read_text(encoding="utf-8")


class KernelPackage(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.write("lakefile.toml", LAKEFILE)
        self.write("lake-manifest.json", (ROOT / "lean-kernel/lake-manifest.json").read_text())
        self.write("lean-toolchain", TOOLCHAIN + "\n")

    def write(self, name, content):
        path = self.root / "lean-kernel" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def errors(self):
        return layout_errors(self.root / "lean-kernel")

    def test_dependencies_and_toolchain_are_pinned(self):
        self.write("lakefile.toml", LAKEFILE + '\n[[require]]\nname = "mathlib"\n')
        self.write("lake-manifest.json", json.dumps({"packages": [{"name": "mathlib"}]}))
        self.write("lean-toolchain", "leanprover/lean4:v4.31.0\n")
        self.assertEqual(len(self.errors()), 3)

    def test_staged_audit_binds_both_trees_and_every_reference_header(self):
        self.write("Main.lean", "import QleisliKernel\n")
        staged = self.root / "staged"
        shutil.copytree(self.root / "lean-kernel", staged / "lean-kernel")
        for tree in (self.root, staged):
            for name in (*POLICY, *CHECKER_FIXTURES):
                path = tree / name
                path.parent.mkdir(parents=True, exist_ok=True)
                if name in POLICY:
                    shutil.copyfile(ROOT / name, path)
                else:
                    path.write_text(name)
        reference = self.root / "lean/Qleisli/Semantics/Reference.lean"
        reference.parent.mkdir(parents=True)
        reference.write_text("import Std\n")
        report = bind_inputs(staged, self.root)
        verify_inputs(staged, report)
        for path in [reference, *[tree / name for tree in (self.root, staged)
                                   for name in ("lean-kernel/Main.lean", *POLICY, CHECKER_FIXTURES[0])]]:
            with self.subTest(path=path):
                contents = path.read_bytes()
                path.write_bytes(contents + b"\n")
                with self.assertRaisesRegex(ValueError, "changed"):
                    verify_inputs(staged, report)
                if path != reference:
                    with patch("check_lean_kernel.Auditor") as tool:
                        with self.assertRaisesRegex(ValueError, "staged"):
                            audit(staged, original=self.root)
                        tool.assert_not_called()
                path.write_bytes(contents)
        for package in (self.root, staged):
            extra = package / "lean-kernel/Unreviewed.lean"
            extra.write_text("def extra := true\n")
            with self.assertRaisesRegex(ValueError, "staged sources differ"):
                bind_inputs(staged, self.root)
            extra.unlink()

    def test_lake_build_options_are_checked_in_each_scope(self):
        for key in ("moreLeanArgs", "moreServerArgs", "moreLinkArgs", "weakLeanArgs",
                    "moreLeanOptions", "moreLeancArgs"):
            for section in (None, "[[lean_lib]]", "[[lean_exe]]"):
                with self.subTest(key=key, section=section):
                    if section is None:
                        manifest = f"{key} = []\n" + LAKEFILE
                    else:
                        manifest = LAKEFILE.replace(section, f"{section}\n{key} = []")
                    self.write("lakefile.toml", manifest)
                    self.assertTrue(any("lakefile.toml" in error for error in self.errors()))

    def test_manifest_cannot_redirect_lake_or_change_toolchain_selection(self):
        lock = json.loads((ROOT / "lean-kernel/lake-manifest.json").read_text())
        self.write("lake-manifest.json", '{"lakeDir":"outside",' + json.dumps(lock)[1:])
        self.assertTrue(any("duplicate" in reason for reason in self.errors()))
        for change in (dict(lakeDir="outside"), dict(packagesDir="../deps"), dict(extra=True),
                       dict(fixedToolchain=True), dict(fixedToolchain=0)):
            with self.subTest(change=change):
                self.write("lake-manifest.json", json.dumps(lock | change))
                self.assertTrue(any("manifest" in reason for reason in self.errors()))

    def test_lake_build_names_roots_and_pinned_options_are_checked(self):
        for original, changed in [
            ('name = "qleisli_kernel"', 'name = "other"'),
            ('defaultTargets = ["QleisliKernel", "qleisli-kernel"]', 'defaultTargets = []'),
            ('name = "QleisliKernel"', 'name = "Other"'),
            ('roots = ["QleisliKernel", "Protocol"]', 'roots = ["Protocol"]'),
            ('globs = ["QleisliKernel.*", "Protocol.*", "Cli.+"]', 'globs = ["Protocol.*"]'),
            ('name = "qleisli-kernel"', 'name = "other"'),
            ('root = "Main"', 'root = "Tests"'),
            ('warningAsError = true', 'warningAsError = false'),
            ('autoImplicit = false', 'autoImplicit = 0'),
        ]:
            with self.subTest(changed=changed):
                self.assertIn(original, LAKEFILE)
                self.write("lakefile.toml", LAKEFILE.replace(original, changed))
                self.assertTrue(any("lakefile.toml" in error for error in self.errors()))

    def test_alternate_lakefile_is_refused(self):
        self.write("lakefile.lean", "-- The package uses TOML.\n")
        self.assertIn("executable kernel must use only lakefile.toml", self.errors())


@unittest.skipUnless(COMPILED, "pass --compiled to test actual Lean declaration metadata")
class CompiledAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run(["lake", "env", "lean", "--print-prefix"],
                                cwd=ROOT / "lean-kernel", text=True, capture_output=True, check=True)
        cls.lean = Path(result.stdout.strip()) / "bin" / "lean"
        cls.audit_source = (ROOT / "lean-kernel/Audit.lean").read_text(encoding="utf-8")
        fixture_directory = tempfile.TemporaryDirectory(prefix="qleisli-audit-fixtures-")
        cls.addClassCleanup(fixture_directory.cleanup)
        cls.fixture_root = Path(fixture_directory.name).resolve()
        cls.auditor = Auditor(ROOT, cls.fixture_root / "tool")
        imports = cls.auditor.plan(ROOT)["Audit"]
        cls.fixture_modules = sorted(name for name in imports if name == "QleisliKernel.Tests"
                                     or name.startswith("QleisliKernel.Tests."))
        for name in cls.fixture_modules:
            cls.write_fixture(cls.fixture_root, name, "Init")
            cls.compile_module(cls.fixture_root, name)

    @staticmethod
    def write_fixture(root, name, dependency):
        path = root / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"import {dependency}\nnamespace {name}\n"
                        f"def fixtureMarker := true\nend {name}\n", encoding="utf-8")

    @classmethod
    def compile_module(cls, root, name):
        relative = name.replace(".", "/")
        result = subprocess.run([cls.lean, "-o", relative + ".olean", relative + ".lean"],
                                cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                                text=True, capture_output=True)
        if result.returncode != 0:
            raise AssertionError(result.stdout + result.stderr)

    def audit(self, body, main="import QleisliKernel\ndef main : IO Unit := pure ()\n",
              *, module="QleisliKernel", transport=False, test_only=False):
        """Compile mutations without the source scanner to test metadata independently."""
        with tempfile.TemporaryDirectory(prefix="qleisli-kernel-audit-") as directory:
            root = Path(directory)
            env = dict(os.environ, LEAN_PATH=str(root))
            source = root / (module.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text("import Init\n" + body, encoding="utf-8")
            modules = [module]
            if module != "QleisliKernel":
                (root / "QleisliKernel.lean").write_text(
                    "import Init\ndef seed := true\n" if transport or test_only else f"import {module}\n",
                    encoding="utf-8")
                modules.append("QleisliKernel")
            # The audit imports reduction roots separately from runtime. Only
            # a root importing this mutation needs a new fixture build.
            for name in self.fixture_modules:
                if name == module:
                    continue
                if test_only and module.startswith(name + "."):
                    self.write_fixture(root, name, module)
                    modules.append(name)
                else:
                    relative = name.replace(".", "/") + ".olean"
                    target = root / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    os.link(self.fixture_root / relative, target)
            (root / "Main.lean").write_text(
                f"import {module}\n" + main if transport else main, encoding="utf-8")
            (root / "Audit.lean").write_text(self.audit_source, encoding="utf-8")
            for name in [*modules, "Main"]:
                self.compile_module(root, name)
            result = subprocess.run([self.lean, "Audit.lean"], cwd=root, env=env,
                                    text=True, capture_output=True)
            return result.returncode, result.stdout + result.stderr

    def test_safe_runtime_declarations_pass(self):
        code, output = self.audit("def value : Nat := 1\n")
        self.assertEqual(code, 0, output)
        self.assertIn("Audited", output)

    def test_separate_test_declarations_are_audited_by_module_ownership(self):
        module = "QleisliKernel.Tests.SourceMembers.Private"
        code, output = self.audit("namespace Outside\ndef value : Nat := 1\nend Outside\n",
                                  module=module, test_only=True)
        self.assertEqual(code, 0, output)
        for body, expected in [
                ("private unsafe def value : Nat := 1\n", "unsafe project"),
                ("private partial def loop (n : Nat) : Nat := loop (n + 1)\n", "partial project"),
                ("axiom forged : False\n", "project axiom")]:
            with self.subTest(expected=expected):
                code, output = self.audit("namespace Outside\n" + body + "end Outside\n",
                                          module=module, test_only=True)
                self.assertNotEqual(code, 0, output)
                self.assertIn(expected, output)
                self.assertIn("Outside", output)

    def test_compiled_escape_hatches_fail_including_private_helpers(self):
        cases = [
            ("private partial def loop (n : Nat) : Nat := loop (n + 1)\n", "partial project"),
            ("unsafe def value : Nat := 1\n", "unsafe project"),
            ('@[extern "untrusted_audit_test"] def value : Nat := 1\n', "extern implementation"),
            ("def replacement : Nat := 2\n@[implemented_by replacement] def value : Nat := 1\n",
             "implemented_by replacement"),
            ("namespace Other\naxiom forged : False\nend Other\n", "project axiom"),
            ("private theorem unfinished : False := by sorry\n", "forbidden axiom"),
            ("noncomputable def value : Nat := Classical.choice (inferInstance : Nonempty Nat)\n",
             "noncomputable project"),
        ]
        for body, expected in cases:
            with self.subTest(expected=expected):
                code, output = self.audit(body)
                self.assertNotEqual(code, 0, output)
                self.assertIn(expected, output)

    def test_backend_private_declarations_are_audited_by_origin_module(self):
        cases = [
            ("private unsafe def value : Nat := 1\n", "unsafe project"),
            ("private partial def loop (n : Nat) : Nat := loop (n + 1)\n", "partial project"),
            ('@[extern "untrusted_backend"] private def value : Nat := 1\n', "extern implementation"),
            ("private def replacement : Nat := 2\n"
             "@[implemented_by replacement] private def value : Nat := 1\n", "implemented_by replacement"),
        ]
        for body, expected in cases:
            with self.subTest(expected=expected):
                # The declaration namespace deliberately differs from its audited module.
                code, output = self.audit("namespace Outside\n" + body + "end Outside\n",
                                          module="QleisliKernel.Backend.LeafRealizer")
                self.assertNotEqual(code, 0, output)
                self.assertIn(expected, output)
                self.assertIn("Outside", output)

    def test_transport_helpers_are_audited_by_origin_module(self):
        for module in ["Protocol.Reader", "Cli.Run"]:
            with self.subTest(module=module):
                code, output = self.audit("def value : Nat := 1\n", module=module, transport=True)
                self.assertEqual(code, 0, output)
                # The namespace deliberately differs from the transport module.
                code, output = self.audit(
                    "namespace Outside\nprivate unsafe def value : Nat := 1\nend Outside\n",
                    module=module, transport=True)
                self.assertNotEqual(code, 0, output)
                self.assertIn("unsafe project", output)
                code, output = self.audit("def value : Nat := 1\n", module=module)
                self.assertNotEqual(code, 0, output)
                self.assertIn("forbidden runtime import", output)

    def test_axiom_free_theorems_do_not_authorize_runtime_replacements(self):
        for prefix, expected in [
                ("def replacement : Nat := 2\n@[implemented_by replacement]", "implemented_by replacement"),
                ('@[extern "untrusted_backend"]', "extern implementation")]:
            with self.subTest(expected=expected):
                body = prefix + " def value : Nat := 1\n" + """
theorem kernelDefinition : value = 1 := rfl
/-- info: 'kernelDefinition' does not depend on any axioms -/
#guard_msgs in
#print axioms kernelDefinition
"""
                code, output = self.audit(body, module="QleisliKernel.Backend.Emit")
                self.assertNotEqual(code, 0, output)
                self.assertIn(expected, output)

    def test_compiled_audit_blocks_reserved_implementation_names(self):
        code, output = self.audit("def Placeholder._unsafe_rec : Nat := 0\n")
        self.assertNotEqual(code, 0, output)
        self.assertIn("reserved compiler implementation name", output)

    def test_compiled_audit_checks_the_origin_of_tactic_defaults(self):
        code, output = self.audit("def exampleDefault (h : True := by trivial) : True := h\n")
        self.assertNotEqual(code, 0, output)
        self.assertIn("project autoParam tactic", output)

    def test_plain_backend_definition_generated_helpers_are_audited(self):
        # Pinned Lean generates a partial _unsafe_rec helper for this total
        # equation-compiler definition. A source keyword check cannot see it.
        body = """
inductive Atom where
  | unit | bit | bits (n : Nat) | tuple (n : Nat)
def width : List Atom → Nat
  | [] => 0
  | .unit :: rest | .tuple _ :: rest => width rest
  | .bit :: rest => 1 + width rest
  | .bits n :: rest => n + width rest
"""
        root = self.fixture_root / "source"
        module = root / "lean-kernel/QleisliKernel/Backend/Generated.lean"
        module.parent.mkdir(parents=True)
        module.write_text(body)
        count, _ = self.auditor.check(root, root / "modules", "QleisliKernel.Backend.Generated", [])
        self.assertGreater(count, 0)
        code, output = self.audit(body, module="QleisliKernel.Backend.Generated")
        self.assertNotEqual(code, 0, output)
        self.assertIn("width._unsafe_rec", output)
        self.assertIn("partial project", output)

    def test_native_proof_in_transport_is_still_rejected(self):
        main = ("import QleisliKernel\nimport Lean\n"
                "theorem nativeProof : 1 + 1 = 2 := by native_decide\n"
                "def main : IO Unit := pure ()\n")
        code, output = self.audit("def value : Nat := 1\n", main)
        self.assertNotEqual(code, 0, output)
        self.assertTrue("forbidden axiom" in output or "project axiom" in output, output)

    def test_compiled_pure_import_closure_cannot_add_lean_metaprogramming(self):
        for module, main_only in [("QleisliKernel", False), ("QleisliKernel.MainHelper", True)]:
            with self.subTest(module=module):
                code, output = self.audit("import Lean\ndef value : Nat := 1\n",
                                          module=module, transport=main_only)
                self.assertNotEqual(code, 0, output)
                self.assertIn("forbidden runtime import Lean", output)

    def test_compiled_audit_rejects_a_project_initializer(self):
        code, output = self.audit("@[init] def noopOnImport : IO Unit := pure ()\n")
        self.assertNotEqual(code, 0, output)
        self.assertIn("noopOnImport: project initializer", output)


if __name__ == "__main__":
    unittest.main()
