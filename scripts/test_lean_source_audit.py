#!/usr/bin/env python3
"""Exercise the actual pinned parser, policy and command elaborator.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from check_lean_kernel import (CHECKER_FIXTURES, POLICY, ROOT, Auditor, audit, invoke, policy_snapshot,
                               snapshot, source_paths, verify_inputs)

# These strings have different readings in tactic, term, projection and
# interpolation contexts. A following command must never disappear.
ORDINARY = r'''/-/- -/
/--/ " -/
def q : Nat := 1
-- -/
def user! (x : String) := x
def «f!» (x : String) := x
def _root_.String.«s!» (a b : String) := a ++ b
def p0 := !"{x".isEmpty
def p1 := user! "{x"
def p2 := «f!» "{x"
def p3 := ("a").s! "{x"
def p4 := "a" |>.s! "{x"
def p5 : String := .s! "a" "{x"
def p6 := s!"unsafe {s!"{ '"' }"}"
def raw := r##"unsafe /- test -/ " #eval"##
def «/-» := 'x'
def «quoted"--» := "abc"
def «a.b» := "x"
def α₁' := 'a'
def escape := '\n'
def literal := "\\ \" #eval"
def quote := '"'
inductive Error where
  | syntax
  | other
def invalid : Error := .syntax
'''

MARKER = 'IO.FS.writeFile "unexpected-marker" "elaborated"'
META = f"#eval {MARKER}\n"
BAD_OPTION = "set_option «debug».«skipKernelTC» true in\nexample : True := by trivial\n"


class StructuralPolicy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workspace = tempfile.TemporaryDirectory(prefix="qleisli-parser-tests-")
        cls.addClassCleanup(workspace.cleanup)
        with patch("check_lean_kernel.invoke", wraps=invoke) as calls:
            cls.checker = Auditor(ROOT, Path(workspace.name).resolve() / "tool")
        cls.link_commands = [call.args[0] for call in calls.call_args_list
                             if Path(call.args[0][0]).name == "leanc"]

    def setUp(self):
        workspace = tempfile.TemporaryDirectory(prefix="qleisli-parser-case-")
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name).resolve()
        self.package = self.root / "lean-kernel"
        self.package.mkdir()
        self.index = 0
        for file in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]:
            shutil.copyfile(ROOT / "lean-kernel" / file, self.package / file)
        self.write("QleisliKernel", "import QleisliKernel.Check\n")
        self.write("QleisliKernel.Check", "def check := true\n")
        self.write("Main", "import QleisliKernel\nimport Protocol\n")
        self.write("Protocol", "import Lean.Data.Json.Parser\n")
        self.write("Tests", "import QleisliKernel\nimport QleisliKernel.Tests.Probe\n")
        self.write("QleisliKernel.Tests.Probe", "import QleisliKernel.Check\n")
        self.write("Audit", "import Main\nimport QleisliKernel\nimport QleisliKernel.Tests.Probe\n")

    def write(self, name, text):
        path = self.package / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def plan(self):
        return self.checker.plan(self.root)

    def check(self, text, error=None, *, name="QleisliKernel.Check", imports=()):
        self.index += 1
        output = self.root / str(self.index)
        path = self.write(name, text)
        try:
            count, fixtures = self.checker.check(self.root, output, name, list(imports))
        except ValueError as exc:
            if not error:
                raise
            self.assertRegex(str(exc), error)
            self.assertIn(path.relative_to(self.root).as_posix(), str(exc))
            self.assertFalse(list(output.rglob("*.olean")), str(exc))
            return str(exc)
        finally:
            self.assertFalse((self.root / "unexpected-marker").exists())
        self.assertIsNone(error, f"accepted {text}")
        self.assertGreater(count, 0)
        return fixtures

    def test_compiler_names_are_reserved_at_every_depth(self):
        for key in ("_unsafe_rec", "_boxed", "_redArg"):
            for ident in (key, f"Foo.«{key}»", f"Foo.{key}.bar"):
                with self.subTest(ident=ident):
                    self.check(f"def {ident} := 1", "reserved compiler identifier")
        self.check('def harmless := "Foo._unsafe_rec"')

    def test_elaborator_references_use_resolved_names(self):
        for source in ("#check autoParam", "#check _root_.«autoParam»",
                       "#check Lean.Syntax", "open Lean\n#check Syntax",
                       "open Lean.Syntax\n#check ident", "open Lean\n#check mkIdent"):
            with self.subTest(source=source):
                self.check(source, "forbidden elaborator reference")
        self.check("namespace Local\ndef Syntax := Nat\n#check Syntax\nend Local")

        self.check("open Lean\ninductive Mode where\n  | quote\ndef m : Mode := .quote")

    def test_explicit_tactic_defaults_are_still_rejected_by_the_parser(self):
        self.check("def exampleDefault (h : True := by trivial) : True := h",
                   "unreviewed syntax kind Lean.Parser.Term.binderTactic")

    def test_explicit_shared_libraries_and_elaborator_initializers(self):
        # Darwin can resolve these symbols indirectly through Lake. Check
        # the actual invocation there too, then exercise deriving and tactics.
        prefix = self.checker.toolchain
        self.assertEqual(self.link_commands, [[
            prefix / "bin/leanc", "-O1", "-o", self.checker.binary, self.checker.directory / "SourceAudit.c",
            "-leanshared", "-Wl,-rpath," + str(prefix / "lib/lean"),
            "-lleanshared", "-lleanshared_2", "-lleanshared_1", "-lInit_shared"]])
        self.check("""inductive Choice where
  | left | right
  deriving DecidableEq, Repr
example (x : Nat) : x + 1 > 0 := by omega
example : Choice.left ≠ Choice.right := by decide
""")

    def test_reviewed_migration_cases(self):
        cases = [
            ("ordinary", "def ordinary : Nat := 1", None),
            ("nested interpolation", 'def s := s!"{s!"hello {1}"}"', None),
            ("inert text", 'def s := s!"unsafe"', None),
            ("eval", META, "unreviewed syntax kind"),
            ("unsafe", "private unsafe def p := 1", "Command.unsafe"),
            ("unapproved attribute", "@[inline] def p := true", "unreviewed attribute"),
            ("unapproved option", "set_option pp.universes true", "unreviewed option"),
            ("module docs", "set_option doc.verso.module true", "unreviewed option"),
            ("unapproved deriving", "structure X where\n  n : Nat\n  deriving Hashable",
             "unreviewed deriving"),
            ("unapproved declaration", "opaque extra : Nat := 1", "Command.opaque"),
            ("mixed native config", "example : True := by decide +kernel +native",
             "unreviewed tactic configuration"),
            ("file read", 'def x := include_str "new"', "explicit test fixture"),
        ]
        for label, text, error in cases:
            with self.subTest(label=label):
                self.check(text, error)

    def test_policy_inventory_has_unique_sorted_nodes_and_atoms(self):
        table = (ROOT / "scripts/lean-syntax.txt").read_text(encoding="utf-8")
        rows = [line.split(" ") for line in table.splitlines()]
        kinds = [row[0] for row in rows]
        self.assertEqual(kinds, sorted(set(kinds)))
        for name, *tokens in rows:
            with self.subTest(name=name):
                self.assertNotIn("", [name, *tokens])
                self.assertEqual(tokens, sorted(set(tokens)))

    def test_real_headers_escaped_names_and_reference_direction(self):
        self.write("QleisliKernel.Check", "import«QleisliKernel».«Semantics».Word\n")
        word = "QleisliKernel.Semantics.Word"
        self.write(word, "import«Std»\ndef x := true\n")
        self.assertEqual(self.plan()["QleisliKernel.Check"], [word])
        for dep in ["QleisliKernel.Check", "«QleisliKernel».Check", "Protocol"]:
            with self.subTest(dep=dep):
                self.write(word, f"/-/- -/ import {dep} -- -/\n")
                with self.assertRaisesRegex(ValueError, "reference semantics imports checker/transport"):
                    self.plan()
        self.write(word, "import Init\n")
        complex_file = self.root / "lean/Qleisli/Semantics/Instrument.lean"
        complex_file.parent.mkdir(parents=True)
        complex_file.write_text("import Mathlib.Data.Complex.Basic\nimport QleisliKernel.Semantics.Word\n")
        self.plan()
        complex_file.write_text("import «Qleisli».HierarchicalRoot\n")
        with self.assertRaisesRegex(ValueError, "complex reference semantics imports checker"):
            self.plan()
        complex_file.write_text("import Qleisli.Semantics\n")
        with self.assertRaisesRegex(ValueError, "complex reference semantics imports checker"):
            self.plan()

    def test_reject_before_importing_any_module(self):
        for text, reason in [
            ("import Unknown.Missing", "missing or forbidden kernel import"),
            ("import «Std.Hidden»", "noncanonical import"),
            ("import «Std»./-", "header parse"),
            ("import «QleisliKernel».«Tests».Probe", "production module imports test-only"),
            ("import Protocol", "pure kernel imports transport"),
            ("import QleisliKernel", "cyclic kernel import"),
            ("import Main", "pure kernel imports transport"),
            ("import Lean", "missing or forbidden kernel import"),
            ("import Audit", "missing or forbidden kernel import"),
            ("import Tests", "missing or forbidden kernel import"),
            ("import SourceAudit", "missing or forbidden kernel import"),
            ("import Mathlib", "missing or forbidden kernel import"),
            ("import QleisliKernel.Missing", "missing or forbidden kernel import"),
            ("module\npublic import Std", "ordinary headers"),
            ("prelude\nimport Init", "ordinary headers"),
        ]:
            with self.subTest(text=text):
                self.write("QleisliKernel.Check", text + "\n")
                with self.assertRaisesRegex(ValueError, reason):
                    self.plan()
        self.write("Protocol", "import Lean.PrettyPrinter.Delaborator.Basic\n")
        self.write("QleisliKernel.Check", "import Init\n")
        with self.assertRaisesRegex(ValueError, "missing or forbidden kernel import"):
            self.plan()
        self.assertFalse((self.root / "unexpected-marker").exists())

    def test_disconnected_sources_test_only_reachability_and_roots(self):
        hidden = self.write("QleisliKernel.Hidden", "def hidden := true\n")
        self.write("QleisliKernel.Tests.Probe", "import QleisliKernel.Hidden\n")
        with self.assertRaisesRegex(ValueError, "absent from root import/audit"):
            self.plan()
        self.write("QleisliKernel.Hidden", "import QleisliKernel.Tests.Probe\n")
        with self.assertRaisesRegex(ValueError, "production module imports test-only"):
            self.plan()
        hidden.unlink()
        self.write("QleisliKernel.Tests.Probe", "import Protocol\n")
        with self.assertRaisesRegex(ValueError, "pure kernel imports transport"):
            self.plan()
        self.write("QleisliKernel.Tests.Probe", "import QleisliKernel.Check\n")
        self.write("Tests", "import QleisliKernel\n")
        with self.assertRaisesRegex(ValueError, "same test-only roots"):
            self.plan()
        self.write("Audit", "import QleisliKernel\nimport Main\n")
        with self.assertRaisesRegex(ValueError, "test-only module absent"):
            self.plan()
        self.write("Audit", "import QleisliKernel\n-- import Main\n")
        with self.assertRaisesRegex(ValueError, "must import both"):
            self.plan()
        self.write("Other", "def other := true\n")
        with self.assertRaisesRegex(ValueError, "unaudited kernel source"):
            self.plan()

    def test_source_layout_header_binding_and_isolated_imports(self):
        path = self.write("QleisliKernel.Linked", "def n := 1\n")
        path.unlink()
        path.symlink_to(self.package / "Main.lean")
        with self.assertRaisesRegex(ValueError, "linked source"):
            snapshot(self.root)
        path.unlink()
        bad = self.package / "QleisliKernel.Bad.lean"
        bad.write_text("def t := true\n")
        with self.assertRaisesRegex(ValueError, "noncanonical module path"):
            source_paths(self.root)
        bad.unlink()
        self.check("import Std\n", "imports differ from checked plan")
        self.check("import Lean\n", "forbidden kernel import", imports=("Lean",))
        cache = self.package / ".lake/build/lib/lean"
        cache.mkdir(parents=True)
        (cache / "QleisliKernel.olean").write_bytes(b"stale")
        with patch.dict(os.environ, LEAN_PATH=str(cache)):
            self.check("import QleisliKernel\n", "loading approved imports",
                       name="Main", imports=("QleisliKernel",))

    def test_every_production_edge_including_disconnected_files(self):
        for name in ["QleisliKernel.Check", "Main", "Protocol", "QleisliKernel.Disconnected"]:
            with self.subTest(name=name):
                path = self.package / (name.replace(".", "/") + ".lean")
                original = path.read_bytes() if path.exists() else None
                self.write(name, "import «QleisliKernel».Tests.Probe\n")
                with self.assertRaisesRegex(ValueError, "production module imports test-only"):
                    self.plan()
                if original is not None:
                    path.write_bytes(original)
                else:
                    path.unlink()
        self.write("Main", "import Protocol\nimport QleisliKernel.Extra\n")
        self.write("QleisliKernel.Extra", "import Init\n")
        self.plan()
        self.write("QleisliKernel.Extra", "import Lean.Data.Json\n")
        with self.assertRaisesRegex(ValueError, "forbidden kernel import"):
            self.plan()

    def test_fresh_graph_checks_inclusions_and_binds_inputs(self):
        lines = ["import QleisliKernel.Check"]
        for i, relative in enumerate(CHECKER_FIXTURES):
            path = self.root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"fixture {i}")
            lines.append(f'def fixture{i} := include_str "../../../{relative}"')
        lines.append('#guard fixture0 == "fixture 0"')
        probe = "QleisliKernel.Tests.Probe"
        self.write(probe, "\n".join(lines) + "\n")
        report = dict(inputs=snapshot(self.root), policy=policy_snapshot())
        graph, counts = self.checker.audit(self.root, 2)
        self.assertEqual(counts.keys(), graph.keys() - {"Audit"})
        self.assertEqual(counts[probe], len(CHECKER_FIXTURES) + 1)
        verify_inputs(self.root, report)
        path.write_text("mutation")
        with self.assertRaisesRegex(ValueError, "source or policy changed"):
            verify_inputs(self.root, report)
        relative = CHECKER_FIXTURES[0]
        self.check(f'def bad := include_str "../../../{relative}"', "explicit test fixture")
        self.check('def bad := include_str "../../../unreviewed"', "explicit test fixture", name=probe)
        self.check(f'def bad := include_str "../../../{relative}"', "explicit test fixture",
                   name="QleisliKernel.Tests.Sub.Probe")

    def test_package_checks_original_headers_and_graph_before_any_elaboration(self):
        for name in (*CHECKER_FIXTURES, *POLICY):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            if name in POLICY:
                shutil.copyfile(ROOT / name, path)
            else:
                path.write_text(name)
        with tempfile.TemporaryDirectory() as tmp:
            staged = Path(tmp).resolve() / "staged"
            shutil.copytree(self.root, staged)
            header = self.root / "lean/Qleisli/Semantics/Reference.lean"
            header.parent.mkdir(parents=True)
            header.write_text("import QleisliKernel\n")
            with (patch("check_lean_kernel.Auditor", return_value=self.checker),
                  patch.object(self.checker, "check") as command):
                with self.assertRaisesRegex(ValueError, "complex reference semantics"):
                    audit(staged, original=self.root)
                with self.assertRaisesRegex(ValueError, "different Lean toolchain"):
                    audit(staged, original=self.root, expected_prefix=staged)
                with self.assertRaisesRegex(ValueError, "staged import graph differs"):
                    self.checker.audit(staged, 1, expected_graph={})
                command.assert_not_called()

    def test_v033_and_v034_ordinary_and_interpolated_strings(self):
        self.check(ORDINARY)
        for command in [META, BAD_OPTION]:
            with self.subTest(command=command):
                self.check(ORDINARY + command + 'def b := "}"\n',
                           "unreviewed syntax kind|unreviewed option")
        self.check(r'''def text := s!"{ '"' } {s!"{ by sorry }"}"''', "tacticSorry")
        self.check('def text := s!"{by\n  run_tac pure ()\n  exact 1}"', "unreviewed syntax")
        self.check('def a : String := panic! "{x"\n' + META, "Term.panic")
        self.check('example : True := by\n  dbg_trace "{x"\n  trivial\n' + META,
                   "Tactic.dbgTrace")
        self.check('def x := "abc"\n#eval! ' + MARKER, "unreviewed syntax")

    def test_v034_comment_openers_and_documentation_modes(self):
        for opener in ["/-/- -/\n", '/--/ " -/\ndef x := 1\n', '/-!/ " -/\n']:
            with self.subTest(opener=opener):
                self.check(opener + META + '-- -/ " ', "unreviewed syntax")
        block = '/--\n```lean\n' + META + '```\n-/\ndef note := 1\n'
        self.check(block)
        for name in ["«doc».verso", "doc.verso.module"]:
            self.check(f"set_option {name} true\n" + block, "unreviewed option")

    def test_v033_and_v034_hooks_are_checked_before_elaboration(self):
        # Even this unreviewed descriptor is rejected at the attribute, before
        # type checking, registration or parsing any subsequent command.
        self.check('''@[command_parser] def evaluate : Lean.ParserDescr :=
  Lean.ParserDescr.node `Lean.Parser.Command.eval 1022
    (Lean.ParserDescr.binary `andthen (Lean.ParserDescr.symbol "evaluate ")
      (Lean.ParserDescr.cat `term 0))
evaluate ''' + MARKER, "unreviewed attribute")
        for attr in ["delab app.Nat.succ", "app_delab Nat.succ", "formatter exampleName",
                     "parenthesizer exampleName", "combinator_formatter", "builtin_term_parser",
                     "command_elab exampleName", "«builtin_init»", "init", "export native",
                     "implemented_by replacement", 'extern "native"', "csimp", "simp, inline"]:
            with self.subTest(attr=attr):
                self.check(f"@[{attr}] def probe := true", "unreviewed attribute|command parse")
        for hook in ["simproc", "dsimproc", "simproc_decl", "cbv_simproc", "builtin_simproc"]:
            with self.subTest(hook=hook):
                self.check(f"{hook} hook (Nat.succ _) := fun _ => return .continue",
                           "unreviewed syntax|command parse", name="Protocol")

    def test_transport_extensions_and_nested_protocol_modules(self):
        self.write("Main", "import Protocol\nimport Cli.Cmd\nimport QleisliKernel\n")
        self.write("Cli.Cmd", "import Protocol.Sub\n")
        self.write("Protocol.Sub", "import Lean.Data.Json.Parser\n")
        self.plan()
        self.write("QleisliKernel.Check", "import Cli.Cmd\n")
        with self.assertRaisesRegex(ValueError, "pure kernel imports transport"):
            self.plan()
        for attr in ["delab app.Nat.succ", "app_delab Nat.succ", "formatter foo", "parenthesizer foo"]:
            with self.subTest(attr=attr):
                self.check(f"import Lean.Data.Json.Parser\n@[{attr}] def display := default\n" + META,
                           "unreviewed attribute|command parse", name="Protocol.Sub",
                           imports=("Lean.Data.Json.Parser",))
        self.check("import Lean.Data.Json.Parser\nrun_elab pure ()\n" + META,
                   "unreviewed syntax", name="Main", imports=("Lean.Data.Json.Parser",))

    def test_locations_and_test_module_policy(self):
        # Informational messages belong to the Lake stream. The standalone
        # worker's stdout must remain one complete, machine-readable reply.
        self.check("def visible := true\n#check visible\n#print axioms visible\n")
        for name in ["QleisliKernel.Tests.Probe", "Tests"]:
            with self.subTest(name=name):
                error = self.check("def keep' := '\"'\n" + META, "unreviewed syntax kind", name=name)
                self.assertIn(f":2:0-2:{len(META.rstrip())}: {name}:", error)
        self.write("Tests", "import QleisliKernel\nimport QleisliKernel.Tests.Probe\n")
        self.write("QleisliKernel.Tests.Probe", "import QleisliKernel.Tests.Cycle\n")
        self.write("QleisliKernel.Tests.Cycle", "import QleisliKernel.Tests.Probe\n")
        with self.assertRaisesRegex(ValueError, "cyclic kernel import"):
            self.plan()
        self.write("QleisliKernel.Tests.Probe", "import QleisliKernel.Check\n")
        with self.assertRaisesRegex(ValueError, "test-only module absent"):
            self.plan()

    def test_command_context_and_scope_restoration(self):
        plain = "instance : Neg (List Nat) := ⟨id⟩\ndef plain : List Nat := -[2+1]\n"
        self.check(plain + "section\nopen Int\nexample : Int := negSucc 0\nend\n"
                   "def plainAfter : List Nat := -[2+1]\n")
        # The very same bytes now parse as the scoped Int.negSucc notation.
        # Reusing the old context would accept a negated list instead.
        self.check(plain + "open Int\ndef changed : List Nat := -[2+1]\n",
                   "unreviewed syntax kind Int.*term-")

    def test_nested_syntax_native_proofs_options_and_attributes(self):
        self.check("""set_option maxHeartbeats 800000 in
@[simp] theorem p : 1 + 1 = 2 := by decide +kernel
inductive X where | one deriving BEq, DecidableEq, Repr
@[match_pattern] abbrev one := X.one
""")
        for text in [
            "private partial def loop (n : Nat) : Nat := loop n",
            "noncomputable def hidden : Nat := 1",
            "axiom forged : False",
            "private theorem hidden : False := by sorry",
            "example : True := by admit",
            "example : True := by decide +native",
            "example : True := by decide (config := {native := true})",
            "example : True := by native_decide",
            "example : True := by first | trivial | run_tac pure ()",
            "def hidden : Nat := by_elab pure default",
            "def hidden := Lean.«ofReduceBool»",
            "def hidden := sorryAx",
            "set_option maxRecDepth 0",
            "set_option genSizeOf true",
            "set_option warningAsError false",
            "set_option Elab.async true",
            "set_option maxHeartbeats 800000 in\n" + META,
            "example : True := by set_option debug.skipKernelTC true in trivial",
            "def hidden := (set_option doc.verso true in 1)",
            "structure Box where\n  @[extern] item : Nat",
            "attribute [init] x",
            "#guard_msgs in\n" + META,
            "run_cmd " + MARKER, "run_elab pure ()", "run_meta pure ()",
            "initialize marker : IO Unit ← pure ()",
            'syntax "item" : command',
            'macro "item" : term => `(1)',
            'elab "item" : term => pure default',
        ]:
            with self.subTest(text=text):
                self.check(text, "unreviewed|forbidden primitive|command parse|may be wrapped")

    def test_parse_recovery_and_termination_fail_closed(self):
        for text in ['def s := "', 'def x := r##"', 'def «bad := 1', 'def x := (', '/-',
                     'def f (n : Nat) := n\n@!\n' + META, 'def x := 1\nimport Std',
                     'def x := 1\n#exit\n' + META, 'def x := 1\n#eval', 'def x := 1\n???']:
            with self.subTest(text=text):
                self.check(text, "parse|terminal|recovery|unreviewed")
        # An approved syntax tree still has to elaborate, including async proofs.
        self.check("theorem bad : 1 = 2 := by rfl", "command elaboration")
        self.check("def bad : Nat := true\n" + META, "command elaboration")


if __name__ == "__main__":
    unittest.main()
