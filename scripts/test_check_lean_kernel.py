"""Runtime policy regressions; --compiled also mutates real Lean modules.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check_docs import lean_imports
from check_lean_kernel import ROOT, TOOLCHAIN, check_kernel, lean_code, source_errors, test_module


COMPILED = "--compiled" in sys.argv
if COMPILED:
    sys.argv.remove("--compiled")

LAKEFILE = (ROOT / "lean-kernel/lakefile.toml").read_text(encoding="utf-8")


class RuntimeSourcePolicy(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.write("QleisliKernel.lean", "import QleisliKernel.Check\n")
        self.write("QleisliKernel/Check.lean", "import Std\ndef check := true\n")
        self.write("Main.lean", "import QleisliKernel\nimport Protocol\n")
        self.write("Protocol.lean", "import Lean.Data.Json\n")
        self.write("Audit.lean", "import QleisliKernel\nimport Main\n")
        self.write("lakefile.toml", LAKEFILE)
        self.write("lake-manifest.json", json.dumps({"packages": []}))
        self.write("lean-toolchain", TOOLCHAIN + "\n")

    def write(self, name, content):
        path = self.root / "lean-kernel" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def errors(self):
        return check_kernel(self.root)[0]

    def separate_tests(self):
        self.write("Tests.lean", "import QleisliKernel\nimport QleisliKernel.Tests.SourceMembers\n")
        self.write("Audit.lean", "import QleisliKernel\nimport Main\n"
                   "import QleisliKernel.Tests.SourceMembers\n")
        self.write("QleisliKernel/Tests/SourceMembers.lean",
                   "import QleisliKernel.Tests.SourceMembers.Examples\n")
        self.write("QleisliKernel/Tests/SourceMembers/Examples.lean",
                   "import QleisliKernel.Check\nnamespace Other\n"
                   "example : true = true := by decide +kernel\nend Other\n")

    def test_separate_test_roots_are_generic_and_audited_without_runtime_imports(self):
        self.separate_tests()
        self.assertEqual(check_kernel(self.root), ([], 6))
        self.write("QleisliKernel/Tests/Other.lean", "import Std\nexample : True := True.intro\n")
        for harness in ["Tests.lean", "Audit.lean"]:
            original = (self.root / "lean-kernel" / harness).read_text()
            self.write(harness, original + "import QleisliKernel.Tests.Other\n")
        self.assertEqual(check_kernel(self.root), ([], 7))

    def test_every_production_module_rejects_test_dependencies(self):
        self.separate_tests()
        for module in ["QleisliKernel/Check.lean", "Protocol.lean", "Main.lean",
                       "QleisliKernel/Disconnected.lean"]:
            path = self.root / "lean-kernel" / module
            original = path.read_text() if path.exists() else None
            for dependency in ["QleisliKernel.Tests.SourceMembers",
                               "QleisliKernel.«Tests».SourceMembers",
                               "QleisliKernel.Tests.SourceMembers.Examples"]:
                with self.subTest(module=module, dependency=dependency):
                    self.write(module, f"import {dependency}\n" + (original or ""))
                    self.assertTrue(any("production module imports test-only module" in error
                                        for error in self.errors()))
            if original is None:
                path.unlink()
            else:
                self.write(module, original)
        self.assertEqual(self.errors(), [])

    def test_test_entrypoints_must_match_and_missing_roots_fail(self):
        self.separate_tests()
        for harness in ["Tests.lean", "Audit.lean"]:
            path = self.root / "lean-kernel" / harness
            original = path.read_text()
            with self.subTest(harness=harness):
                self.write(harness, original.replace("import QleisliKernel.Tests", "-- import QleisliKernel.Tests"))
                self.assertTrue(any("must import the same test-only roots" in error for error in self.errors()))
                path.unlink()
                self.assertTrue(self.errors())
                self.write(harness, original)
        for harness in ["Tests.lean", "Audit.lean"]:
            self.write(harness, (self.root / "lean-kernel" / harness).read_text() +
                       "import QleisliKernel.Tests.Missing\n")
        self.assertTrue(any("missing or forbidden kernel import: QleisliKernel.Tests.Missing" in error
                            for error in self.errors()))

    def test_test_reachability_cannot_hide_or_rescue_modules(self):
        self.separate_tests()
        self.write("QleisliKernel/Tests/Hidden.lean", "def hidden := true\n")
        self.assertTrue(any("test-only module absent from test/audit roots: QleisliKernel.Tests.Hidden" in error
                            for error in self.errors()))
        self.write("QleisliKernel/Tests/SourceMembers.lean",
                   "import QleisliKernel.Tests.SourceMembers.Examples\nimport QleisliKernel.Tests.Hidden\n")
        self.assertEqual(self.errors(), [])
        self.write("QleisliKernel/OnlyFromTests.lean", "def hidden := true\n")
        self.write("QleisliKernel/Tests/Hidden.lean", "import QleisliKernel.OnlyFromTests\n")
        self.assertTrue(any("kernel module absent from root import/audit: QleisliKernel.OnlyFromTests" in error
                            for error in self.errors()))

    def test_test_modules_require_explicit_entrypoints_in_both_harnesses(self):
        self.separate_tests()
        self.write("Tests.lean", "import QleisliKernel\n")
        self.write("Audit.lean", "import QleisliKernel\nimport Main\n")
        self.assertTrue(any("test-only modules require explicit roots" in error for error in self.errors()))
        self.assertTrue(any("test-only module absent from test/audit roots" in error for error in self.errors()))

    def test_test_closure_keeps_pure_import_restrictions_and_cycle_detection(self):
        self.separate_tests()
        for dependency in ["Main", "Protocol", "Lean", "Lean.Data.Json", "Mathlib",
                           "Batteries", "Audit", "Tests"]:
            with self.subTest(dependency=dependency):
                self.write("QleisliKernel/Tests/SourceMembers/Examples.lean", f"import {dependency}\n")
                self.assertTrue(any("pure kernel imports transport" in error or
                                    "missing or forbidden kernel import" in error for error in self.errors()))
        self.write("QleisliKernel/Tests/SourceMembers/Examples.lean",
                   "import QleisliKernel.Tests.SourceMembers\n")
        self.assertTrue(any("cyclic kernel import" in error for error in self.errors()))

    def test_test_sources_keep_all_executable_source_restrictions(self):
        self.separate_tests()
        for module in ["QleisliKernel/Tests/SourceMembers.lean",
                       "QleisliKernel/Tests/SourceMembers/Examples.lean"]:
            original = (self.root / "lean-kernel" / module).read_text()
            for body in ["private unsafe def f : Nat := 0\n",
                         "private partial def f (n : Nat) : Nat := f n\n",
                         "example : False := by sorry\n", "#eval 1979563\n",
                         "example : True := by decide +native\n",
                         "@[init] def start : IO Unit := pure ()\n",
                         "attribute [builtin_init] start\n",
                         '@[extern "native_f"] def f : Nat := 0\n']:
                with self.subTest(module=module, body=body):
                    self.write(module, original + body)
                    self.assertTrue(any(module in error and ("forbidden" in error or "native proof" in error)
                                        for error in self.errors()))
            self.write(module, original)
        self.assertEqual(self.errors(), [])

    def test_separate_transport_imports_are_allowed(self):
        self.assertEqual(check_kernel(self.root), ([], 4))

    def test_nested_transport_is_owned_and_keeps_the_pure_boundary(self):
        self.write("Protocol.lean", "import Protocol.Reader\n")
        self.write("Protocol/Reader.lean", "import Lean.Data.Json\n")
        self.write("Main.lean", "import QleisliKernel\nimport Cli.Run\n")
        self.write("Cli/Run.lean", "import Protocol\n")
        self.assertEqual(self.errors(), [])
        for module in ["Protocol.Reader", "Cli.Run"]:
            with self.subTest(module=module):
                self.write("QleisliKernel/Check.lean", f"import {module}\n")
                self.assertTrue(any("pure kernel imports transport" in e for e in self.errors()))
        self.write("QleisliKernel/Check.lean", "import Std\n")
        self.write("Cli/Unused.lean", "def unused := true\n")
        self.assertTrue(any("absent from root import/audit: Cli.Unused" in e for e in self.errors()))
        self.write("Cli/Run.lean", "import Protocol\nunsafe def value := 1\n")
        self.assertTrue(any("unsafe" in e and "Cli/Run.lean" in e for e in self.errors()))

    def test_reference_semantics_cannot_depend_on_checkers(self):
        self.write("QleisliKernel/Check.lean", "import QleisliKernel.Semantics.Word\ndef check := true\n")
        self.write("QleisliKernel/Semantics/Word.lean", "import Std\ndef meaning := true\n")
        self.assertEqual(self.errors(), [])
        self.write("QleisliKernel/Other.lean", "import Std\ndef other := true\n")
        for header in ["import QleisliKernel.Other", "import «QleisliKernel».Other",
                       "import«QleisliKernel».«Other»", "import «Std»\nimport QleisliKernel.Other",
                       "import«Std»import QleisliKernel.Other"]:
            with self.subTest(header=header):
                self.write("QleisliKernel/Semantics/Word.lean", header + "\ndef meaning := true\n")
                self.assertIn("reference semantics imports checker/transport: "
                              "QleisliKernel.Semantics.Word -> QleisliKernel.Other", self.errors())

    def test_comments_and_plain_raw_literals_do_not_trigger_tokens(self):
        source = '''/- extern /- unsafe -/ partial -/
-- native_decide
def explanation := "axiom sorry \\" extern"
def rawText := r##"unsafe /- string -/ \" partial"##
def quote := '\"'
def escape := '\\n'
def apostrophe' := true
'''
        self.assertEqual(source_errors(source), [])
        self.assertEqual(lean_code(source).count("\n"), source.count("\n"))

    def test_complex_reference_models_have_one_way_dependencies(self):
        directory = self.root / "lean/Qleisli/Semantics"
        directory.mkdir(parents=True)
        path = directory / "Instrument.lean"
        path.write_text("import Mathlib.Data.Complex.Basic\nimport QleisliKernel.Semantics.Readout\n")
        self.assertEqual(self.errors(), [])
        for module in ["Qleisli.HierarchicalRoot", "QleisliKernel.Hierarchical.Readout", "Protocol", "Main",
                       "«Qleisli».HierarchicalRoot", "«Mathlib»\nimport Qleisli.HierarchicalRoot"]:
            with self.subTest(module=module):
                path.write_text(f"import {module}\n")
                self.assertTrue(any("complex reference semantics imports checker" in e for e in self.errors()))
        # A reference helper cannot hide the forbidden edge from the scan.
        path.write_text("import Qleisli.Semantics.Helper\n")
        (directory / "Helper.lean").write_text("import Qleisli.HierarchicalRoot\n")
        self.assertTrue(any("Helper.lean" in e for e in self.errors()))

    def test_tokens_cannot_hide_behind_comments_or_quoted_names(self):
        for source in ["partial /- note -/ def loop := loop", "@[ /- note -/ extern \"f\"] def f := 0",
                       "attribute [implemented_by /- note -/ replacement] f",
                       "def «unsafe» := 0", "theorem p := by decide + /- note -/ native"]:
            with self.subTest(source=source):
                self.assertTrue(source_errors(source))

    def test_four_escape_hatches_are_rejected_in_backend_modules(self):
        self.write("QleisliKernel.lean", "import QleisliKernel.Check\nimport QleisliKernel.Backend.LeafRealizer\n")
        for token, source in [
                ("unsafe", "private unsafe def implementation : Nat := 1\n"),
                ("partial", "private partial def loop (n : Nat) : Nat := loop (n + 1)\n"),
                ("extern", '@[extern "untrusted_backend"] private def implementation : Nat := 1\n'),
                ("implemented_by", "private def replacement : Nat := 2\n"
                 "@[implemented_by replacement] private def implementation : Nat := 1\n")]:
            with self.subTest(token=token):
                self.write("QleisliKernel/Backend/LeafRealizer.lean", "import Init\n" + source)
                self.assertTrue(any("Backend/LeafRealizer.lean" in error and token in error
                                    for error in self.errors()))

    def test_backend_modules_cannot_be_omitted_from_the_compiled_audit(self):
        self.write("QleisliKernel/Backend/Emit.lean", "import Init\ndef emit : Nat := 1\n")
        self.assertTrue(any("absent from root import/audit: QleisliKernel.Backend.Emit" in error
                            for error in self.errors()))
        self.write("QleisliKernel.lean", "import QleisliKernel.Check\nimport QleisliKernel.Backend.Emit\n")
        self.assertEqual(self.errors(), [])

    def test_build_time_harnesses_cannot_be_runtime_imports(self):
        self.write("Tests.lean", "import QleisliKernel\nexample : true = true := by decide\n")
        for module in ["Audit", "Tests"]:
            with self.subTest(module=module):
                self.write("Main.lean", f"import QleisliKernel\nimport Protocol\nimport {module}\n")
                self.assertTrue(any(f"missing or forbidden kernel import: {module}" in error
                                    for error in self.errors()))

    def test_projection_strings_and_comment_openers_preserve_following_tokens(self):
        for expr in ['e.s!', '("a").s!', 'e |>.s!', '.s!']:
            with self.subTest(expr=expr):
                self.assertIn("def marker", lean_code(f'def a := {expr} "{{x"\ndef marker := 1\n'))
        for opener in ["/-/- -/", "/--/ -/", "/-!/ -/"]:
            with self.subTest(opener=opener):
                self.assertIn("def marker", lean_code(opener + "\ndef marker := 1"))
        self.assertEqual(list(lean_imports("/-/- -/\nimport Init\n")), ["Init"])

    def test_parser_extensions_and_documentation_options_are_outside_kernel_policy(self):
        for token in ["ParserDescr", "Lean.TrailingParserDescr", "leading_parser",
                      "trailing_parser", "register_parser_alias", "declare_syntax_cat",
                      "set_option doc.verso true", "set_option «doc».verso true"]:
            with self.subTest(token=token):
                self.assertTrue(source_errors(token))
                self.assertFalse(source_errors(f'-- {token}\ndef message := "{token}"'))
        for prefix in ["", "builtin_"]:
            for suffix in ["command_parser", "term_parser", "tactic_parser", "custom_parser",
                           "app_delab", "formatter", "parenthesizer", "combinator_formatter",
                           "combinator_parenthesizer"]:
                for style in ["@[", "attribute ["]:
                    attr = style + prefix + suffix + " exampleName]"
                    with self.subTest(attr=attr):
                        self.assertTrue(source_errors(attr + " exampleDecl"))

    def test_interpolation_does_not_hide_executable_tokens(self):
        self.assertTrue(source_errors('def text := s!"{by sorry}"'))
        self.assertEqual(source_errors('def text := s!"result {1 + 2}"'), [])

    def test_plain_strings_keep_subsequent_policy_locations(self):
        for expression in ['!"{x".isEmpty', 'panic! "{x"', 'user! "{x"',
                           'f! "{x"', 'by dbg_trace "{x"']:
            with self.subTest(expression=expression):
                text = (f'def a := {expression}\n#eval "marker"\n'
                        'set_option «debug».skipKernelTC true in\n'
                        'example : True := by trivial\ndef b := "}"\n')
                errors = source_errors(text)
                self.assertIn("line 2: forbidden executable-source command #eval", errors)
                self.assertIn("line 3: forbidden executable-source token debug.skipKernelTC", errors)
        for expression in ['!"{x".isEmpty', 'panic! "{x"', 'user! "{x"']:
            self.assertEqual(source_errors('def a := ' + expression), [])

    def test_interpolation_syntax_and_ambiguous_delimiters(self):
        for prefix in ['s!', 'm!', 'f!', 'println!', 'throwError', 'dbg_trace',
                       'Macro.trace[parser.info]', 'trace[parser.info]', 'throwErrorAt ref',
                       'throwNamedError sample.name', 'throwNamedErrorAt (getRef "name") sample.name',
                       'logNamedWarning sample.name', 'logNamedErrorAt ref sample.name']:
            with self.subTest(prefix=prefix):
                self.assertEqual(source_errors(prefix + ' /- gap -/ "{1 + 2}"'), [])
                self.assertIn("line 2: forbidden executable-source token sorry",
                              source_errors(prefix + ' /- gap -/ "{by\n sorry}"'))
        for prefix in ['dbg_trace', 'f!']:
            self.assertTrue(source_errors(prefix + ' "{x"'))
        self.assertEqual(source_errors('let t := panic! "unsafe {x"'), [])
        self.assertTrue(source_errors('throwError "{format "message"}"'))

    def test_simplification_and_delaboration_hooks_are_forbidden(self):
        hooks = ['simproc', 'dsimproc', 'simproc_decl', 'dsimproc_decl',
                 'cbv_simproc', 'cbv_simproc_decl', 'simproc_pattern', 'cbv_simproc_pattern']
        for builtin in ['', 'builtin_']:
            for hook in hooks:
                token = builtin + hook
                self.assertTrue(source_errors(token + ' exampleHook'))
                self.assertEqual(source_errors(f'-- {token}\ndef msg := "{token}"'), [])
            for attr in ['@[' + builtin + 'delab app.Nat.succ]', 'attribute [' + builtin + 'delab app.Nat.succ]']:
                self.assertTrue(source_errors(attr + ' display'))
        for module in ['QleisliKernel/Check.lean', 'Protocol.lean', 'Main.lean']:
            path = self.root / 'lean-kernel' / module
            original = path.read_text()
            for hook in ['simproc reduce (Nat.succ _) := fun _ => return .continue',
                         '@[delab app.Nat.succ] def display := default']:
                with self.subTest(module=module, hook=hook):
                    self.write(module, original + hook + '\n')
                    self.assertTrue(any(module in e and 'forbidden' in e for e in self.errors()))
                    self.write(module, original)

    def test_escaped_names_keep_policy_checks_and_locations(self):
        for part in ['«q"»', '«a--»', '«/-»', '«p.quoted»']:
            with self.subTest(part=part):
                declaration = f'def {part} : Nat := 0\n'
                self.assertEqual(source_errors(declaration), [])
                self.assertEqual(source_errors(declaration + 'run_cmd ignored\n' + declaration), [
                    'line 2: forbidden executable-source token run_cmd',
                ])
        for option in ['debug.skipKernelTC', '«debug».skipKernelTC',
                       'debug.«skipKernelTC»', '«debug».«skipKernelTC»', '«debug».other']:
            with self.subTest(option=option):
                self.assertEqual(source_errors(f'\nset_option {option} true in\n#check Nat'), [
                    'line 2: forbidden executable-source token ' + option.replace('«', '').replace('»', ''),
                ])
        self.assertEqual(source_errors('set_option pp.«universes» true'), [])

    def test_syntax_constructor_is_data_but_a_command_is_forbidden(self):
        definition = 'inductive Error where\n  | syntax\n  | other\ndef invalid : Error := .syntax\n'
        self.assertEqual(source_errors(definition), [])
        for command in ['syntax "item" : command', 'local syntax (name := item) "item" : term',
                        'scoped syntax\n  "item" : term']:
            with self.subTest(command=command):
                self.assertTrue(source_errors(definition + command))

    def test_elaborator_hooks_are_forbidden_in_runtime_and_transport(self):
        for snippet in [
            'by_elab', 'run_tac', 'syntax "unused" : command',
            '@[command_elab ignored]', '@[term_elab ignored]', '@[tactic ignored]',
            'attribute [«command_elab» ignored] exampleName', '@[builtin_term_elab ignored]',
            '@[export ignored]', 'Lean.addDecl', 'sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler',
            'decide (config := {native := true})',
        ]:
            with self.subTest(snippet=snippet):
                self.assertTrue(source_errors(snippet))
                self.assertEqual(source_errors(f'-- {snippet}\n/- {snippet} -/'), [])
                for module in ('QleisliKernel/Check.lean', 'Protocol.lean', 'Main.lean'):
                    original = (self.root / 'lean-kernel' / module).read_text()
                    self.write(module, original + snippet + '\n')
                    self.assertTrue(any(module in error for error in self.errors()))
                    self.write(module, original)
        self.assertEqual(source_errors('export A (b)\nexample : True := by decide +kernel'), [])

    def test_primed_identifier_does_not_start_a_character_literal(self):
        source = '''def keep (n : Nat) (_ : Char) : Nat := n
def n' : Nat := 0
def filler : Nat := keep n' '"'
unsafe def hidden : Nat := 0
@[implemented_by hidden] def shown : Nat := 1
#eval IO.println 1
-- "
'''
        self.assertCountEqual(source_errors(source), [
            "line 4: forbidden executable-source token unsafe",
            "line 5: forbidden executable-source token implemented_by",
            "line 6: forbidden executable-source command #eval",
        ])

    def test_quoted_terms_and_identifier_tails_keep_later_commands_visible(self):
        for expression in [
            '''s!"{ '"' }"''',
            '''s! /- gap -/ "{s!"{ '"' }"}"''',
            r'''s!"\{ { { item := "}" } /- } -/ }"''',
            '''s!"{ r#"}""# }"''',
            '''keep α₁' '"' ''',
            '''keep «quoted"/-» '"' ''',
            r'''bar"a\""''',
        ]:
            with self.subTest(expression=expression):
                line = f"def quote := {expression}\n"
                self.assertEqual(source_errors(line), [])
                self.assertEqual(source_errors(line + '#eval IO.println 1\n-- "\n'),
                                 ["line 2: forbidden executable-source command #eval"])

    def test_interpolated_expressions_still_reject_forbidden_terms(self):
        source = '''def text := s!"{ '"' } {s!"{ by sorry }"}"'''
        self.assertEqual(source_errors(source), ["line 1: forbidden executable-source token sorry"])
        self.assertTrue(source_errors('def text := s!"unsafe"'))

    def test_eval_commands_cannot_execute_during_elaboration(self):
        for command in ['#eval', '#eval!', '# /- note -/ eval', '#eval /- note -/ !']:
            with self.subTest(command=command):
                source = '\n' + command + ' (IO.FS.writeFile "unused" "unused")\n'
                self.assertTrue(any('line 2:' in e for e in source_errors(source)))
                self.write('QleisliKernel/Check.lean', 'import Std\n' + source)
                self.assertTrue(any('forbidden' in e for e in self.errors()))
        self.assertEqual(source_errors('''-- #eval! ignored
/- #eval ignored -/
def explanation := "#eval IO.println"
def rawText := r#"#eval!"#
def eval := 1
#check eval
'''), [])

    def test_run_elab_and_run_meta_cannot_execute_in_any_runtime_module(self):
        for token in ['run_elab', 'run_meta']:
            for module in ['QleisliKernel/Check.lean', 'Protocol.lean', 'Main.lean']:
                with self.subTest(token=token, module=module):
                    original = (self.root / 'lean-kernel' / module).read_text()
                    source = token + ' /- comment -/ Lean.logInfo "unexpected"\n'
                    self.write(module, original + source)
                    self.assertTrue(any('forbidden' in e and token in e for e in self.errors()))
                    self.write(module, original)
            self.assertEqual(source_errors(f'-- {token}\ndef explanation := "{token}"\n'), [])

    def test_unterminated_comments_and_strings_fail_closed(self):
        for source in ["/-", 'def s := "', 'def s := r##"', 'def s := s!"',
                       'def s := s!"{ "abc" ', 'def «unterminated := 0']:
            with self.subTest(source=source):
                self.assertTrue(source_errors(source))

    def test_mathlib_and_unowned_helpers_are_not_runtime_dependencies(self):
        for module in ["Mathlib", "Batteries", "External.Helper"]:
            with self.subTest(module=module):
                self.write("QleisliKernel/Check.lean", f"import {module}\n")
                self.assertTrue(any("forbidden" in error for error in self.errors()))

    def test_pure_code_cannot_import_transport_or_lean_metaprogramming(self):
        for module in ["Protocol", "Main", "Lean", "Lean.Data.Json"]:
            with self.subTest(module=module):
                self.write("QleisliKernel/Check.lean", f"import {module}\n")
                self.assertTrue(self.errors())

    def test_main_only_pure_helper_keeps_its_import_boundary(self):
        self.write("Main.lean", "import Protocol\nimport QleisliKernel.Extra\n")
        self.write("QleisliKernel/Extra.lean", "import Init\n")
        self.assertEqual(self.errors(), [])
        self.write("QleisliKernel/Extra.lean", "import Lean.Data.Json\n")
        self.assertTrue(any("forbidden kernel import" in error for error in self.errors()))

    def test_hidden_generated_build_files_do_not_count_as_source(self):
        self.write(".lake/Bad.lean", "axiom bad : False")
        self.assertEqual(self.errors(), [])
        self.write("QleisliKernel/Hidden.lean", "def hidden := true\n")
        self.assertTrue(any("absent from root" in error for error in self.errors()))

    def test_comments_cannot_supply_required_imports(self):
        self.write("QleisliKernel.lean", "-- import QleisliKernel.Check\n")
        self.assertTrue(any("absent from root" in error for error in self.errors()))
        self.write("Audit.lean", "import QleisliKernel\n-- import Main\n")
        self.assertTrue(any("must import both" in error for error in self.errors()))

    def test_import_cycles_and_unknown_owned_module_names_fail(self):
        self.write("QleisliKernel/Check.lean", "import QleisliKernel\n")
        self.assertTrue(any("cyclic" in error for error in self.errors()))
        self.write("Other.lean", "def f := 0\n")
        self.assertTrue(any("unaudited" in error for error in self.errors()))

    def test_reduction_tests_are_checked_but_not_executable_roots(self):
        self.write("Tests.lean", "import QleisliKernel\nexample : true = true := by decide\n")
        self.assertEqual(check_kernel(self.root), ([], 4))
        self.write("Tests.lean", "example : False := by sorry\n")
        self.assertTrue(any("sorry" in error for error in self.errors()))

    def test_dependencies_and_toolchain_are_pinned(self):
        self.write("lakefile.toml", LAKEFILE + '\n[[require]]\nname = "mathlib"\n')
        self.write("lake-manifest.json", json.dumps({"packages": [{"name": "mathlib"}]}))
        self.write("lean-toolchain", "leanprover/lean4:v4.31.0\n")
        self.assertEqual(len(self.errors()), 3)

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
        cls.fixture_modules = sorted(filter(test_module, lean_imports(cls.audit_source)))
        fixture_directory = tempfile.TemporaryDirectory(prefix="qleisli-audit-fixtures-")
        cls.addClassCleanup(fixture_directory.cleanup)
        cls.fixture_root = Path(fixture_directory.name)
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
        self.assertEqual(source_errors(body), [])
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
