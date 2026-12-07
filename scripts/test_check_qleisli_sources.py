"""Regression tests for the maintained Qleisli lint and format audit.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from check_qleisli_sources import (
    PIN, audit_embedded_std, audit_maintained, file_digest, inventory, maintained_projects, selected_pair,
    validate_linked_lock,
)
from check_ratification_packet import PacketError


class MaintainedAudit(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        directory = Path(temporary.name).resolve()
        self.root, self.tools, self.kernel = directory / "candidate", directory / "bin", directory / "kernel"
        self.tools.mkdir()
        self.kernel.write_bytes(b"synthetic checker")
        for name in ("qlilint", "qlifmt", "qlirgo"):
            (self.tools / name).write_text(name, encoding="utf-8")
        for project, relative in (("stdlib", "src"), ("examples/small", ".")):
            cwd = self.root / project
            (cwd / relative).mkdir(parents=True)
            (cwd / "Qlirgo.toml").write_text(f'schema-version = 2\n[qrate]\nedition = "2026"\n[source]\nroot = "{relative}"\n')
            (cwd / relative / "main.qli").write_text("fn main() -> Bit { 0 }\n")
        (self.root / "Cargo.toml").write_text('[package]\nname = "qleisli"\nversion = "0.3.1"\n')

    def tool_run(self, args, cwd, env, *, capture_output, timeout, deny_lint=False, change_format=False,
                 wrong_std=False, native_requests=2):
        tool = Path(args[0])
        identity = dict(name=tool.name, qleisli_version="0.3.1", version="0.3.1",
                        executable_sha256=f"sha256:{file_digest(tool)}")
        if tool.name == "qlirgo":
            self.assertEqual(args[1:3], ["check", "--manifest-path"])
            self.assertEqual(env["QLEISLI_KERNEL"], str(self.kernel))
            std = self.root / "stdlib"
            source_sha = file_digest(std / "src/main.qli")
            effective_std = dict(name="std", version="0.3.1", edition="2026",
                                 manifest_sha256="sha256:" + file_digest(std / "Qlirgo.toml"),
                                 modules=[dict(name="std::main", sha256="sha256:" + ("0" * 64 if wrong_std else source_sha))])
            details = dict(tool=identity, source_count=1, qleisli_check=dict(status="passed"),
                           native_decisions=dict(complete=True, checker_paths=[str(self.kernel)],
                                                 requests_checked=native_requests, concrete_ir_roots=dict(bundled=1)),
                           effective_std=dict(qleisli_version="0.3.1", std=effective_std))
            report = dict(format="qlirgo.result", version=2, command="check", outcome="ok", result=details)
            return SimpleNamespace(returncode=0, stdout=json.dumps(report).encode())
        lint = tool.name == "qlilint"
        if cwd.name in {"clean", "denied-warning", "format-only"}:
            deny_lint, change_format = cwd.name == "denied-warning", cwd.name == "format-only"
        failure = deny_lint if lint else change_format
        self.assertEqual(args[1], str(cwd if cwd.name == "small" else cwd / "src"))
        self.assertEqual(args[2:], ["--deny-warnings" if lint else "--check", "--format=json"])
        self.assertEqual(env["QLEISLI_KERNEL"], str(self.kernel))
        details = dict(
            source_count=1, source_id="sha256:" + "a" * 64,
            tool=identity,
            qleisli_check=dict(status="passed" if lint else "not_run"),
        )
        if not lint:
            details.update(check=True, updated_files=[], changed_files=["main.qli"] if failure else [])
        diagnostics = [dict(id="unused_import" if lint else "formatting_required")] if failure else []
        report = dict(format=f"{tool.name}.result", version=1, command="lint" if lint else "fmt",
                      outcome="error" if failure else "ok", result=details, diagnostics=diagnostics)
        return SimpleNamespace(returncode=1 if failure else 0, stdout=json.dumps(report).encode())

    def test_clean_lint_denial_and_format_only_failure_preserve_the_repository(self):
        before = inventory(self.root)
        for deny_lint, change_format in ((False, False), (True, False), (False, True)):
            with self.subTest(deny_lint=deny_lint, change_format=change_format):
                def paired_tool(*args, **kwargs):
                    return self.tool_run(*args, **kwargs, deny_lint=deny_lint, change_format=change_format)

                with patch("check_qleisli_sources.subprocess.run", side_effect=paired_tool):
                    result = audit_maintained(self.root, self.tools, self.kernel, "0.3.1", "qlilint")
                self.assertEqual(result["status"], "failed" if deny_lint or change_format else "passed")
                self.assertEqual(len(result["projects"]), 2)
                self.assertEqual(result["std_probe_native_requests"], 2)
                self.assertEqual([(probe["name"], probe["lint"]["status"], probe["format_check"]["status"])
                                  for probe in result["probes"]],
                                 [("clean", "passed", "passed"), ("denied-warning", "failed", "passed"),
                                  ("format-only", "passed", "failed")])
                for project in result["projects"]:
                    self.assertEqual(project["lint"]["status"], "failed" if deny_lint else "passed")
                    self.assertEqual(project["lint"]["compiler_status"], "passed")
                    self.assertEqual(project["format_check"]["changed_files"], ["main.qli"] if change_format else [])
                self.assertEqual(inventory(self.root), before)

    def test_refuses_uncovered_maintained_source(self):
        (self.root / "examples/orphan.qli").write_text("fn main() -> Bit { 0 }\n")
        with self.assertRaisesRegex(PacketError, "covered by exactly one manifest"):
            maintained_projects(self.root)

    def test_bundled_probe_requires_a_positive_native_request_count(self):
        for requests in (0, None, True):
            with self.subTest(requests=requests):
                def probe_tool(*args, **kwargs):
                    return self.tool_run(*args, **kwargs, native_requests=requests)

                with patch("check_qleisli_sources.subprocess.run", side_effect=probe_tool):
                    with self.assertRaisesRegex(PacketError, "made no native request"):
                        audit_maintained(self.root, self.tools, self.kernel, "0.3.1", "qlilint")

    def test_reference_producer_receives_the_checked_std_identity(self):
        binary = self.tools / "qlirgo"
        std = maintained_projects(self.root)[0]
        env = dict(PATH=str(self.tools), QLEISLI_KERNEL=str(self.kernel))
        with patch("check_qleisli_sources.subprocess.run", side_effect=self.tool_run):
            identity = audit_embedded_std(binary, file_digest(binary), self.kernel, "0.3.1", "0.3.1", env, std)
        self.assertEqual(identity["version"], "0.3.1")
        self.assertEqual(identity["manifest_sha256"], "sha256:" + std["manifest_sha256"])
        self.assertEqual(identity["modules"], [{"name": "std::main",
                                                "sha256": "sha256:" + std["files"]["main.qli"]}])

    def test_refuses_source_changes_by_a_tool(self):
        def rewriting_tool(*args, **kwargs):
            if Path(args[0][0]).name != "qlirgo":
                self.root.joinpath("examples/small/main.qli").write_text("fn main() -> Bit { 1 }\n")
            return self.tool_run(*args, **kwargs)

        with patch("check_qleisli_sources.subprocess.run", side_effect=rewriting_tool):
            with self.assertRaisesRegex(PacketError, "files changed during lint and format"):
                audit_maintained(self.root, self.tools, self.kernel, "0.3.1", "qlilint")

    def test_refuses_the_same_version_with_different_embedded_std_bytes(self):
        def wrong_std_tool(*args, **kwargs):
            return self.tool_run(*args, **kwargs, wrong_std=True)

        with patch("check_qleisli_sources.subprocess.run", side_effect=wrong_std_tool):
            with self.assertRaisesRegex(PacketError, "checked bundled std differs"):
                audit_maintained(self.root, self.tools, self.kernel, "0.3.1", "qlilint")

    def test_candidate_override_changes_only_the_exact_compiler_source(self):
        base_compiler = '[[package]]\nname = "qleisli"\nversion = "0.3.1"\n'
        other = '[[package]]\nname = "other"\nversion = "1.0.0"\n'
        original = base_compiler + 'source = "registry+https://example.com/index"\nchecksum = "a"\n' + other
        linked = base_compiler + other
        validate_linked_lock(original, linked, "0.3.1")
        with self.assertRaisesRegex(PacketError, "unrelated companion dependencies"):
            validate_linked_lock(original, linked.replace('version = "1.0.0"', 'version = "1.0.1"'), "0.3.1")

    def test_pre_publication_lock_must_keep_exact_bytes_and_one_compiler_source(self):
        local = '[[package]]\nname = "qleisli"\nversion = "0.3.1"\n'
        other = '\n[[package]]\nname = "other"\nversion = "1.0.0"\n'
        original = local + other
        validate_linked_lock(original, original, "0.3.1")
        with self.assertRaisesRegex(PacketError, "changed the pre-publication companion lock"):
            validate_linked_lock(original, original + "\n", "0.3.1")
        with self.assertRaisesRegex(PacketError, "changed the pre-publication companion lock"):
            validate_linked_lock(original, original.replace('"1.0.0"', '"1.0.1"'), "0.3.1")
        registry = local + 'source = "registry+https://example.com/index"\nchecksum = "a"\n'
        with self.assertRaisesRegex(PacketError, "unambiguous exact registry dependency"):
            validate_linked_lock(original + registry, original, "0.3.1")
        historical = original.replace('"0.3.1"', '"0.3.0"')
        with self.assertRaisesRegex(PacketError, "exact registry dependency"):
            validate_linked_lock(historical, historical, "0.3.0")

    def test_approved_pair_is_bound_to_the_current_candidate(self):
        commit, tree = "b" * 40, "c" * 40
        companion = dict(commit="d" * 40, lock_sha256="e" * 64, version="0.3.1")
        identity = dict(commit=commit, tree=tree, product_version="0.3.1")
        approval = json.dumps(dict(candidate=identity, companion=companion)).encode()
        with patch("check_qleisli_sources.clean_candidate", return_value=dict(commit=commit, tree=tree, clean=True)), \
                patch("stable_readiness.approved_next_requirements", return_value=approval) as read, \
                patch("stable_readiness.reviewed_next_scope") as scope:
            with patch.dict("os.environ", RELEASE_TRUSTED_BASE="f" * 40, RELEASE_APPROVAL_COMMIT="1" * 40):
                self.assertEqual(selected_pair(self.root, approved_release=True),
                                 ("0.3.1", dict(companion, linter="qlilint")))
                read.assert_called_once_with(self.root, "f" * 40, "1" * 40)
                self.assertEqual(scope.call_args.args[:3], (self.root, commit, approval))
                read.return_value = json.dumps(dict(candidate=dict(identity, tree="2" * 40),
                                                    companion=companion)).encode()
                with self.assertRaisesRegex(PacketError, "different Qleisli candidate"):
                    selected_pair(self.root, approved_release=True)
                read.side_effect = PacketError("missing owner approval")
                with self.assertRaisesRegex(PacketError, "missing owner approval"):
                    selected_pair(self.root, approved_release=True)

    def test_v031_development_audit_uses_its_repository_pin_without_release_approval(self):
        pin_file = self.root / PIN
        pin_file.parent.mkdir(parents=True)
        pin_file.write_bytes((Path(__file__).resolve().parents[1] / PIN).read_bytes())
        with patch("stable_readiness.approved_next_requirements") as approved:
            compiler, pin = selected_pair(self.root)
        approved.assert_not_called()
        self.assertEqual((compiler, pin["version"], pin["linter"]), ("0.3.1", "0.3.1", "qlilint"))


if __name__ == "__main__":
    unittest.main()
