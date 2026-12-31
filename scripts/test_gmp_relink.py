#!/usr/bin/env python3
"""Guard the manual D12 development exercise and keep it separate from packaging.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import errno
from pathlib import Path
import re
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from build_pinned_gmp import BuildError
from gmp_relink_probe import check_isolation, isolation_command, verify_marker
from rehearse_gmp_relink import (CANDIDATE, TREE, MARKER, inspect, patch_init, replace_gmp,
                                select_arguments, select_candidate)

ROOT = Path(__file__).resolve().parents[1]


class RelinkTests(unittest.TestCase):
    def test_v033_dispatch_requires_the_selected_tree_for_all_native_targets(self):
        workflow = (ROOT / ".github/workflows/v033-relink-rehearsal.yml").read_text()
        self.assertEqual(workflow.split("\non:\n")[1].split("\n")[0], "  workflow_dispatch:")
        self.assertIn("permissions:\n  contents: read", workflow)
        for runner, target in (("macos-15", "aarch64-apple-darwin"),
                               ("macos-15-intel", "x86_64-apple-darwin"),
                               ("ubuntu-24.04", "x86_64-unknown-linux-gnu")):
            self.assertIn(f"- runner: {runner}\n            target: {target}\n", workflow)
        self.assertIn('test "$TREE" = "$(git --no-replace-objects rev-parse HEAD^{tree})"', workflow)
        self.assertIn("workflow-commit: " + "$" + "{{ inputs.source_commit }}", workflow)
        self.assertIn("v033-tree: " + "$" + "{{ inputs.source_tree }}", workflow)
        self.assertIn("uses: ./.github/actions/d12-relink", workflow)
        self.assertNotIn("secrets.", workflow)
        self.assertNotIn("unsigned-package-rehearsal", workflow)
        action = (ROOT / ".github/actions/d12-relink/action.yml").read_text()
        for op in ("==", "!="):
            self.assertIn(f"if: inputs.v033-tree {op} ''", action)
        self.assertIn('--v033-commit "$GITHUB_SHA" --v033-tree "$V033_TREE"', action)

    def test_versioned_relink_requires_its_own_pinned_pair(self):
        workflow = (ROOT / ".github/workflows/v034-relink-rehearsal.yml").read_text()
        legacy = (ROOT / ".github/workflows/v033-relink-rehearsal.yml").read_text()
        self.assertEqual(workflow.split("strategy:")[1].split("steps:")[0],
                         legacy.split("strategy:")[1].split("steps:")[0])
        self.assertIn("candidate-version: ${{ inputs.product_version }}", workflow)
        self.assertIn("candidate-tree: ${{ inputs.source_tree }}", workflow)
        action = (ROOT / ".github/actions/d12-relink/action.yml").read_text()
        self.assertIn('test -z "$V034_TREE"', action)
        self.assertIn('--v034-commit "$GITHUB_SHA" --v034-tree "$V034_TREE"', action)
        self.assertIn('test -z "$V033_TREE$V034_TREE"', action)
        self.assertIn('"--$profile-commit" "$GITHUB_SHA" "--$profile-tree" "$TREE"', action)

    @patch("rehearse_gmp_relink.git")
    def test_relink_cannot_mix_or_drop_versioned_arguments(self, git):
        commit, tree = "a" * 40, "b" * 40
        opts = dict(source=ROOT, v033_commit=None, v033_tree=None, v034_commit=None, v034_tree=None,
                    v035_commit=None, v035_tree=None, v036_commit=None, v036_tree=None)
        for profile, version in (("v035", "0.3.5"), ("v036", "0.3.6")):
            pair = {profile + "_commit": commit, profile + "_tree": tree}
            selected = opts | pair
            manifest = f'[package]\nname="qleisli"\nversion="{version}"\npublish=false\n'
            git.side_effect = (commit.encode(), tree.encode(), b"", manifest.encode())
            self.assertEqual(select_arguments(SimpleNamespace(**selected)).version, version)
            other = "v035" if profile == "v036" else "v036"
            for change in (dict(v033_commit=commit), dict(v034_tree=tree), {other + "_commit": commit},
                           {profile + "_commit": None}, {profile + "_tree": None}):
                with self.subTest(profile=profile, change=change), self.assertRaises(BuildError):
                    select_arguments(SimpleNamespace(**(selected | change)))
        for version in ("0.3.5", "0.3.6", "v0.3.5"):
            with self.assertRaises(BuildError):
                select_candidate(ROOT, None, None, version=version)

    @patch("rehearse_gmp_relink.git")
    def test_explicit_selection_requires_both_ids_a_clean_checkout_and_the_product(self, git):
        commit, tree = "a" * 40, "b" * 40

        def checkout(head=commit, content=tree, status=b"", version="0.3.3", publish="false"):
            manifest = f'[package]\nname="qleisli"\nversion="{version}"\npublish={publish}\n'
            git.side_effect = (head.encode(), content.encode(), status, manifest.encode())

        checkout()
        selected = select_candidate(ROOT, commit, tree)
        self.assertEqual((selected.commit, selected.tree, selected.version), (commit, tree, "0.3.3"))
        checkout(version="0.3.4")
        selected = select_candidate(ROOT, commit, tree, version="0.3.4")
        self.assertEqual((selected.commit, selected.tree, selected.version), (commit, tree, "0.3.4"))
        checkout()
        with self.assertRaises(BuildError):
            select_candidate(ROOT, commit, tree, version="0.3.4")
        with self.assertRaises(BuildError):
            select_candidate(ROOT, None, None, version="0.3.4")
        for ids in [(commit, None), (None, tree), ("", ""), ("main", tree), (commit, "b" * 39)]:
            with self.subTest(ids=ids), self.assertRaises(BuildError):
                select_candidate(ROOT, *ids)
        for bad in (dict(head="0" * 40), dict(content="0" * 40), dict(status=b" M Cargo.lock"),
                    dict(version="0.3.2"), dict(publish="true")):
            checkout(**bad)
            with self.subTest(bad=bad), self.assertRaises(BuildError):
                select_candidate(ROOT, commit, tree)
        checkout()
        with self.assertRaises(BuildError):
            select_candidate(ROOT, None, None)
        checkout(CANDIDATE, TREE, version="0.3.2")
        legacy = select_candidate(ROOT, None, None)
        self.assertEqual((legacy.commit, legacy.tree, legacy.version), (CANDIDATE, TREE, "0.3.2"))

    def test_controller_and_package_jobs_are_mutually_exclusive_and_manual(self):
        for platform, runner, target in [("macos-intel", "macos-15-intel", "x86_64-apple-darwin"),
                                         ("linux", "ubuntu-24.04", "x86_64-unknown-linux-gnu")]:
            text = (ROOT / f".github/workflows/unsigned-package-{platform}.yml").read_text()
            header, jobs = text.split("\njobs:\n")
            self.assertEqual(re.findall(r"(?m)^  ([a-z_]+):$", header.split("\non:\n")[1].split("\n\n")[0]),
                             ["workflow_dispatch"])
            self.assertIn("type: boolean\n        default: false", header)
            self.assertIn("permissions:\n  contents: read", header)
            package, dev = jobs.split("\n  d12-relink:\n")
            for block, flag in ((package, "!inputs.d12_relink"), (dev, "inputs.d12_relink")):
                self.assertIn(f"if: github.repository == 'MGYamada/Qleisli' && {flag}\n", block)
                self.assertIn(f"runs-on: {runner}\n", block)
                self.assertIn(f"target: {target}\n", block)
                self.assertIn("persist-credentials: false", block)
            self.assertIn("uses: ./.github/actions/d12-relink", dev)
            self.assertIn("workflow-commit: " + "$" + "{{ inputs.source_commit }}", dev)
            self.assertNotIn("unsigned-package-rehearsal", dev)
            self.assertNotIn("secrets.", dev)

    def test_action_binds_source_and_retains_only_review_outputs(self):
        text = (ROOT / ".github/actions/d12-relink/action.yml").read_text()
        self.assertIn(f"ref: {CANDIDATE}\n", text)
        for actual in ("$GITHUB_SHA", "$GITHUB_WORKFLOW_SHA", "$(git rev-parse HEAD)"):
            self.assertIn(f'test "$EXPECTED" = "{actual}"', text)
        self.assertIn("cargo vendor --locked --versioned-dirs", text)
        self.assertIn("test -s \"$D12_WORK/results/relink.json\"", text)
        self.assertNotIn("secrets.", text)
        self.assertNotIn("development-macos-pair-", text)
        self.assertEqual([line.strip().split("}}/")[-1] for line in text.splitlines() if "}}/" in line],
                         ["context.txt", "results/"])

    def test_patch_has_an_opt_in_marker_and_rejects_layout_changes(self):
        source = '#include "gmp-impl.h"\n  SIZ (x) = 0;\n'
        patched = patch_init(source)
        self.assertIn('getenv ("QL_D12_TRACE")', patched)
        self.assertIn(MARKER, patched.encode())
        self.assertIn("program_invocation_short_name", patched)
        self.assertIn("getprogname ()", patched)
        for wrong in ("", source + source, source.replace("x", "y")):
            with self.assertRaises(BuildError):
                patch_init(wrong)

    def test_both_linux_gmp_references_are_replaced(self):
        for mac, count in [(True, 1), (False, 2)]:
            flags = '"-lgmp"' + ('\n"-lLean"\n"-lgmp"' if not mac else "")
            modified = replace_gmp(flags, "/lib/libgmp.a", mac)
            self.assertEqual(modified.count('"/lib/libgmp.a"'), count)
            self.assertNotIn('"-lgmp"', modified)
            for wrong in (flags + '\n"-lgmp"', flags + '\n"/tmp/libgmp.so"', ""):
                with self.assertRaises(BuildError):
                    replace_gmp(wrong, "/lib/libgmp.a", mac)

    def test_link_map_cannot_hide_an_extra_library(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            image, link_map = work / "cli", work / "cli.map"
            library = work / "libgmp.a"
            image.write_bytes(MARKER)
            link_map.write_text(f"{library}(init.o)\n/tmp/libgmp.a(init.o)\n")
            with self.assertRaisesRegex(BuildError, "unexpected GMP links"):
                inspect(image, link_map, library, None, work)
            link_map.write_text(f"{library}(init.o)\n")
            image.write_bytes(b"no marker")
            with self.assertRaisesRegex(BuildError, "no diagnostic GMP"):
                inspect(image, link_map, library, None, work)

    def test_no_trace_credit_for_a_different_program_or_changed_result(self):
        def run(stderr=b"", stdout=b"same", code=0):
            return subprocess.CompletedProcess([], code, stdout, stderr)
        marker = b"QL-D12:qleisli:mpz_init\n"
        self.assertEqual(verify_marker("qleisli", run(), run(marker * 2))["count"], 2)
        for wrong in [run(), run(marker.replace(b"qleisli", b"qleisli-kernel")), run(marker, b"other"),
                      run(marker, code=1), run(marker + b"unexpected\n")]:
            with self.assertRaises(BuildError):
                verify_marker("qleisli", run(), wrong)

    @patch("gmp_relink_probe.os.getuid", return_value=1001)
    @patch("gmp_relink_probe.socket.if_nameindex", return_value=[(1, "lo")])
    @patch("gmp_relink_probe.socket.create_connection")
    def test_offline_check_requires_denial_and_an_isolated_namespace(self, connect, interfaces, _uid):
        connect.side_effect = PermissionError()
        check_isolation(1234, True)
        connect.side_effect = OSError(errno.ENETUNREACH, "offline")
        check_isolation(1234, False)
        connect.side_effect = ConnectionRefusedError()
        with self.assertRaises(BuildError):
            check_isolation(1234, False)
        interfaces.return_value.append((2, "eth0"))
        with self.assertRaises(BuildError):
            check_isolation(1234, False)
        linux = isolation_command("replay", [], 1234, False, "python")
        self.assertLess(linux.index("--no-new-privs"), linux.index("python"))
        self.assertIn("--net", linux)


if __name__ == "__main__":
    unittest.main()
