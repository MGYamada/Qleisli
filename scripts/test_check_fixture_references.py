"""Small retention regressions, including orphan cycles and immutable Git reads.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import json
import hashlib
import contextlib
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check_fixture_references as check


class ReferenceGraph(unittest.TestCase):
    def missing(self, contents, fixtures):
        paths = set(contents) | set(fixtures)
        return set(fixtures) - check.reachability(contents, paths)

    def test_real_test_literal_retains_input_but_not_unrelated_neighbor(self):
        source = 'include_str!("fixtures/probe/input.qirf")'
        fixtures = {"tests/fixtures/probe/input.qirf", "tests/fixtures/probe/orphan.txt"}
        self.assertEqual(self.missing({"tests/probe.rs": source}, fixtures),
                         {"tests/fixtures/probe/orphan.txt"})

    def test_source_project_directory_does_not_admit_extra_log(self):
        contents = {"tests/probe.rs": 'check_project("tests/fixtures/probe/project")'}
        files = {"tests/fixtures/probe/project/main.qli",
                 "tests/fixtures/probe/project/Qargo.toml",
                 "tests/fixtures/probe/project/unrelated.log"}
        self.assertEqual(self.missing(contents, files), {"tests/fixtures/probe/project/unrelated.log"})

    def test_fixture_root_inventory_is_not_a_blanket_reference(self):
        contents = {"scripts/count.py": 'ROOT = "tests/fixtures"; pattern = "*"'}
        self.assertEqual(self.missing(contents, {"tests/fixtures/probe/orphan.json"}),
                         {"tests/fixtures/probe/orphan.json"})

    def test_single_component_glob_cannot_admit_nested_neighbor(self):
        contents = {"scripts/read.py": 'load("tests/fixtures/probe/{case}.json")'}
        files = {"tests/fixtures/probe/input.json", "tests/fixtures/probe/nested/orphan.json"}
        self.assertEqual(self.missing(contents, files), {"tests/fixtures/probe/nested/orphan.json"})
        self.assertTrue(check.glob_match("probe/nested/input.json", "probe/**/*.json"))
        self.assertTrue(check.glob_match("probe/input.json", "probe/**/*.json"))

    def test_inspector_and_its_synthetic_graph_tests_cannot_grant_references(self):
        path = "tests/fixtures/probe/orphan.json"
        for name in ["scripts/check_fixture_references.py", "scripts/test_check_fixture_references.py"]:
            self.assertEqual(self.missing({name: f'synthetic_path = "{path}"'}, {path}), {path})

    def test_repeated_pattern_resolves_each_actual_snapshot_afresh(self):
        contents = {'scripts/read.py': 'read("tests/fixtures/probe/*.qli")'}
        for selected in ('first', 'second', 'first'):
            source = f'tests/fixtures/probe/{selected}.qli'
            orphan = f'tests/fixtures/probe/{selected}.json'
            self.assertEqual(self.missing(contents, {source, orphan}), {orphan})

    def test_long_strings_and_path_objects_keep_complete_glob_semantics(self):
        path = 'tests/fixtures/' + 'x' * 5000 + '/input.qli'
        self.assertTrue(check.glob_match(path, 'tests/fixtures/*/input.qli'))
        self.assertTrue(check.glob_match(check.PurePosixPath(path), check.PurePosixPath(path)))
        self.assertFalse(check.glob_match(path, 'tests/fixtures/*/nested/input.qli'))

    def test_unhashable_string_subclasses_retain_ordinary_path_matching(self):
        class PathString(str):
            __hash__ = None

        path = PathString('tests/fixtures/probe/input.qli')
        pattern = PathString('tests/fixtures/probe/*.qli')
        self.assertTrue(check.glob_match(path, pattern))
        self.assertFalse(check.glob_match(path, PathString('tests/fixtures/other/*.qli')))

    def test_reachable_manifest_retains_relative_member_transitively(self):
        manifest = "tests/fixtures/probe/packet.json"
        contents = {"scripts/inspect.py": f'load("{manifest}")',
                    manifest: json.dumps({"next": "nested/index.json"}),
                    "tests/fixtures/probe/nested/index.json": json.dumps({"file": "input.bin"})}
        files = {manifest, "tests/fixtures/probe/nested/index.json", "tests/fixtures/probe/nested/input.bin"}
        self.assertFalse(self.missing(contents, files))

    def test_unrooted_manifest_cycle_and_self_declared_approval_reject(self):
        a, b = "tests/fixtures/probe/a.json", "tests/fixtures/probe/b.json"
        contents = {a: json.dumps({"file": "b.json", "reviewed_by_human": True}),
                    b: json.dumps({"file": "a.json", "input": "unused.bin"})}
        self.assertEqual(self.missing(contents, {a, b, "tests/fixtures/probe/unused.bin"}),
                         {a, b, "tests/fixtures/probe/unused.bin"})

    def test_rooted_manifest_cannot_retain_escaping_path(self):
        manifest = "tests/fixtures/probe/index.json"
        contents = {"scripts/read.py": f'load("{manifest}")',
                    manifest: json.dumps({"file": "../other/unused.bin"})}
        self.assertEqual(self.missing(contents, {manifest, "tests/fixtures/other/unused.bin"}),
                         {"tests/fixtures/other/unused.bin"})

    def test_archive_inventory_does_not_admit_unlisted_current_source(self):
        manifest = "tests/fixtures/probe/history.archive.json"
        contents = {"scripts/check_fixture_archives.py": 'inspect_archives()',
                    manifest: json.dumps({"prefix": "tests/fixtures/probe/old",
                                          "archive": "tests/fixtures/probe/history.tar.gz",
                                          "entries": {"tests/fixtures/probe/old/removed.txt": {}}})}
        files = {manifest, "tests/fixtures/probe/history.tar.gz", "tests/fixtures/probe/old/unlisted.qli"}
        self.assertEqual(self.missing(contents, files), {"tests/fixtures/probe/old/unlisted.qli"})

    def test_authoring_session_retains_attempt_and_diagnostic_without_execution(self):
        session = "tests/fixtures/authoring_sessions/probe/session.json"
        contents = {"scripts/check_authoring_sessions.py": 'inspect_sessions()',
                    session: json.dumps({"context": "context.json", "attempts": [
                        {"id": "attempt-01", "sha256": {"main.qli": "hash"},
                         "observations": ["first.json"]}]}),
                    "tests/fixtures/authoring_sessions/probe/first.json":
                        json.dumps({"command": ["never-run-this"]})}
        files = {session, "tests/fixtures/authoring_sessions/probe/context.json",
                 "tests/fixtures/authoring_sessions/probe/attempt-01/main.qli",
                 "tests/fixtures/authoring_sessions/probe/attempt-01/Qargo.toml",
                 "tests/fixtures/authoring_sessions/probe/first.json"}
        self.assertFalse(self.missing(contents, files))

    def test_duplicate_json_cannot_grant_transitive_references(self):
        manifest = "tests/fixtures/probe/index.json"
        contents = {"scripts/read.py": f'load("{manifest}")',
                    manifest: '{"file":"first.bin","file":"second.bin"}'}
        files = {manifest, "tests/fixtures/probe/first.bin", "tests/fixtures/probe/second.bin"}
        self.assertEqual(self.missing(contents, files), files - {manifest})


class RetainedSourceGraph(unittest.TestCase):
    def example(self):
        prefix = "tests/fixtures/authoring_sessions/"
        source = "use std::quantum::h;\n"
        session = dict(format=1, kind="informed_first_attempt", source_records=[dict(id="related-01", sha256={
            "examples/probe.qli": hashlib.sha256(source.encode()).hexdigest()})])
        session_text = json.dumps(session)
        entry = dict(kind="source_record", session="probe/session.json", id="related-01", path="examples/probe.qli",
                     session_sha256=hashlib.sha256(session_text.encode()).hexdigest(), sha256=hashlib.sha256(source.encode()).hexdigest(),
                     git_commit="a" * 40, git_blob=hashlib.sha1(b"blob " + str(len(source.encode())).encode() + b"\0" + source.encode()).hexdigest())
        copy = prefix + "retained-source-records-v1/probe/related-01/examples/probe.qli.txt"
        contents = {"scripts/check_authoring_sessions.py": "inspect_sessions()",
                    check.RETAINED_INDEX: json.dumps(dict(format=1, entries=[entry])),
                    prefix + "probe/session.json": session_text, copy: source}
        return contents, copy, entry

    def test_validated_fixed_index_retains_exact_source_bytes_only(self):
        contents, copy, _ = self.example()
        paths = set(contents)
        self.assertIn(copy, check.reachability(contents, paths))
        orphan = "tests/fixtures/authoring_sessions/other/unrelated.txt"
        self.assertNotIn(orphan, check.reachability(contents, paths | {orphan}))

    def test_retained_source_bytes_are_inert_not_transitive_consumers(self):
        contents, copy, entry = self.example()
        neighbor = "tests/fixtures/authoring_sessions/other/unrelated.txt"
        source = 'load("' + neighbor + '")\n'
        contents[copy] = source
        session_name = "tests/fixtures/authoring_sessions/probe/session.json"
        session = json.loads(contents[session_name])
        entry["sha256"] = hashlib.sha256(source.encode()).hexdigest()
        session["source_records"][0]["sha256"][entry["path"]] = entry["sha256"]
        contents[session_name] = json.dumps(session)
        entry["session_sha256"] = hashlib.sha256(contents[session_name].encode()).hexdigest()
        entry["git_blob"] = hashlib.sha1(b"blob " + str(len(source.encode())).encode() + b"\0" + source.encode()).hexdigest()
        contents[check.RETAINED_INDEX] = json.dumps(dict(format=1, entries=[entry]))
        reached = check.reachability(contents, set(contents) | {neighbor})
        self.assertIn(copy, reached)
        self.assertNotIn(neighbor, reached)

    def test_directory_link_without_valid_index_cannot_retain_copy(self):
        contents, copy, _ = self.example()
        contents.pop(check.RETAINED_INDEX)
        contents["scripts/check_authoring_sessions.py"] = 'load("tests/fixtures/authoring_sessions/retained-source-records-v1")'
        self.assertNotIn(copy, check.reachability(contents, set(contents)))

    def test_wrong_bytes_or_path_or_class_cannot_grant_archive_references(self):
        for field, value in [("path", "../outside.qli"), ("path", "examples/other.qli"), ("kind", "attempt"),
                             ("sha256", "0" * 64), ("session_sha256", "0" * 64), ("git_blob", "0" * 40)]:
            with self.subTest(field=field, value=value):
                contents, copy, entry = self.example()
                entry[field] = value
                contents[check.RETAINED_INDEX] = json.dumps(dict(format=1, entries=[entry]))
                self.assertNotIn(copy, check.reachability(contents, set(contents)))
        contents, copy, _ = self.example()
        contents[copy] = "changed"
        self.assertNotIn(copy, check.reachability(contents, set(contents)))

    def test_unknown_candidate_path_field_cannot_root_neighbor(self):
        contents, copy, entry = self.example()
        neighbor = "tests/fixtures/authoring_sessions/other/unrelated.txt"
        entry["retained_path"] = neighbor
        contents[check.RETAINED_INDEX] = json.dumps(dict(format=1, entries=[entry]))
        reached = check.reachability(contents, set(contents) | {neighbor})
        self.assertNotIn(copy, reached)
        self.assertNotIn(neighbor, reached)

    def test_extra_archive_member_and_unrooted_reader_do_not_grant_reachability(self):
        contents, copy, _ = self.example()
        extra = check.RETAINED_PREFIX + "unrelated.qli.txt"
        reached = check.reachability(contents, set(contents) | {extra})
        self.assertNotIn(copy, reached)
        self.assertNotIn(extra, reached)
        contents.pop("scripts/check_authoring_sessions.py")
        self.assertNotIn(copy, check.reachability(contents, set(contents)))


class GitInspection(unittest.TestCase):
    def test_manual_input_normalization_preserves_reference_inspection_and_release_base(self):
        head, previous = "a" * 40, "b" * 40
        with tempfile.TemporaryDirectory() as directory:
            event = Path(directory) / "event.json"
            environment = dict(GITHUB_ACTIONS="true", GITHUB_EVENT_PATH=str(event),
                               GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_SHA=head,
                               GITHUB_REF="refs/heads/main", GITHUB_REPOSITORY="owner/repo")
            # Isolate this second reader from the PR-size reader so neither can
            # conceal a regression in the other's handling of GitHub null.
            with (patch.object(check, "hosted_context", return_value={"checkout_sha": head}),
                  patch.dict(os.environ, environment, clear=True)):
                for inputs, expected in (({}, None), ({"inputs": None}, None),
                                         ({"inputs": {}}, None),
                                         ({"inputs": {"release_base": ""}}, None),
                                         ({"inputs": {"release_base": previous}}, previous)):
                    event.write_text(json.dumps({"repository": {"full_name": "owner/repo"}, **inputs}))
                    output = io.StringIO()
                    with (self.subTest(inputs=inputs), contextlib.redirect_stdout(output),
                          patch.object(check, "inspect", return_value={"status": "forbidden"}) as inspect):
                        self.assertEqual(check.main(["--hosted"]), 1)
                        inspect.assert_called_once_with(check.ROOT, check.BASELINE, head, expected)
                    self.assertEqual(json.loads(output.getvalue())["status"], "forbidden")
                for inputs in ([], "", 0, False, ["release_base"], previous, 307, True):
                    event.write_text(json.dumps({"inputs": inputs}))
                    output = io.StringIO()
                    with (self.subTest(inputs=inputs), contextlib.redirect_stdout(output),
                          patch.object(check, "inspect") as inspect):
                        self.assertEqual(check.main(["--hosted"]), 1)
                        inspect.assert_not_called()
                    report = json.loads(output.getvalue())
                    self.assertEqual(report["status"], "error")
                    self.assertIn("workflow inputs", report["reason"])

    def test_hosted_reference_gate_precedes_validation_selection(self):
        workflow = (check.ROOT / ".github/workflows/ci.yml").read_text()
        changes = workflow.split("  changes:\n")[1].split("  check-rust:\n")[0]
        self.assertLess(changes.index("scripts/check_fixture_references.py --hosted"),
                        changes.index("id: select"))
        from ci_source_checks import plan
        self.assertIn(["python3", "scripts/test_check_fixture_references.py"], plan("ci-preflight"))

    def test_exact_commit_rejects_orphan_and_ignores_later_working_claim(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.DEVNULL).decode().strip()
            git("init", "--quiet")
            git("config", "user.name", "Fixture test")
            git("config", "user.email", "fixture@example.invalid")
            (root / "scripts").mkdir()
            consumer = root / "scripts/read.py"
            consumer.write_text("# No fixture consumed yet.\n")
            git("add", "."); git("commit", "--quiet", "-m", "baseline")
            base = git("rev-parse", "HEAD")
            fixture = root / "tests/fixtures/probe/input.bin"
            fixture.parent.mkdir(parents=True)
            fixture.write_bytes(b"small\0input")
            git("add", "."); git("commit", "--quiet", "-m", "orphan")
            orphan = git("rev-parse", "HEAD")
            consumer.write_text('read("tests/fixtures/probe/input.bin")\n')
            refused = check.inspect(root, base, orphan)
            self.assertEqual(refused["unreferenced"], ["tests/fixtures/probe/input.bin"])
            git("add", "."); git("commit", "--quiet", "-m", "actual reference")
            accepted = check.inspect(root, base, git("rev-parse", "HEAD"))
            self.assertEqual(accepted["status"], "allowed")
            self.assertEqual(accepted["new_fixtures"], 1)
            self.assertEqual(check.inspect(root, base, base)["new_fixtures"], 0)

    def test_reintroduced_historical_orphan_is_a_new_event_addition(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.DEVNULL).decode().strip()
            git("init", "--quiet")
            git("config", "user.name", "Fixture test")
            git("config", "user.email", "fixture@example.invalid")
            fixture = root / "tests/fixtures/probe/old.log"
            fixture.parent.mkdir(parents=True)
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "historical baseline")
            base = git("rev-parse", "HEAD")
            fixture.unlink()
            git("add", "."); git("commit", "--quiet", "-m", "removed history")
            previous = git("rev-parse", "HEAD")
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "unreferenced reintroduction")
            result = check.inspect(root, base, git("rev-parse", "HEAD"), previous)
            self.assertEqual(result["unreferenced"], ["tests/fixtures/probe/old.log"])
            self.assertEqual(result["change_base"], previous)

    def test_new_branch_and_tag_check_reintroductions_before_the_head_parent(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root,
                                               stderr=subprocess.DEVNULL).decode().strip()
            git("init", "--quiet")
            git("config", "user.name", "Fixture test")
            git("config", "user.email", "fixture@example.invalid")
            fixture = root / "tests/fixtures/probe/old.log"
            fixture.parent.mkdir(parents=True)
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "reviewed baseline")
            base = git("rev-parse", "HEAD")
            fixture.unlink()
            git("add", "."); git("commit", "--quiet", "-m", "removed history")
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "reintroduced orphan")
            (root / "unrelated.txt").write_text("new head is not the reintroduction")
            git("add", "."); git("commit", "--quiet", "-m", "later unrelated commit")
            head = git("rev-parse", "HEAD")
            event = root / "event.json"
            event.write_text(json.dumps({"before": "0" * 40,
                                         "repository": {"full_name": "owner/repo"}}))
            for ref in ("refs/heads/new-branch", "refs/tags/v-test"):
                with self.subTest(ref=ref):
                    environment = dict(GITHUB_ACTIONS="true", GITHUB_EVENT_PATH=str(event),
                                       GITHUB_EVENT_NAME="push", GITHUB_SHA=head,
                                       GITHUB_REF=ref, GITHUB_REPOSITORY="owner/repo")
                    output = io.StringIO()
                    with (patch.object(check, "ROOT", root), patch.object(check, "BASELINE", base),
                          patch.dict(os.environ, environment), contextlib.redirect_stdout(output)):
                        self.assertEqual(check.main(["--hosted"]), 1)
                    report = json.loads(output.getvalue())
                    self.assertEqual(report["status"], "forbidden")
                    self.assertEqual(report["unreferenced"], ["tests/fixtures/probe/old.log"])
            # A real committed consumer repairs the defect on the same history.
            (root / "scripts").mkdir()
            (root / "scripts/read.py").write_text('read("tests/fixtures/probe/old.log")\n')
            git("add", "."); git("commit", "--quiet", "-m", "retained consumer")
            self.assertEqual(check.inspect(root, base, git("rev-parse", "HEAD"))["status"], "allowed")

    def test_forced_push_without_its_previous_commit_is_inspected_like_a_new_ref(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root,
                                               stderr=subprocess.DEVNULL).decode().strip()
            git("init", "--quiet")
            git("config", "user.name", "Fixture test")
            git("config", "user.email", "fixture@example.invalid")
            fixture = root / "tests/fixtures/probe/old.log"
            fixture.parent.mkdir(parents=True)
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "reviewed baseline")
            base = git("rev-parse", "HEAD")
            fixture.unlink()
            git("add", "."); git("commit", "--quiet", "-m", "removed history")
            removed = git("rev-parse", "HEAD")
            fixture.write_text("historical log")
            git("add", "."); git("commit", "--quiet", "-m", "reintroduced orphan")
            head = git("rev-parse", "HEAD")
            discarded = "1" * 40  # the rewritten previous tip is absent from the checkout
            event = root / "event.json"
            environment = dict(GITHUB_ACTIONS="true", GITHUB_EVENT_PATH=str(event),
                               GITHUB_EVENT_NAME="push", GITHUB_SHA=head,
                               GITHUB_REF="refs/heads/topic", GITHUB_REPOSITORY="owner/repo")
            def run(before, **fields):
                event.write_text(json.dumps({"before": before, **fields,
                                             "repository": {"full_name": "owner/repo"}}))
                output = io.StringIO()
                with (patch.object(check, "ROOT", root), patch.object(check, "BASELINE", base),
                      patch.dict(os.environ, environment), contextlib.redirect_stdout(output)):
                    code = check.main(["--hosted"])
                return code, json.loads(output.getvalue())
            # The forced push is still inspected, and its reintroduction still rejects.
            code, report = run(discarded, forced=True)
            self.assertEqual((code, report["status"]), (1, "forbidden"))
            self.assertEqual(report["unreferenced"], ["tests/fixtures/probe/old.log"])
            self.assertIsNone(report["change_base"])
            # Only a forced push may lose its previous commit; anything else fails closed.
            for fields in ({}, {"forced": False}, {"forced": "true"}, {"forced": 1}):
                with self.subTest(fields=fields):
                    code, report = run(discarded, **fields)
                    self.assertEqual((code, report["status"]), (1, "error"))
            # A forced push whose previous commit is present keeps that exact change base.
            code, report = run(removed, forced=True)
            self.assertEqual((report["status"], report["change_base"]), ("forbidden", removed))
            (root / "scripts").mkdir()
            (root / "scripts/read.py").write_text('read("tests/fixtures/probe/old.log")\n')
            git("add", "."); git("commit", "--quiet", "-m", "retained consumer")
            environment["GITHUB_SHA"] = git("rev-parse", "HEAD")
            code, report = run(discarded, forced=True)
            self.assertEqual((code, report["status"]), (0, "allowed"))

    def test_merge_does_not_reclassify_unchanged_baseline_files_as_additions(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root,
                                               stderr=subprocess.DEVNULL).decode().strip()
            git("init", "--quiet")
            git("config", "user.name", "Fixture test")
            git("config", "user.email", "fixture@example.invalid")
            (root / "initial.txt").write_text("initial")
            git("add", "."); git("commit", "--quiet", "-m", "initial")
            main = git("branch", "--show-current")
            git("checkout", "--quiet", "-b", "side")
            (root / "side.txt").write_text("unrelated side change")
            git("add", "."); git("commit", "--quiet", "-m", "side")
            git("checkout", "--quiet", main)
            fixture = root / "tests/fixtures/probe/old.log"
            fixture.parent.mkdir(parents=True)
            fixture.write_text("reviewed historical record")
            git("add", "."); git("commit", "--quiet", "-m", "reviewed baseline")
            base = git("rev-parse", "HEAD")
            # The reviewed base is reached through the second merge parent.
            git("checkout", "--quiet", "side")
            git("merge", "--quiet", "--no-ff", main, "-m", "integrate reviewed main")
            report = check.inspect(root, base, git("rev-parse", "HEAD"))
            self.assertEqual(report["status"], "allowed")
            self.assertEqual(report["new_fixtures"], 0)


class CurrentMetadataGitSnapshot(unittest.TestCase):
    def test_committed_current_view_keeps_exact_edges_despite_later_checkout_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(['git', *args], cwd=root,
                    stderr=subprocess.DEVNULL).decode().strip()
            git('init', '--quiet')
            git('config', 'user.name', 'Fixture test')
            git('config', 'user.email', 'fixture@example.invalid')
            (root / 'scripts').mkdir()
            name = check.current_metadata.COVERAGE
            (root / 'scripts/read.py').write_text('read("' + name + '")\n')
            git('add', '.'); git('commit', '--quiet', '-m', 'baseline consumer')
            base = git('rev-parse', 'HEAD')
            used = 'tests/fixtures/current-metadata/used.bin'
            orphan = 'tests/fixtures/current-metadata/orphan.bin'
            for relative in (used, orphan):
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b'unchanged fixture\0')
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            raw = json.dumps({'input': used}).encode()
            path.write_bytes(check.current_metadata.encode_bytes(name, raw))
            git('add', '.'); git('commit', '--quiet', '-m', 'current compressed view')
            head = git('rev-parse', 'HEAD')
            # This later malformed checkout cannot replace the committed blob.
            path.write_bytes(b'not XZ; do not read from checkout')
            contents, _ = check.snapshot(root, head)
            self.assertEqual(contents[name].encode(), raw)
            result = check.inspect(root, base, head)
            self.assertEqual(result['unreferenced'], [orphan])
            git('add', '.'); git('commit', '--quiet', '-m', 'malformed current container')
            with self.assertRaisesRegex(ValueError, 'XZ'):
                check.snapshot(root, git('rev-parse', 'HEAD'))

    def snapshot(self, stored, *, size=None, name=None, other_paths=()):
        name = name or check.current_metadata.INVENTORY
        root_source = 'scripts/current_reader.py'
        source = ('read("' + name + '")\n').encode()
        blobs = [(root_source, '1' * 40, source), (name, '2' * 40, stored)]
        blobs.extend((path, f'{index + 3:040x}', b'old current view')
                     for index, path in enumerate(other_paths))
        tree = b''.join(('100644 blob ' + oid + ' ' + str(
            len(raw) if path != name or size is None else size) + '\t' + path).encode() + b'\0'
            for path, oid, raw in blobs)
        reply = b''.join((oid + ' blob ' + str(len(raw)) + '\n').encode() + raw + b'\n'
                         for _, oid, raw in blobs)
        with patch.object(check, 'git', return_value=tree), \
             patch.object(check.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, reply)) as batch:
            result = check.snapshot(Path('/unused-current-metadata-checkout'), '3' * 40)
        self.assertEqual(batch.call_count, 1)
        return result

    def test_exact_git_container_retains_nested_fixture_edges_without_generic_archive_scan(self):
        name = check.current_metadata.INVENTORY
        used = 'tests/fixtures/current-metadata/used.bin'
        orphan = 'tests/fixtures/current-metadata/orphan.bin'
        # Escaped slash must be interpreted as JSON, not a quoted-string regex.
        raw = ('{"input":"' + used.replace('/', '\\/') + '"}\n').encode()
        stored = check.current_metadata.encode_bytes(name, raw)
        contents, paths = self.snapshot(stored)
        self.assertEqual(contents[name].encode(), raw)
        reached = check.reachability(contents, paths | {used, orphan})
        self.assertIn(name, reached)
        self.assertIn(used, reached)
        self.assertNotIn(orphan, reached)

    def test_unlisted_compressed_blob_is_not_decoded_as_a_manifest(self):
        used = 'tests/fixtures/current-metadata/used.bin'
        stored = check.current_metadata.encode_bytes(check.current_metadata.INVENTORY,
            json.dumps({'input': used}).encode())
        for suffix in ('.json.gz', '.json.xz'):
            unknown = 'tests/fixtures/current-metadata/unlisted' + suffix
            source = ('read("' + unknown + '")\n').encode()
            tree = (f'100644 blob {"1" * 40} {len(source)}\tscripts/read.py\0'
                    f'100644 blob {"2" * 40} {len(stored)}\t{unknown}\0').encode()
            reply = (f'{"1" * 40} blob {len(source)}\n').encode() + source + b'\n'
            with self.subTest(suffix=suffix), \
                 patch.object(check, 'git', return_value=tree), \
                 patch.object(check.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, reply)):
                contents, paths = check.snapshot(Path('/unused-checkout'), '3' * 40)
            self.assertNotIn(unknown, contents)
            self.assertNotIn(used, check.reachability(contents, paths | {used}))

    def test_duplicate_current_keys_at_top_level_and_nested_stop_snapshot(self):
        for raw in (b'{"same": 1, "same": 2}',
                    b'{"nested": {"same": 1, "same": 2}}'):
            # Bypass the production writer, which must reject these inputs too.
            stored = check.current_metadata.lzma.compress(raw,
                format=check.current_metadata.lzma.FORMAT_XZ,
                check=check.current_metadata.lzma.CHECK_CRC64,
                filters=[{'id': check.current_metadata.lzma.FILTER_LZMA2, 'dict_size': 4 * 1024 * 1024}])
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, 'duplicate'):
                self.snapshot(stored)

    def test_current_container_corruption_and_nonobject_stop_snapshot(self):
        name = check.current_metadata.INVENTORY
        stored = check.current_metadata.encode_bytes(name, b'{"input":"not-a-command"}\n')
        for raw in (stored[:-1], stored + b'\0', stored + stored):
            with self.subTest(raw=raw[:10]), self.assertRaises(ValueError):
                self.snapshot(raw)
        nonobject = check.current_metadata.lzma.compress(b'[]\n',
            format=check.current_metadata.lzma.FORMAT_XZ,
            check=check.current_metadata.lzma.CHECK_CRC64,
            filters=[{'id': check.current_metadata.lzma.FILTER_LZMA2, 'dict_size': 4 * 1024 * 1024}])
        with self.assertRaisesRegex(ValueError, 'JSON object'):
            self.snapshot(nonobject)
        for duplicate in check.current_metadata.obsolete_paths(name):
            with self.subTest(duplicate=duplicate), self.assertRaisesRegex(ValueError, 'obsolete'):
                self.snapshot(stored, other_paths=(duplicate,))
        # Historical gzip HEADs fail explicitly instead of silently dropping
        # their decoded fixture edges. No current filesystem fallback exists.
        for old_name in check.current_metadata.OBSOLETE_GZIP_PATHS:
            with self.subTest(old_name=old_name), self.assertRaisesRegex(ValueError, 'historical checker'):
                self.snapshot(b'old gzip blob', name=old_name)
        with self.assertRaisesRegex(ValueError, 'stored size'):
            self.snapshot(stored, size=check.current_metadata.MAX_BYTES + 1)


if __name__ == "__main__":
    unittest.main()
