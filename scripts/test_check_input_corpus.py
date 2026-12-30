#!/usr/bin/env python3
"""Regression checks for corpus provenance and phase-sensitive oracles.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import hashlib
import math
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import check_input_corpus as corpus


class IntakeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "corpus"
        shutil.copytree(corpus.CORPUS, self.root)

    def edit_manifest(self, mutation):
        path = self.root / "manifest.json"
        manifest = json.loads(path.read_text())
        mutation(manifest)
        path.write_text(json.dumps(manifest))

    def test_current_intake_passes(self):
        self.assertEqual(len(corpus.check_manifest(self.root)["cases"]), 127)

    def test_qmatch_qrom_faults_are_discovered_without_rewriting_historical_manifest(self):
        before = (self.root / "semantic_faults/manifest.json").read_bytes()
        faults = corpus.semantic_fault_cases(self.root)
        for name in ("qrom2_qmatch_wrong_arm", "qrom2_qmatch_arm_phase"):
            fault = next(f for f in faults if f["id"] == name)
            self.assertEqual(fault["reference"], "qualtran/qrom2_qmatch")
            self.assertIn(name, corpus.QUICK_FAULT_IDS)
        self.assertEqual((self.root / "semantic_faults/manifest.json").read_bytes(), before)
        self.edit_manifest(lambda m: m["additional_semantic_faults"].append(m["additional_semantic_faults"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate semantic fault ID"):
            corpus.check_manifest(self.root)

    def test_qmatch_qrom_fault_omission_is_not_silent(self):
        self.edit_manifest(lambda m: m.pop("additional_semantic_faults"))
        with self.assertRaisesRegex(ValueError, "unrecorded semantic fault project"):
            corpus.check_manifest(self.root)

    def test_qmatch_qrom_oracle_has_exact_ordered_columns_for_every_initial_target(self):
        outputs = [4, 9, 14, 3, 0, 13, 10, 7, 12, 1, 6, 11, 8, 5, 2, 15]
        for name in ("qrom2", "qrom2_qmatch"):
            for col, row in enumerate(outputs):
                self.assertEqual(corpus.reference_column({"id": "qualtran/" + name, "qubits": 4}, col),
                                 [complex(i == row) for i in range(16)])

    def test_sized_experiment_cannot_add_an_input_source(self):
        self.edit_manifest(lambda m: m["sized_experiments"][0].update(source="unapproved"))
        with self.assertRaisesRegex(ValueError, "unapproved sized source"):
            corpus.check_manifest(self.root)

    def test_sized_experiment_source_changes_require_recording(self):
        path = self.root / "sized/qualtran_xor/bitwise.qli"
        path.write_text(path.read_text()+"// changed\n")
        with self.assertRaisesRegex(ValueError, "sized source hash mismatch"):
            corpus.check_manifest(self.root)

    def test_local_composition_is_pinned_and_cannot_introduce_upstream(self):
        self.edit_manifest(lambda m: m["sized_local_compositions"][0].update(source="unapproved"))
        with self.assertRaisesRegex(ValueError, "unknown local composition fields"):
            corpus.check_manifest(self.root)

    def test_local_composition_changed_source_and_dependency_reject(self):
        path = self.root / "sized/measured_qpe/initialization.qli"
        original = path.read_text()
        path.write_text(original + "// changed\n")
        with self.assertRaisesRegex(ValueError, "local composition hash mismatch"):
            corpus.check_manifest(self.root)
        path.write_text(original)
        self.edit_manifest(lambda m: m["sized_local_compositions"][0].update(dependencies=["sized/unregistered.qli"]))
        with self.assertRaisesRegex(ValueError, "unregistered local composition dependency"):
            corpus.check_manifest(self.root)

    def test_new_repository_is_rejected(self):
        self.edit_manifest(lambda m: m["sources"][0].update(repository="unapproved/repo"))
        with self.assertRaisesRegex(ValueError, "unapproved source"):
            corpus.check_manifest(self.root)

    def test_changed_original_is_rejected(self):
        path = self.root / "upstream/quantum_katas/BasicGates__ReferenceImplementation.qs"
        path.write_text(path.read_text() + "// changed\n")
        with self.assertRaisesRegex(ValueError, "upstream hash mismatch"):
            corpus.check_manifest(self.root)

    def test_removed_attribution_is_rejected(self):
        path = self.root / "quantum_katas/global_phase/kernel.qli"
        path.write_text(path.read_text().replace("Copyright (c) Microsoft Corporation", "Other"))
        with self.assertRaisesRegex(ValueError, "lost Microsoft attribution"):
            corpus.check_manifest(self.root)

    def pennylane_sized_case(self, attribution=True):
        path = self.root / "sized/qualtran_xor/bitwise.qli"
        text = path.read_text().replace("// Copyright 2024 Google LLC\n", "")
        if attribution:
            text = "// Upstream authors (repository usernames): josh. See upstream metadata.\n" + text
        path.write_text(text)
        def mutate(manifest):
            upstream = next(c for c in manifest["cases"] if c["id"] == "pennylane_demos/qubit_rotation")
            case = next(c for c in manifest["sized_experiments"] if c["file"] == "sized/qualtran_xor/bitwise.qli")
            case.update(source=upstream["source"], license=upstream["license"],
                        upstream_path=upstream["upstream_path"], sha256=corpus.sha256(path))
        self.edit_manifest(mutate)

    def test_sized_pennylane_uses_its_authors_not_google_attribution(self):
        self.pennylane_sized_case()
        corpus.check_manifest(self.root)

    def test_missing_sized_pennylane_authors_reject(self):
        self.pennylane_sized_case(attribution=False)
        with self.assertRaisesRegex(ValueError, "lost PennyLane attribution"):
            corpus.check_manifest(self.root)

    def test_missing_sized_google_or_microsoft_attribution_reject(self):
        manifest = json.loads((self.root / "manifest.json").read_text())
        for source, token, label in [("qualtran", "Google LLC", "Google"),
                                     ("quantum_katas", "Copyright (c) Microsoft Corporation", "Microsoft")]:
            with self.subTest(source=source):
                case = next(c for c in manifest["sized_experiments"] if c["source"] == source)
                path = self.root / case["file"]
                original = path.read_text()
                path.write_text(original.replace(token, "removed"))
                self.edit_manifest(lambda m: next(c for c in m["sized_experiments"]
                                                 if c["file"] == case["file"]).update(sha256=corpus.sha256(path)))
                with self.assertRaisesRegex(ValueError, f"lost {label} attribution"):
                    corpus.check_manifest(self.root)
                path.write_text(original)
                self.edit_manifest(lambda m: next(c for c in m["sized_experiments"]
                                                 if c["file"] == case["file"]).update(sha256=corpus.sha256(path)))

    def test_missing_finite_pennylane_authors_reject(self):
        path = self.root / "pennylane_demos/qubit_rotation/kernel.qli"
        path.write_text('\n'.join(path.read_text().splitlines()[1:]) + '\n')
        with self.assertRaisesRegex(ValueError, "lost PennyLane attribution"):
            corpus.check_manifest(self.root)

    def test_altered_first_attempt_is_rejected(self):
        path = self.root / "authoring/attempt-01/quantum_katas/global_phase/kernel.qli"
        path.write_text(path.read_text() + "// later rewrite\n")
        with self.assertRaisesRegex(ValueError, "snapshot changed"):
            corpus.check_manifest(self.root)

    def test_unrecorded_input_is_rejected(self):
        (self.root / "upstream/qualtran/extra.py").write_text("# unreviewed\n")
        with self.assertRaisesRegex(ValueError, "unrecorded or missing upstream"):
            corpus.check_manifest(self.root)

    def test_old_observations_keep_their_frozen_scope(self):
        old = json.loads((self.root / "authoring/check-initial.json").read_text())
        new = json.loads((self.root / "authoring/v021-expansion/check-initial.json").read_text())
        simple = json.loads((self.root / "authoring/v022-simple/check-initial.json").read_text())
        self.assertEqual((len(old["results"]), len(new["results"]), len(simple["results"])), (24, 6, 6))
        corpus.check_manifest(self.root)

    def test_duplicate_observation_cannot_hide_a_missing_project(self):
        path = self.root / "authoring/v021-expansion/check-initial.json"
        data = json.loads(path.read_text())
        data["results"][-1] = data["results"][0]
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "incomplete authoring check"):
            corpus.check_manifest(self.root)

    def test_expansion_session_cannot_be_omitted(self):
        self.edit_manifest(lambda m: m["authoring_sessions"].pop())
        with self.assertRaisesRegex(ValueError, "unrecorded authoring session"):
            corpus.check_manifest(self.root)

    def test_extra_current_source_requires_a_snapshot(self):
        (self.root / "qualtran/equals2/extra.qli").write_text("// unrecorded module\n")
        with self.assertRaisesRegex(ValueError, "missing authoring snapshots"):
            corpus.check_manifest(self.root)

    def test_current_negatives_preserve_baseline_and_source_identities(self):
        original = json.loads((self.root / "negative/manifest.json").read_text())
        current = corpus.current_negatives(self.root)
        self.assertEqual([(c["id"], c["project"]) for c in current],
                         [(c["id"], c["project"]) for c in original["cases"]])
        changed = [c["id"] for b, c in zip(original["cases"], current) if b != c]
        self.assertEqual(changed, ["measurement_adjoint"])

    def test_missing_current_negative_selection_rejects(self):
        self.edit_manifest(lambda m: m.pop("negative_expectations"))
        with self.assertRaisesRegex(ValueError, "missing or invalid current negative"):
            corpus.check_manifest(self.root)

    def test_changed_current_negative_bytes_reject(self):
        path = self.root / "negative/current-manifest.json"
        path.write_text(path.read_text() + " ")
        with self.assertRaisesRegex(ValueError, "expectation identity changed"):
            corpus.current_negatives(self.root)

    def test_current_negative_cannot_drop_or_replace_rejected_source(self):
        path = self.root / "negative/current-manifest.json"
        initial = json.loads(path.read_text())
        for drop in (True, False):
            data = json.loads(json.dumps(initial))
            if drop:
                data["cases"].pop()
            else:
                data["cases"][0]["project"] = "negative/measurement_adjoint"
            path.write_text(json.dumps(data))
            self.edit_manifest(lambda m: m["negative_expectations"].update(sha256=corpus.sha256(path)))
            with self.assertRaisesRegex(ValueError, "current negative (coverage|identity or contract) changed"):
                corpus.current_negatives(self.root)

    def test_current_negative_rejects_stale_baseline(self):
        path = self.root / "negative/manifest.json"
        path.write_text(path.read_text() + " ")
        with self.assertRaisesRegex(ValueError, "baseline changed"):
            corpus.current_negatives(self.root)

    def test_current_negative_path_cannot_escape(self):
        self.edit_manifest(lambda m: m["negative_expectations"].update(path="../outside.json"))
        with self.assertRaises(ValueError):
            corpus.current_negatives(self.root)


class MigrationTests(unittest.TestCase):
    """Small synthetic records test chaining, not genuine compiler acceptance."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.project = "qualtran/example"
        self.before = {self.project + "/" + name: self.digest("before " + name)
                       for name in ("main.qli", "kernel.qli")}
        self.paths = []

    @staticmethod
    def digest(text):
        return hashlib.sha256(text.encode()).hexdigest()

    def write(self, path, value):
        path.write_text(json.dumps(value))

    def migration(self, name, before):
        root = self.root / "migrations" / name
        root.mkdir(parents=True)
        files = {}
        for rel, digest in before.items():
            path = root / "sources" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name + " " + rel)
            files[rel] = {"before": digest, "after": corpus.sha256(path)}
        after = {rel: r["after"] for rel, r in files.items()}
        self.write(root / "checks.json", {
            "sources": after,
            "results": [{"project": self.project, "argv": ["synthetic-check"],
                         "cwd": str(root), "exit_code": 0, "stderr": "",
                         "stdout": json.dumps({"outcome": "ok"})}],
        })
        self.write(root / "migration.json", {
            "format": 1, "kind": "explicit-source-migration", "issue": 25,
            "project_version": "0.3.0-alpha", "created_utc": "2026-10-05T00:00:00Z",
            "context": "Synthetic validator regression, not compiler evidence.",
            "projects": [self.project], "files": files, "observations": ["checks.json"],
        })
        self.paths.append(str((root / "migration.json").relative_to(self.root)))
        return root, after

    def check(self):
        return corpus.migrated_sources(self.root, self.paths, self.before)

    def mutate(self, path, action):
        data = json.loads(path.read_text())
        action(data)
        self.write(path, data)

    def test_ordered_successive_migrations_preserve_predecessors(self):
        _, after = self.migration("first", self.before)
        _, final = self.migration("second", after)
        self.assertEqual(self.check(), final)
        self.paths.reverse()
        with self.assertRaisesRegex(ValueError, "stale migration predecessor"):
            self.check()

    def snapshot_selection(self):
        first, after = self.migration("first", self.before)
        for source in after:
            target = self.root / source
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(first / "sources" / source, target)
        selected, final = self.migration("selected", after)
        self.mutate(selected / "migration.json", lambda m: m.update(source_selection="snapshot"))
        self.write(self.root / "manifest.json", {"source_migrations": self.paths})
        return selected, after, final

    def test_explicit_snapshot_selects_current_files_and_preserves_old_directory(self):
        selected, after, final = self.snapshot_selection()
        locations = {}
        self.assertEqual(corpus.migrated_sources(self.root, self.paths, self.before,
                                                source_paths=locations), final)
        self.assertEqual({source: corpus.sha256(self.root / source) for source in after}, after)
        self.assertEqual(locations, {source: (selected / "sources" / source).resolve() for source in final})
        self.assertEqual(corpus.current_project({"project": self.project}, self.root),
                         (selected / "sources" / self.project).resolve())
        self.assertEqual(corpus.current_project({"project": "unaffected/project"}, self.root),
                         (self.root / "unaffected/project").resolve())

    def test_snapshot_selection_rejects_changed_retained_predecessor(self):
        self.snapshot_selection()
        (self.root / self.project / "kernel.qli").write_text("changed preserved source")
        with self.assertRaisesRegex(ValueError, "selected migration predecessor changed"):
            self.check()

    def test_snapshot_selection_rejects_stale_current_file_and_extra_manifest(self):
        selected, _, _ = self.snapshot_selection()
        project = selected / "sources" / self.project
        source = project / "kernel.qli"
        original = source.read_text()
        source.write_text("stale derivative")
        with self.assertRaisesRegex(ValueError, "selected migration snapshot changed"):
            corpus.current_project({"project": self.project}, self.root)
        source.write_text(original)
        (project / "Qargo.toml").write_text("unrecorded edition override")
        with self.assertRaisesRegex(ValueError, "selected migration snapshot changed"):
            corpus.current_project({"project": self.project}, self.root)

    def test_snapshot_root_symlink_cannot_escape_corpus(self):
        selected, _, _ = self.snapshot_selection()
        with tempfile.TemporaryDirectory() as directory:
            outside = Path(directory) / "sources"
            shutil.move(selected / "sources", outside)
            (selected / "sources").symlink_to(outside, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "snapshot root escapes intake"):
                self.check()
            with self.assertRaisesRegex(ValueError, "snapshot root escapes intake"):
                corpus.current_project({"project": self.project}, self.root)

    def test_unknown_snapshot_selection_cannot_silently_use_original(self):
        selected, _, _ = self.snapshot_selection()
        self.mutate(selected / "migration.json", lambda m: m.update(source_selection="original"))
        with self.assertRaisesRegex(ValueError, "unknown migration source selection"):
            self.check()
        with self.assertRaisesRegex(ValueError, "unknown migration source selection"):
            corpus.current_project({"project": self.project}, self.root)

    def test_execution_and_report_binding_use_selected_snapshot(self):
        selected, _, _ = self.snapshot_selection()
        case = {"id": self.project, "project": self.project, "kind": "measure"}
        for name in ("Qargo.toml", "semantic_faults/manifest.json"):
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.write_text("{}")
        (self.root / "negative").mkdir()
        for name in ("manifest.json", "current-manifest.json"):
            shutil.copyfile(corpus.CORPUS / "negative" / name, self.root / "negative" / name)
        manifest_path = self.root / "manifest.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["negative_expectations"] = json.loads((corpus.CORPUS / "manifest.json").read_text())["negative_expectations"]
        manifest_path.write_text(json.dumps(manifest))
        with patch.object(corpus, "CORPUS", self.root), \
             patch.object(corpus, "run", return_value={(True,): 1.0}) as run, \
             patch.object(corpus, "protocol_probes", return_value=[]):
            corpus.check_case(case, Path(__file__), False)
            self.assertEqual(run.call_args.args[1], (selected / "sources" / self.project).resolve())
            binding = corpus.input_binding([case], [], [], Path(__file__))
        selected_prefix = str((selected / "sources" / self.project).relative_to(self.root))
        self.assertEqual(set(binding["source_sha256"]),
                         {selected_prefix + "/" + name for name in ("main.qli", "kernel.qli")})
        self.assertEqual(set(binding["source_migration_sha256"]), set(self.paths))

    def test_removed_or_duplicate_migration_rejects(self):
        self.migration("first", self.before)
        original = list(self.paths)
        self.paths = []
        with self.assertRaisesRegex(ValueError, "unrecorded source migration"):
            self.check()
        self.paths = original * 2
        with self.assertRaisesRegex(ValueError, "duplicate source migration"):
            self.check()

    def test_stale_predecessor_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "migration.json", lambda m: next(iter(m["files"].values())).update(before="0" * 64))
        with self.assertRaisesRegex(ValueError, "stale migration predecessor"):
            self.check()

    def test_alias_paths_cannot_duplicate_migrations_or_observations(self):
        root, _ = self.migration("first", self.before)
        self.paths.append("migrations/first/../first/migration.json")
        with self.assertRaisesRegex(ValueError, "duplicate source migration path"):
            self.check()
        self.paths.pop()
        self.mutate(root / "migration.json", lambda m: m.update(observations=["checks.json", "./checks.json"]))
        with self.assertRaisesRegex(ValueError, "duplicate migration observation path"):
            self.check()

    def test_missing_project_file_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "migration.json", lambda m: m["files"].pop(self.project + "/kernel.qli"))
        with self.assertRaisesRegex(ValueError, "incomplete migration project snapshots"):
            self.check()

    def test_unknown_project_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "migration.json", lambda m: m.update(projects=["unknown/project"]))
        with self.assertRaisesRegex(ValueError, "unknown/duplicate migrated project"):
            self.check()

    def test_changed_snapshot_rejects(self):
        root, _ = self.migration("first", self.before)
        (root / "sources" / self.project / "kernel.qli").write_text("altered")
        with self.assertRaisesRegex(ValueError, "migration snapshot changed"):
            self.check()

    def test_extra_snapshot_rejects(self):
        root, _ = self.migration("first", self.before)
        (root / "sources" / self.project / "extra.qli").write_text("extra")
        with self.assertRaisesRegex(ValueError, "migration snapshot inventory changed"):
            self.check()

    def test_missing_observations_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "migration.json", lambda m: m.update(observations=[]))
        with self.assertRaisesRegex(ValueError, "missing/duplicate migration observations"):
            self.check()

    def test_stale_observation_identity_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "checks.json", lambda m: m.update(sources=self.before))
        with self.assertRaisesRegex(ValueError, "observation source identity mismatch"):
            self.check()

    def test_incomplete_observation_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "checks.json", lambda m: m.update(results=[]))
        with self.assertRaisesRegex(ValueError, "incomplete migration observations"):
            self.check()

    def test_missing_command_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "checks.json", lambda m: m["results"][0].pop("argv"))
        with self.assertRaisesRegex(ValueError, "missing migration command observation"):
            self.check()

    def test_contradictory_observation_rejects(self):
        root, _ = self.migration("first", self.before)
        self.mutate(root / "checks.json", lambda m: m["results"][0].update(exit_code=1))
        with self.assertRaisesRegex(ValueError, "contradictory migration observation"):
            self.check()

    def test_duplicate_json_fields_rejects(self):
        root, _ = self.migration("first", self.before)
        path = root / "migration.json"
        path.write_text(path.read_text()[:-1] + ', "format": 1}')
        with self.assertRaisesRegex(ValueError, "duplicate migration JSON field"):
            self.check()

    def test_malformed_path_list_rejects(self):
        self.paths = [{}]
        with self.assertRaisesRegex(ValueError, "invalid/duplicate source migration"):
            self.check()


class CounterexampleMigrationTests(unittest.TestCase):
    """Synthetic selection records test provenance, never compiler acceptance."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "corpus"
        self.root.mkdir()
        self.fault = {"id": "fault", "reference": "reference", "project": "semantic_faults/fault",
                      "reason": "Synthetic retained semantic mutation."}
        self.negative = {"id": "dirty", "project": "negative/dirty", "expected_code": "unsupported",
                         "expected_message": "Synthetic retained negative contract."}
        self.write(self.root / "semantic_faults/manifest.json", {"format": 1, "cases": [self.fault]})
        baseline = {"format": 1, "kind": "curated_local_counterexamples", "cases": [self.negative]}
        self.write(self.root / "negative/manifest.json", baseline)
        self.write(self.root / "negative/current-manifest.json",
                   {**baseline, "baseline_sha256": corpus.sha256(self.root / "negative/manifest.json")})
        self.stage = self.root / "migrations/classical"
        self.record = self.stage / "counterexamples.json"
        files = {}
        for project, names in ((self.fault["project"], ("main.qli", "kernel.qli")),
                               (self.negative["project"], ("main.qli",))):
            for name in names:
                relative = project + "/" + name
                before = self.root / relative
                after = self.stage / "counterexample-sources" / relative
                before.parent.mkdir(parents=True, exist_ok=True)
                after.parent.mkdir(parents=True, exist_ok=True)
                before.write_text("// Synthetic fixture, not compiler evidence.\nbasis fn one(b: Bit) -> Bit { 1 }\n"
                                  "unitary fn rotate(q: Q<Bit>) -> Q<Bit> { adjoint(h, repeat_static(2, t, q)) }\n")
                after.write_text(before.read_text().replace("basis fn", "classical fn"))
                files[relative] = {"before": corpus.sha256(before), "after": corpus.sha256(after)}
        self.write(self.record, {
            "format": 1, "kind": "explicit-counterexample-source-migration", "issue": 22,
            "project_version": "0.3.0-alpha", "created_utc": "2026-10-06T00:00:00Z",
            "context": "Synthetic validator regression; no compiler was executed.",
            "source_selection": "snapshot", "transformation": "basis-to-classical-function",
            "projects": [self.fault["project"], self.negative["project"]], "files": files,
            "baselines": {name: corpus.sha256(self.root / name) for name in
                          ("semantic_faults/manifest.json", "negative/manifest.json", "negative/current-manifest.json")},
            "observations": ["checks.json"],
        })
        self.write(self.stage / "checks.json", {
            "sources": {source: record["after"] for source, record in files.items()},
            "results": [self.observation(self.fault["project"], 0, {"outcome": "ok"}),
                        self.observation(self.negative["project"], 1,
                                         {"outcome": "error", "result": None,
                                          "diagnostics": [{"code": "unsupported"}]})],
        })
        self.write(self.root / "manifest.json", {
            "source_migrations": [], "counterexample_source_migrations": ["migrations/classical/counterexamples.json"],
            "negative_expectations": {"path": "negative/current-manifest.json",
                                      "sha256": corpus.sha256(self.root / "negative/current-manifest.json")},
        })

    @staticmethod
    def write(path, value):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value))

    def mutate(self, path, action):
        data = json.loads(path.read_text())
        action(data)
        self.write(path, data)

    def observation(self, project, exit_code, output):
        return {"project": project, "argv": ["synthetic-check"], "cwd": str(self.root),
                "exit_code": exit_code, "stdout": json.dumps(output), "stderr": ""}

    def canonical_stage(self):
        data = json.loads(self.record.read_text())
        stage = self.root / "migrations/canonical"
        for source, record in data["files"].items():
            before = self.stage / "counterexample-sources" / source
            after = stage / "counterexample-sources" / source
            after.parent.mkdir(parents=True, exist_ok=True)
            after.write_bytes(corpus.canonical_counterexample_application(before.read_bytes()))
            record.update(before=corpus.sha256(before), after=corpus.sha256(after))
        data.update(issue=33, transformation="canonical-operation-application")
        self.write(stage / "counterexamples.json", data)
        observation = json.loads((self.stage / "checks.json").read_text())
        observation["sources"] = {source: record["after"] for source, record in data["files"].items()}
        self.write(stage / "checks.json", observation)
        self.mutate(self.root / "manifest.json", lambda manifest:
                    manifest["counterexample_source_migrations"].append("migrations/canonical/counterexamples.json"))
        return stage

    def test_canonical_stage_preserves_previous_keyword_translation_and_current_selection(self):
        stage = self.canonical_stage()
        selected = corpus.current_project(self.fault, self.root)
        self.assertEqual(selected, (stage / "counterexample-sources" / self.fault["project"]).resolve())
        self.assertIn("classical fn", (selected / "main.qli").read_text())
        self.assertIn("inverse(h)(power(migration_t, 2)(q))", (selected / "main.qli").read_text())
        self.assertEqual(corpus.current_project(self.negative, self.root),
                         (stage / "counterexample-sources" / self.negative["project"]).resolve())
        self.mutate(self.root / "manifest.json", lambda manifest:
                    manifest["counterexample_source_migrations"].reverse())
        with self.assertRaisesRegex(ValueError, "stale counterexample migration predecessor"):
            corpus.current_project(self.fault, self.root)

    def test_rehashed_canonical_semantic_and_wrapper_edits_reject(self):
        stage = self.canonical_stage()
        source = self.fault["project"] + "/kernel.qli"
        path = stage / "counterexample-sources" / source
        original = path.read_text()
        for replacement in (original.replace("power(migration_t, 2)", "power(migration_t, 3)"),
                            original.replace("{ t(q) }", "{ h(q) }")):
            with self.subTest(replacement=replacement):
                path.write_text(replacement)
                self.mutate(stage / "counterexamples.json", lambda data:
                            data["files"][source].update(after=corpus.sha256(path)))
                with self.assertRaisesRegex(ValueError, "more than the canonical application"):
                    corpus.current_project(self.fault, self.root)

    def test_canonical_translation_retains_nested_payload_and_unmatched_forms(self):
        source = b"inverse(h)(q); adjoint(foo,adjoint(bar, f(q))); repeat_static(3, foo, join(a, b));\n"
        expected = b"inverse(h)(q); inverse(foo)(inverse(bar)(f(q))); power(foo, 3)(join(a, b));\n"
        self.assertEqual(corpus.canonical_counterexample_application(source), expected)
        for unchanged in (b"repeat_static(n, foo, q)", b"adjoint(foo[n], q)", b"classical fn one(b: Bit) -> Bit { 1 }"):
            self.assertEqual(corpus.canonical_counterexample_application(unchanged), unchanged)

    def primitive_stage(self):
        # Synthetic history gains old imports before either migration. This is
        # provenance calibration, never an observation from a real compiler.
        data = json.loads(self.record.read_text())
        prefix = b"// phase_eighth stays in historical comments.\nuse std::quantum::h; use std::quantum::z; use std::quantum::phase_eighth;\n"
        scalar = b"\nunitary fn scalar(q: Q<Bit>) -> Q<Bit> { phase_eighth(q) }\n"
        for source, record in data['files'].items():
            before = self.root / source
            after = self.stage / 'counterexample-sources' / source
            for path in (before, after):
                path.write_bytes(prefix + path.read_bytes() + scalar)
            record.update(before=corpus.sha256(before), after=corpus.sha256(after))
        self.write(self.record, data)
        observation = json.loads((self.stage / 'checks.json').read_text())
        observation['sources'] = {source: record['after'] for source, record in data['files'].items()}
        self.write(self.stage / 'checks.json', observation)
        previous = self.canonical_stage()
        data = json.loads((previous / 'counterexamples.json').read_text())
        stage = self.root / 'migrations/primitives'
        from corpus_primitive_migration import canonical_counterexample_primitives
        for source, record in data['files'].items():
            before = previous / 'counterexample-sources' / source
            after = stage / 'counterexample-sources' / source
            after.parent.mkdir(parents=True, exist_ok=True)
            after.write_bytes(canonical_counterexample_primitives(before.read_bytes(), str(Path(source).parent)))
            record.update(before=corpus.sha256(before), after=corpus.sha256(after))
        data.update(issue=369, transformation='language-owned-primitives')
        self.write(stage / 'counterexamples.json', data)
        observation['sources'] = {source: record['after'] for source, record in data['files'].items()}
        self.write(stage / 'checks.json', observation)
        self.mutate(self.root / 'manifest.json', lambda manifest:
                    manifest['counterexample_source_migrations'].append('migrations/primitives/counterexamples.json'))
        return stage

    def test_primitive_stage_retains_fault_body_comments_and_observation_binding(self):
        stage = self.primitive_stage()
        selected = corpus.current_project(self.fault, self.root)
        self.assertEqual(selected, (stage / 'counterexample-sources' / self.fault['project']).resolve())
        text = (selected / 'kernel.qli').read_text()
        self.assertIn('use std::gate::z;', text)
        self.assertIn('global_phase_eighth(q)', text)
        self.assertIn('// phase_eighth stays in historical comments.', text)
        self.assertIn('inverse(h)(power(migration_t, 2)(q))', text)
        self.mutate(stage / 'checks.json', lambda data: data.update(sources={}))
        with self.assertRaisesRegex(ValueError, 'observation source identity mismatch'):
            corpus.current_project(self.fault, self.root)

    def test_primitive_stage_rejects_rehashed_fault_body_changes(self):
        stage = self.primitive_stage()
        source = self.fault['project'] + '/kernel.qli'
        path = stage / 'counterexample-sources' / source
        path.write_text(path.read_text().replace('power(migration_t, 2)', 'power(migration_t, 3)'))
        self.mutate(stage / 'counterexamples.json', lambda data:
                    data['files'][source].update(after=corpus.sha256(path)))
        with self.assertRaisesRegex(ValueError, 'more than the primitive source translation'):
            corpus.current_project(self.fault, self.root)

    def test_primitive_identity_requires_reviewed_exact_bit_provider_context(self):
        from corpus_primitive_migration import canonical_counterexample_primitives
        source = (b'// Fixed one-Bit target.\nuse std::quantum::id;\n'
                  b'unitary fn example(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>) { qif(c,q) { 0 => id, 1 => id } }\n')
        translated = canonical_counterexample_primitives(source, 'semantic_faults/graph_edge_erased')
        self.assertIn(b'unitary fn id(q: Q<Bit>) -> Q<Bit> { q }', translated)
        self.assertIn(b'0 => id, 1 => id', translated)
        with self.assertRaisesRegex(ValueError, 'explicit interface review'):
            canonical_counterexample_primitives(source, 'semantic_faults/unreviewed')
        with self.assertRaisesRegex(ValueError, 'explicit interface review'):
            canonical_counterexample_primitives(source.replace(b'0 => id', b'0 => id(q)'), 'semantic_faults/graph_edge_erased')

    def test_primitive_identity_import_text_inside_comments_and_quotes_is_inert(self):
        from corpus_primitive_migration import canonical_counterexample_primitives
        comment = b'// Historical spelling: use std::quantum::id;\n'
        quoted = b'"use std::quantum::id;"\n'
        self.assertEqual(canonical_counterexample_primitives(comment + quoted, 'semantic_faults/unreviewed'), comment + quoted)
        actual = comment + b'use std::quantum::id;\nunitary fn keep(q: Q<Bit>) -> Q<Bit> { q }\n'
        translated = canonical_counterexample_primitives(actual, 'semantic_faults/unreviewed')
        self.assertTrue(translated.startswith(comment))
        self.assertEqual(translated.count(b'use std::quantum::id;'), 1)
        self.assertIn(b'unitary fn keep(q: Q<Bit>) -> Q<Bit> { q }', translated)
        with self.assertRaisesRegex(ValueError, 'explicit lexical review'):
            canonical_counterexample_primitives(actual.replace(b'\nuse std::quantum::id;', b'\nuse /* keep this */ std::quantum::id;'), 'semantic_faults/unreviewed')

    def test_execution_and_report_binding_share_the_explicit_current_sources(self):
        expected = self.stage / "counterexample-sources"
        with patch.object(corpus, "CORPUS", self.root), patch.object(corpus.subprocess, "run") as run, \
             patch.object(corpus, "check_case", side_effect=corpus.SemanticMismatch("synthetic expected mismatch")) as check:
            run.return_value.returncode = 0
            run.return_value.stderr = ""
            run.return_value.stdout = '{"outcome":"ok"}'
            result = corpus.check_semantic_fault(self.fault, {"id": "reference"}, Path("synthetic-compiler"))
            self.assertEqual(result["typecheck"], "passed")
            self.assertEqual(run.call_args.args[0][2], str((expected / self.fault["project"]).resolve()))
            self.assertEqual(check.call_args.kwargs["project"], (expected / self.fault["project"]).resolve())
            run.return_value.returncode = 1
            run.return_value.stdout = '{"outcome":"error","result":null,"diagnostics":[{"code":"unsupported"}]}'
            corpus.check_negative(self.negative, Path("synthetic-compiler"))
            self.assertEqual(run.call_args.args[0][2], str((expected / self.negative["project"]).resolve()))
            binding = corpus.input_binding([], [self.fault], [self.negative], Path(__file__))
        self.assertEqual(len(binding["source_sha256"]), 3)
        self.assertTrue(all(name.startswith("migrations/classical/counterexample-sources/")
                            for name in binding["source_sha256"]))
        self.assertEqual(set(binding["semantic_fault_source_sha256"]),
                         {str(path.relative_to(self.root)) for path in (expected / self.fault["project"]).glob("*.qli")})
        self.assertEqual(set(binding["counterexample_source_migration_sha256"]),
                         {"migrations/classical/counterexamples.json"})
        self.assertEqual(corpus.current_negatives(self.root), [self.negative])

    def test_current_and_predecessor_changes_and_extra_edition_overrides_reject(self):
        selected = self.stage / "counterexample-sources" / self.fault["project"]
        path = selected / "kernel.qli"
        original = path.read_text()
        path.write_text(original + "// changed\n")
        with self.assertRaisesRegex(ValueError, "counterexample snapshot changed"):
            corpus.current_project(self.fault, self.root)
        path.write_text(original)
        (selected / "Qargo.toml").write_text("unrecorded edition override")
        with self.assertRaisesRegex(ValueError, "snapshot inventory changed"):
            corpus.current_project(self.fault, self.root)
        (selected / "Qargo.toml").unlink()
        (self.root / self.fault["project"] / "kernel.qli").write_text("changed frozen source")
        with self.assertRaisesRegex(ValueError, "stale counterexample migration predecessor"):
            corpus.current_project(self.fault, self.root)

    def test_rehashed_semantic_changes_cannot_hide_behind_keyword_migration(self):
        source = self.fault["project"] + "/kernel.qli"
        path = self.stage / "counterexample-sources" / source
        path.write_text(path.read_text().replace("{ 1 }", "{ b }"))
        self.mutate(self.record, lambda data: data["files"][source].update(after=corpus.sha256(path)))
        with self.assertRaisesRegex(ValueError, "more than the declaration keyword"):
            corpus.current_project(self.fault, self.root)

    def test_deleted_records_duplicate_paths_and_unknown_projects_reject(self):
        manifest = self.root / "manifest.json"
        original = manifest.read_text()
        self.mutate(manifest, lambda data: data.update(counterexample_source_migrations=[]))
        with self.assertRaisesRegex(ValueError, "unrecorded counterexample"):
            corpus.current_project(self.fault, self.root)
        manifest.write_text(original)
        self.mutate(manifest, lambda data: data["counterexample_source_migrations"].append(
            "migrations/classical/../classical/counterexamples.json"))
        with self.assertRaisesRegex(ValueError, "duplicate counterexample source migration path"):
            corpus.current_project(self.fault, self.root)
        manifest.write_text(original)
        self.mutate(self.record, lambda data: data["projects"].append("semantic_faults/unknown"))
        with self.assertRaisesRegex(ValueError, "unknown/duplicate counterexample migration project"):
            corpus.current_project(self.fault, self.root)

    def test_stale_observation_rejected_fault_and_changed_negative_code_reject(self):
        path = self.stage / "checks.json"
        original = path.read_text()
        self.mutate(path, lambda data: data.update(sources={}))
        with self.assertRaisesRegex(ValueError, "observation source identity mismatch"):
            corpus.current_project(self.fault, self.root)
        path.write_text(original)
        self.mutate(path, lambda data: data["results"].__setitem__(0, self.observation(
            self.fault["project"], 1, {"outcome": "error"})))
        with self.assertRaisesRegex(ValueError, "must remain type-correct"):
            corpus.current_project(self.fault, self.root)
        path.write_text(original)
        self.mutate(path, lambda data: data["results"].__setitem__(1, self.observation(
            self.negative["project"], 1, {"outcome": "error", "diagnostics": [{"code": "type_mismatch"}]})))
        with self.assertRaisesRegex(ValueError, "negative source migration diagnostic changed"):
            corpus.current_project(self.fault, self.root)

    def test_changed_baseline_and_escaping_snapshot_root_reject(self):
        baseline = self.root / "semantic_faults/manifest.json"
        original = baseline.read_text()
        baseline.write_text(original + " ")
        with self.assertRaisesRegex(ValueError, "counterexample migration baseline changed"):
            corpus.current_project(self.fault, self.root)
        baseline.write_text(original)
        with tempfile.TemporaryDirectory() as directory:
            outside = Path(directory) / "sources"
            shutil.move(self.stage / "counterexample-sources", outside)
            (self.stage / "counterexample-sources").symlink_to(outside, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "snapshot root escapes intake"):
                corpus.current_project(self.fault, self.root)


class OracleTests(unittest.TestCase):
    def test_even_preparation_keeps_low_bit_on_all_input_columns(self):
        case = {"id": "quantum_katas/even_numbers3", "qubits": 3}
        for column in range(8):
            values = corpus.reference_column(case, column)
            self.assertTrue(all(value == 0 for row, value in enumerate(values)
                                if row % 2 != column % 2))
        self.assertEqual(corpus.reference_column(case, 0), [.5, 0, .5, 0, .5, 0, .5, 0])

    def test_half_rotations_keep_phase_in_y_interference(self):
        rx = {"id": "pennylane_demos/rotation_half_x", "qubits": 1}
        self.assertEqual(corpus.reference_column(rx, 0), [0, -1j])
        with self.assertRaises(corpus.SemanticMismatch):
            corpus.compare(corpus.interference([0, -1j], 1, "y"),
                           corpus.interference([0, 1], 1, "y"), "missing half-turn scalar")

    def test_greater_constant_equality_and_arbitrary_target(self):
        case = {"id": "qualtran/greater_constant2", "qubits": 3}
        for target in range(2):
            boundary = 1 + 4 * target
            above = 2 + 4 * target
            self.assertEqual(corpus.reference_column(case, boundary),
                             [int(row == boundary) for row in range(8)])
            self.assertEqual(corpus.reference_column(case, above),
                             [int(row == (above ^ 4)) for row in range(8)])

    def test_comparison_equality_boundary_and_arbitrary_target(self):
        inclusive = {"id": "qualtran/less_equal1", "qubits": 3}
        strict = {"id": "qualtran/greater_than1", "qubits": 3}
        for value in range(2):
            for target in range(2):
                source = 3 * value + 4 * target
                self.assertEqual(corpus.reference_column(inclusive, source),
                                 [int(row == (source ^ 4)) for row in range(8)])
                self.assertEqual(corpus.reference_column(strict, source),
                                 [int(row == source) for row in range(8)])

    def test_mixed_rotation_matches_chronological_rx_then_negative_ry(self):
        case = {"id": "pennylane_demos/rotation_mixed_sign", "qubits": 1}
        c, s = math.cos(math.pi / 4), math.sin(math.pi / 4)
        rx = [[c, -1j * s], [-1j * s, c]]
        negative_ry = [[c, s], [-s, c]]
        for column in range(2):
            expected = [sum(negative_ry[row][k] * rx[k][column] for k in range(2))
                        for row in range(2)]
            self.assertLess(max(abs(a-b) for a, b in zip(
                corpus.reference_column(case, column), expected)), corpus.TOLERANCE)
        reversed_entry = sum(rx[0][k] * negative_ry[k][0] for k in range(2))
        self.assertGreater(abs(reversed_entry - corpus.reference_column(case, 0)[0]), .5)

    def test_qaoa_mixer_keeps_tensor_rotation_scalar(self):
        case = {"id": "pennylane_demos/qaoa_mixer2", "qubits": 2}
        c, s = math.cos(math.pi / 4), math.sin(math.pi / 4)
        rx = [[c, -1j * s], [-1j * s, c]]
        for column in range(4):
            expected = [rx[row & 1][column & 1] * rx[row >> 1][column >> 1]
                        for row in range(4)]
            self.assertLess(max(abs(a-b) for a, b in zip(
                corpus.reference_column(case, column), expected)), corpus.TOLERANCE)
        self.assertEqual(corpus.reference_column(case, 0)[3], -.5)

    def test_odd_parity_support_and_signed_nonzero_input(self):
        case = {"id": "quantum_katas/odd_parity3", "qubits": 3}
        self.assertEqual(corpus.reference_column(case, 0), [0, .5, .5, 0, .5, 0, 0, .5])
        self.assertEqual(corpus.reference_column(case, 1), [0, -.5, .5, 0, .5, 0, 0, -.5])

    def test_singlet_keeps_upstream_wire_order_and_sign(self):
        case = {"id": "quantum_katas/bell_singlet2", "qubits": 2}
        column = corpus.reference_column(case, 0)
        self.assertEqual(column[0], 0)
        self.assertEqual(column[3], 0)
        self.assertGreater(column[2], 0)
        self.assertEqual(column[1], -column[2])

    def test_constant_predicates_preserve_input_and_toggle_both_target_values(self):
        for name, predicate in [("less_than_constant2", lambda x: x < 3),
                                ("equals_constant2", lambda x: x == 1)]:
            case = {"id": "qualtran/" + name, "qubits": 3}
            for x in range(4):
                for target in range(2):
                    col = corpus.reference_column(case, x + 4 * target)
                    self.assertEqual(col, [int(i == x + 4 * (target ^ predicate(x))) for i in range(8)])

    def test_zz_preserves_the_absolute_rotation_scalar(self):
        case = {"id": "pennylane_demos/ising_zz_quarter2", "qubits": 2}
        even = corpus.reference_column(case, 0)[0]
        odd = corpus.reference_column(case, 1)[1]
        self.assertAlmostEqual(even.real, 2 ** -.5)
        self.assertAlmostEqual(even.imag, -(2 ** -.5))
        self.assertEqual(odd, even.conjugate())

    def test_fredkin_preserves_control_and_leaves_zero_control_unchanged(self):
        case = {"id": "quantum_katas/fredkin3", "qubits": 3}
        self.assertEqual(corpus.reference_column(case, 4), [int(i == 4) for i in range(8)])
        self.assertEqual(corpus.reference_column(case, 5), [int(i == 3) for i in range(8)])

    def test_constant_xor_uses_low_bit_and_kickback_retains_key(self):
        xor = {"id": "qualtran/xor_constant2", "qubits": 2}
        kickback = {"id": "pennylane_demos/phase_kickback1", "qubits": 2}
        self.assertEqual(corpus.reference_column(xor, 2), [0, 0, 0, 1])
        self.assertEqual(corpus.reference_column(kickback, 0), [1, 0, 0, 0])
        self.assertEqual(corpus.reference_column(kickback, 2), [0, 0, 0, 1])

    def test_lcu_zero_block_is_projector_but_selector_is_not_clean(self):
        case = {"id": "pennylane_demos/lcu_projector", "qubits": 2}
        for x in range(2):
            column = corpus.reference_column(case, 2 * x)
            for y in range(2):
                self.assertEqual(column[2 * y], int(x == y == 0))
        self.assertEqual(corpus.reference_column(case, 2)[3], 1)

    def test_nonfinite_expected_entry_is_not_a_success(self):
        with self.assertRaisesRegex(ValueError, "unnormalized oracle"):
            corpus.compare({(False,): 1}, {(False,): 1, (True,): float("nan")}, "bad oracle")

    def test_fault_harness_error_does_not_count_as_detection(self):
        fault = {"id": "fault", "project": "semantic_faults/missing_lcu_unprepare"}
        with patch.object(corpus.subprocess, "run") as run, patch.object(corpus, "check_case") as check:
            run.return_value.returncode = 0
            run.return_value.stderr = ""
            run.return_value.stdout = '{"outcome":"ok"}'
            check.side_effect = ValueError("run failed")
            with self.assertRaisesRegex(ValueError, "run failed"):
                corpus.check_semantic_fault(fault, {"id": "reference"}, Path("qleisli"))

    def test_global_sign_changes_control_interference(self):
        a = corpus.interference([1, 0], 0, "x")
        b = corpus.interference([-1, 0], 0, "x")
        with self.assertRaises(ValueError):
            corpus.compare(a, b, "erased global phase")

    def test_y_probe_distinguishes_conjugate_phase(self):
        a = corpus.interference([1j, 0], 0, "y")
        b = corpus.interference([-1j, 0], 0, "y")
        with self.assertRaises(ValueError):
            corpus.compare(a, b, "conjugated phase")

    def test_minus_preparation_requires_the_upstream_second_column(self):
        case = {"id": "quantum_katas/minus_state1", "qubits": 1}
        first = corpus.reference_column(case, 0)
        second = corpus.reference_column(case, 1)
        scale = 1 / math.sqrt(2)
        self.assertEqual(first, [scale, -scale])
        self.assertEqual(second, [scale, scale])
        # H X = Z H; adding Z on the input is the actual wrong extension.
        with self.assertRaises(ValueError):
            corpus.compare(corpus.interference(second, 0, "x"),
                           corpus.interference([-v for v in second], 0, "x"), "input phase")

    def test_decrement_and_zero_predicate_cover_wraparound_and_both_targets(self):
        case = {"id": "qualtran/add_minus_one3", "qubits": 3}
        for x in range(8):
            self.assertEqual(corpus.reference_column(case, x)[(x - 1) % 8], 1)
        case = {"id": "qualtran/less_than_one2", "qubits": 3}
        for x in range(4):
            for target in range(2):
                result = corpus.reference_column(case, x | (target << 2))
                self.assertEqual(result[x | ((target ^ (x == 0)) << 2)], 1)

    def test_coherent_teleport_retains_control_phase_and_message(self):
        case = {"id": "quantum_katas/coherent_teleport3", "qubits": 3}
        for message in (0, 1):
            column = corpus.reference_column(case, message)
            start = 4 * message
            self.assertEqual(column[start:start + 4], [0.5, 0.5, 0.5, -0.5])
            self.assertEqual(column[:start] + column[start + 4:], [0j] * 4)

    def test_unswapped_fourier_and_crossed_angles_need_phase_probes(self):
        qft = {"id": "qualtran/qft_no_reverse3", "qubits": 3}
        column = corpus.reference_column(qft, 1)
        self.assertAlmostEqual(column[1], -1 / math.sqrt(8))
        self.assertAlmostEqual(column[4], (1 + 1j) / 4)
        crossed = {"id": "pennylane_demos/kernel_crossed2", "qubits": 2}
        amplitudes = corpus.reference_column(crossed, 0)
        for value, expected in zip(amplitudes, [0.5, -0.5j, 0.5j, 0.5], strict=True):
            self.assertAlmostEqual(value, expected)
        forward = corpus.reference_column({"id": "pennylane_demos/kernel_overlap2", "qubits": 2}, 0)
        corpus.compare(corpus.probabilities(amplitudes), corpus.probabilities(forward), "Z")
        with self.assertRaises(corpus.SemanticMismatch):
            corpus.compare(corpus.interference(amplitudes, 2, "y"),
                           corpus.interference(forward, 2, "y"), "Y")

    def test_signed_decoder_distinguishes_source_order_and_row_signs(self):
        case = {"id": "quantum_katas/signed_decoder2", "qubits": 2}
        columns = [corpus.reference_column(case, x) for x in range(4)]
        for label in range(4):
            # The input kets in the kata print the first wire as the high bit.
            amplitudes = [0.5 if high * 2 + low == label else -0.5
                          for low in range(2) for high in range(2)]
            result = [sum(a * col[row] for a, col in zip(amplitudes, columns))
                      for row in range(4)]
            self.assertEqual(result, [(-1 if label else 1) * (row == label)
                                      for row in range(4)])

    def test_arbitrary_targets_and_distinct_query_axes(self):
        for name, width, column, row in [
            ("quantum_katas/majority4", 4, 0b1101, 0b0101),
            ("quantum_katas/majority4", 4, 0b0111, 0b1111),
            ("quantum_katas/prefix_parity3", 3, 0b010, 0b010),
            ("quantum_katas/prefix_parity3", 3, 0b001, 0b101),
            ("qualtran/half_adder4", 4, 0b1111, 0b0111),
            ("qualtran/half_adder4", 4, 0b0101, 0b0001),
            ("qualtran/qrom_word3", 3, 0b110, 0b100),
            ("qualtran/qrom_word3", 3, 0b011, 0b111),
        ]:
            case = {"id": name, "qubits": width}
            self.assertEqual(corpus.reference_column(case, column)[row], 1, (name, column))

    def test_control_and_selector_keep_relative_phases(self):
        case = {"id": "qualtran/controlled_y_reflection2", "qubits": 2}
        self.assertEqual(corpus.reference_column(case, 2)[2], 1)
        self.assertEqual(corpus.reference_column(case, 1)[3], 1j)
        self.assertEqual(corpus.reference_column(case, 3)[1], -1j)
        case = {"id": "pennylane_demos/lcu_pauli_pair3", "qubits": 3}
        # Data (0,1) has negative IZ. XX flips it to (1,0).
        for selector in (0, 1):
            col = corpus.reference_column(case, 4 + selector)
            self.assertEqual(col[4:6], [-0.5, -0.5])
            self.assertEqual(col[2:4], [0.5 * (-1) ** selector, -0.5 * (-1) ** selector])

    def test_two_round_reduction_against_cost_and_mixer_matrices(self):
        case = {"id": "pennylane_demos/maxcut_two_rounds2", "qubits": 2}
        for x in range(4):
            v = [complex(i == x) for i in range(4)]
            for axis in (0, 1):
                v = corpus.single(v, axis, corpus.H)
            for _ in range(2):
                v = [a * complex(1, -1 if i in (0, 3) else 1) / math.sqrt(2)
                     for i, a in enumerate(v)]
                for axis in (0, 1):
                    v = corpus.single(v, axis, corpus.RX)
            for actual, expected in zip(corpus.reference_column(case, x), v):
                self.assertAlmostEqual(actual, expected)

    def test_classifier_rotation_includes_the_half_angle(self):
        case = {"id": "pennylane_demos/classifier_rot2", "qubits": 2}
        self.assertAlmostEqual(corpus.reference_column(case, 0)[0], (1 + 1j) / 2)
        self.assertAlmostEqual(corpus.reference_column(case, 3)[2], (-1 + 1j) / 2)

    def test_preparation_and_iteration_preserve_relative_signs(self):
        prepare = {"id": "quantum_katas/dj_preparation3", "qubits": 3}
        for answer in (0, 1):
            col = corpus.reference_column(prepare, answer << 2)
            for row in range(4):
                self.assertAlmostEqual(col[row], 1 / math.sqrt(8))
                self.assertAlmostEqual(col[row + 4], (2 * answer - 1) * col[row])
        # One iteration on the uniform state must return the marked label.
        iterate = {"id": "quantum_katas/grover_iteration2", "qubits": 2}
        columns = [corpus.reference_column(iterate, x) for x in range(4)]
        self.assertEqual([sum(row) / 2 for row in zip(*columns)], [0, 1, 0, 0])

    def test_comparison_flags_and_signed_control(self):
        flags = {"id": "qualtran/comparison_flags4", "qubits": 4}
        signed = {"id": "qualtran/signed_control4", "qubits": 4}
        for x in range(16):
            # Low inputs 00, 10, 01, 11 with printed low wire first.
            output = [2, 9, 4, 3][x & 3] ^ (x & 12)
            self.assertEqual(corpus.reference_column(flags, x)[output], 1)
            # Only control=0, a=0, b=-1 exchanges the two target labels.
            row = {4: 12, 12: 4}.get(x, x)
            self.assertEqual(corpus.reference_column(signed, x)[row], 1)

    def test_projector_blocks_and_sparse_excitation_phase(self):
        projector = {"id": "pennylane_demos/lcu_y_projector2", "qubits": 2}
        for sign in (-1, 1):
            # The selector distinguishes the two Y eigenstates with certainty.
            zero, one = (corpus.reference_column(projector, x) for x in (0, 2))
            result = [a + sign * 1j * b for a, b in zip(zero, one)]
            self.assertEqual(result, [1, 0, 1j, 0] if sign == 1 else [0, 1, 0, -1j])
        excitation = {"id": "pennylane_demos/vqe_half_excitation4", "qubits": 4, "kind": "unitary"}
        for x, y in [(3, 12), (12, 3)]:
            col = corpus.reference_column(excitation, x)
            self.assertAlmostEqual(col[y], (-1 if x == 3 else 1) / math.sqrt(2))
            self.assertEqual(corpus.sampled_rows(col, x), [0, 3, 12, 15])
            reversed_angle = col.copy()
            reversed_angle[y] *= -1
            self.assertEqual(corpus.probabilities(col), corpus.probabilities(reversed_angle))
            self.assertNotEqual(corpus.interference(col, y, "x"),
                                corpus.interference(reversed_angle, y, "x"))
        self.assertEqual(corpus.semantic_probe_count(excitation, False), 112)
        self.assertEqual(corpus.sampled_rows([0.5] * 4, 1), [0, 1, 3])

    def test_phase_kickback_and_decoder_keep_the_other_columns(self):
        work = {"id": "quantum_katas/kickback_workspace3", "qubits": 3}
        for x in range(8):
            self.assertEqual(corpus.reference_column(work, x)[x], -1 if x == 1 else 1)
        decoder = {"id": "quantum_katas/alternate_decoder2", "qubits": 2}
        self.assertEqual(corpus.reference_column(decoder, 1), [-0.5, 0.5, -0.5, -0.5])
        self.assertEqual(corpus.reference_column(decoder, 0), [0.5, -0.5, -0.5, -0.5])

    def test_label_erase_depends_on_initial_data_and_corrections_keep_order(self):
        labels = {"id": "quantum_katas/four_labels4", "qubits": 4}
        for selector in range(4):
            for data, residual in enumerate([0, 2, 1, 3]):
                col = corpus.reference_column(labels, 4 * data + selector)
                self.assertEqual([y for y, a in enumerate(col) if a], list(range(residual, 16, 4)))
        self.assertEqual(corpus.reference_column(labels, 1)[::4], [0.5, 0.5, -0.5, -0.5])
        correction = {"id": "quantum_katas/three_party_correction4", "qubits": 4}
        for x, y, sign in [(9, 9, -1), (11, 3, -1), (3, 11, 1), (15, 15, -1)]:
            self.assertEqual(corpus.reference_column(correction, x)[y], sign)

    def test_mixed_polarity_controls_and_dirty_targets(self):
        phase = {"id": "qualtran/multiand_quarter3", "qubits": 3}
        self.assertEqual([corpus.reference_column(phase, x)[x] for x in range(8)],
                         [1, 1, 1, 1, 1, 1j, 1, 1])
        qrom = {"id": "qualtran/controlled_qrom4", "qubits": 4}
        for x in range(16):
            target = x // 4
            if x & 1:
                target ^= 2 if x & 2 else 1
            self.assertEqual(corpus.reference_column(qrom, x)[4 * target + x % 4], 1)

    def test_controlled_scalar_and_inverse_fourier_direction(self):
        bell = {"id": "qualtran/bell_phase_control3", "qubits": 3}
        for x, y, phase in [(0, 6, -1j), (6, 0, -1j), (2, 2, 1j), (1, 1, 1)]:
            self.assertEqual(corpus.reference_column(bell, x)[y], phase)
        fourier = {"id": "qualtran/controlled_inverse_qft3", "qubits": 3}
        self.assertEqual(corpus.reference_column(fourier, 2)[2], 1)
        self.assertEqual(corpus.reference_column(fourier, 3)[1::2], [0.5, -0.5j, -0.5, 0.5j])

    def test_weighted_lcu_includes_off_block_selector_phases(self):
        lcu = {"id": "pennylane_demos/weighted_lcu4", "qubits": 4}
        col = corpus.reference_column(lcu, 0)
        self.assertEqual(col[:4], [0.25] * 4)
        self.assertEqual(col[12:], [0.75, -0.25, -0.25, -0.25])
        self.assertEqual(sum(abs(a) ** 2 for a in col[::4]), 10 / 16)
        self.assertEqual(corpus.reference_column(lcu, 9)[8:12], [-0.25] * 4)

    def test_off_grid_peaks_loader_phase_and_cut_classes(self):
        qpe = {"id": "pennylane_demos/off_grid_qpe3", "qubits": 3}
        self.assertEqual(corpus.reference_column(qpe, 0)[0], 1)
        for a, sign in zip(corpus.reference_column(qpe, 4)[4:], [-1, 1, 1, -1]):
            self.assertAlmostEqual(abs(a) ** 2, (2 + sign * math.sqrt(2)) / 8)
        loader = {"id": "pennylane_demos/classifier_pipeline2", "qubits": 2}
        self.assertAlmostEqual(corpus.reference_column(loader, 0)[2], (1 - 1j) / 2)
        self.assertAlmostEqual(corpus.reference_column(loader, 2)[0], (-1 + 1j) / 2)
        cycle = {"id": "pennylane_demos/maxcut_cycle_cost4", "qubits": 4}
        for x, phase in [(0, -1j), (3, 1), (5, 1j), (15, -1j)]:
            self.assertAlmostEqual(corpus.reference_column(cycle, x)[x], phase)

    def test_oracle_columns_are_unitary(self):
        # This guards transcription of the independent mathematical reference,
        # not the QLI implementation. Measurement cases have separate oracles.
        for case in corpus.check_manifest()["cases"]:
            if case["kind"] != "unitary":
                continue
            columns = [corpus.reference_column(case, x) for x in range(1 << case["qubits"])]
            for x, left in enumerate(columns):
                for y, right in enumerate(columns):
                    inner = sum(complex(a).conjugate() * b for a, b in zip(left, right))
                    self.assertLess(abs(inner - (x == y)), corpus.TOLERANCE, (case["id"], x, y))


class ReportTests(unittest.TestCase):
    def test_focused_batch_keeps_manifest_order_and_only_its_paired_faults(self):
        first = "quantum_katas/four_labels4"
        last = "pennylane_demos/weighted_lcu4"
        with tempfile.TemporaryDirectory() as directory, patch.object(corpus, "run_checks") as run:
            path = Path(directory) / "report.json"
            args = [__file__, "--report", str(path), "--case", last, "--case", first]
            self.assertEqual(corpus.main(args + ["--case", last]), 0)
            expected = json.loads(path.read_text())["expected_ids"]
            self.assertEqual(expected["cases"], [first, last])
            self.assertEqual(expected["semantic_faults"], ["labels_incomplete_erase", "lcu_shifted_address"])
            self.assertEqual(len(expected["negative_cases"]), 4)
            self.assertEqual(corpus.main(args + ["--case", "unknown/id"]), 1)
            self.assertIn("unknown/id", str(json.loads(path.read_text())["failures"]))
            run.assert_called_once()

    def test_quick_selection_covers_sources_and_widths_without_expanding_maximum_cases(self):
        cases = json.loads((corpus.CORPUS / "manifest.json").read_text())["cases"]
        selected = corpus.representative_entries(cases)
        self.assertEqual(len(selected), 20)
        self.assertEqual(selected, corpus.representative_entries(list(reversed(cases))))
        groups = {(case["id"].split("/")[0], case["qubits"]) for case in cases if case["kind"] == "unitary"}
        chosen = {(case["id"].split("/")[0], case["qubits"]) for case in cases if case["id"] in selected}
        self.assertEqual(groups, chosen)
        for case in cases:
            if case["id"] in selected:
                self.assertTrue(all(0 <= index < 1 << case["qubits"] for index in selected[case["id"]]))
        full = sum(corpus.semantic_probe_count(case, True) for case in cases if case["kind"] == "unitary")
        self.assertEqual(full, 24128)
        self.assertLess((len(cases) + 2 * len(selected)) / full, 0.01)

    def test_quick_case_checks_shipped_output_and_both_complex_axes(self):
        case = next(case for case in json.loads((corpus.CORPUS / "manifest.json").read_text())["cases"]
                    if case["id"] == "quantum_katas/global_phase")
        default = sum(bit << j for j, bit in enumerate(case["default_input"]))
        shipped = corpus.probabilities(corpus.reference_column(case, default))
        column = corpus.reference_column(case, 1)
        expected = [shipped, corpus.interference(column, 0, "x"), corpus.interference(column, 0, "y")]
        with patch.object(corpus, "run", side_effect=expected) as run:
            record = corpus.check_case(case, Path("unused"), False, quick_probe=(1, 0))
        self.assertEqual(record["semantic_probes"], 2)
        self.assertEqual(run.call_count, 3)
        with patch.object(corpus, "run", return_value=shipped) as run:
            record = corpus.check_case(case, Path("unused"), False, quick_probe=())
        self.assertEqual(record["semantic_probes"], 0)
        self.assertEqual(run.call_count, 1)
        with patch.object(corpus, "run", return_value={(False,): 0.0, (True,): 1.0}), self.assertRaises(corpus.SemanticMismatch):
            corpus.check_case(case, Path("unused"), False, quick_probe=())

    def test_quick_report_discloses_omitted_faults_and_never_claims_exhaustive_coverage(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            def check(case, *args, **kwargs):
                return dict(id=case["id"], semantic_probes=2 if kwargs["quick_probe"] else 0)
            with patch.object(corpus, "check_case", side_effect=check), patch.object(corpus, "check_semantic_fault", side_effect=lambda f, *a: dict(id=f["id"])) as faults, patch.object(corpus, "check_negative", side_effect=lambda c, b: dict(id=c["id"])):
                self.assertEqual(corpus.main([__file__, "--quick", "--report", str(path)]), 0)
            report = json.loads(path.read_text())
            self.assertEqual(len(report["cases"]), 127)
            self.assertEqual(sum(row["semantic_probes"] for row in report["cases"]), 40)
            self.assertEqual(faults.call_count, 12)
            self.assertEqual(set(report["expected_ids"]["semantic_faults"]), corpus.QUICK_FAULT_IDS)
            self.assertEqual(len(report["omitted_semantic_fault_ids"]), 90)
            self.assertEqual(len(report["negative_cases"]), 4)
            self.assertEqual(report["validation_mode"], "quick-representative-v1")
            self.assertFalse(report["exhaustive_unitary_entries"])
            with patch.object(corpus, "check_manifest") as manifest:
                for arguments in (("--quick",), (__file__, "--quick", "--exhaustive")):
                    with self.assertRaises(SystemExit):
                        corpus.main(list(arguments))
                manifest.assert_not_called()

    def test_partial_results_and_failures_survive_parallel_completion(self):
        import subprocess
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            report = dict(status="incomplete", failures=[], cases=[], semantic_faults=[], negative_cases=[])
            def check(case, *args):
                if case["id"] == "bad":
                    raise subprocess.TimeoutExpired("compiler", 1, output=b"partial output", stderr=b"diagnostic")
                return dict(id=case["id"], semantic_probes=1)
            with patch.object(corpus, "check_case", side_effect=check), patch.object(corpus, "check_semantic_fault", side_effect=ValueError("escaped")), patch.object(corpus, "check_negative", return_value={"id": "negative"}):
                corpus.run_checks([dict(id="good"), dict(id="bad")], [dict(id="fault", reference="good")],
                                  [dict(id="negative")], Path("unused"), True, report, path)
            observed = json.loads(path.read_text())
            self.assertEqual(observed["cases"], [dict(id="good", semantic_probes=1)])
            self.assertEqual(observed["negative_cases"], [dict(id="negative")])
            self.assertEqual([f["id"] for f in observed["failures"]], ["bad", "fault"])
            self.assertEqual(observed["failures"][0]["stdout"], "partial output")
            self.assertEqual(observed["failures"][0]["stderr"], "diagnostic")
            self.assertEqual(observed["status"], "incomplete")

    def test_manifest_failure_overwrites_stale_success_with_failed_report(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            path.write_text('{"status":"passed"}')
            with patch.object(corpus, "check_manifest", side_effect=ValueError("invalid provenance")):
                self.assertEqual(corpus.main(["--report", str(path)]), 1)
            observed = json.loads(path.read_text())
            self.assertEqual(observed["status"], "failed")
            self.assertEqual(observed["failures"][0]["message"], "invalid provenance")
            self.assertIn("manifest_sha256", observed)

    def test_success_and_runtime_failure_keep_input_bindings(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            case = "quantum_katas/minus_state1"
            binary = Path(__file__).resolve()
            for failure in (False, True):
                def check(*args):
                    if failure:
                        raise corpus.SemanticMismatch("wrong phase")
                    return dict(id=case, semantic_probes=10)
                with patch.object(corpus, "check_case", side_effect=check), patch.object(corpus, "check_semantic_fault", return_value=dict(id="fault")), patch.object(corpus, "check_negative", side_effect=lambda c, b: dict(id=c["id"])):
                    self.assertEqual(corpus.main([str(binary), "--case", case, "--report", str(path)]), int(failure))
                observed = json.loads(path.read_text())
                self.assertEqual(observed["status"], "failed" if failure else "passed")
                self.assertEqual(observed["compiler_sha256"], corpus.sha256(binary))
                self.assertEqual(observed["expected_ids"]["cases"], [case])
                self.assertTrue(observed["source_sha256"])


if __name__ == "__main__":
    unittest.main()
