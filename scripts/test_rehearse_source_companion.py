#!/usr/bin/env python3
"""Regression checks for the source-only package rehearsal.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_distribution import DistributionError, File, digest
import intel_package_handoff as handoff
import rehearse_source_companion as trial


class OfflineCompanion(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        (work / "bin").mkdir()
        self.args = Namespace(target=trial.GNU, commit="a" * 40, payload=work, work=work,
                              pair=work / "build.json", legacy_kernel=work / "legacy",
                              rust_bin=work / "rust")
        self.args.legacy_kernel.write_bytes(b"previous")
        self.args.legacy_kernel_sha256 = digest(b"previous")
        self.pair = dict(format="qleisli.paired-native-build", version=1,
                         target=trial.GNU, source_commit=self.args.commit)
        for name, key in (("qleisli", "cli"), ("qleisli-kernel", "checker")):
            binary = work / "bin" / name
            binary.write_bytes(name.encode())
            binary.chmod(0o755)
            value = digest(name.encode())
            self.pair[key] = dict(sha256=value)
            setattr(self.args, ("cli" if key == "cli" else "kernel") + "_sha256", value)
        self.args.pair.write_text(json.dumps(self.pair))

    def test_rehearsal_requires_a_known_unpublished_compiler(self):
        from stage_qlirgo_support import rehearsal_version

        root = self.args.work
        def manifest(name, version, publish):
            (root / "Cargo.toml").write_text(
                f'[package]\nname="{name}"\nversion="{version}"\npublish={publish}\n')

        for version in ("0.3.3", "0.3.4", "0.3.5", "0.3.6"):
            manifest("qleisli", version, "false")
            self.assertEqual(rehearsal_version(root), version)
        for name, version, publish in (("qlirgo", "0.3.5", "false"), ("qleisli", "0.3.7", "false"),
                                       ("qleisli", "0.3.5", "true"), ("qleisli", "0.3.2", "false"),
                                       ("qleisli", "0.3.5-rc", "false")):
            manifest(name, version, publish)
            with self.assertRaises(DistributionError):
                rehearsal_version(root)

    def test_extracted_bytes_and_build_must_agree_on_both_images(self):
        self.assertEqual(trial.check_images(self.args), {
            "qleisli": self.args.cli_sha256, "qleisli-kernel": self.args.kernel_sha256})
        for key in ("cli", "checker"):
            self.args.pair.write_text(json.dumps(self.pair | {key: dict(sha256="a" * 64)}))
            with self.subTest(key=key), self.assertRaisesRegex(DistributionError, "extracted package"):
                trial.check_images(self.args)
        self.args.pair.write_text(json.dumps(self.pair))
        self.args.kernel_sha256 = "c" * 64
        with self.assertRaisesRegex(DistributionError, "extracted package"):
            trial.check_images(self.args)

    def test_mutated_binary_link_and_wrong_release_are_rejected(self):
        cli = self.args.work / "bin/qleisli"
        cli.write_bytes(b"changed")
        with self.assertRaises(DistributionError):
            trial.check_images(self.args)
        cli.rename(self.args.work / "other")
        (self.args.work / "other").write_bytes(b"qleisli")
        cli.symlink_to(self.args.work / "other")
        with self.assertRaises(DistributionError):
            trial.check_images(self.args)
        cli.unlink()
        (self.args.work / "other").rename(cli)
        self.args.legacy_kernel = self.args.work / "bin/qleisli-kernel"
        self.args.legacy_kernel_sha256 = self.args.kernel_sha256
        with self.assertRaisesRegex(DistributionError, "legacy control"):
            trial.check_images(self.args)

    def test_wrong_build_is_rejected_before_fetch(self):
        for edit in (dict(source_commit="b" * 40), dict(target=trial.MUSL), dict(version=True),
                     dict(format="qleisli.something-else")):
            self.args.pair.write_text(json.dumps(self.pair | edit))
            with self.subTest(edit=edit), self.assertRaisesRegex(DistributionError, "native build"):
                trial.check_images(self.args)

    def test_relinking_must_preserve_each_original_lock(self):
        locks = {name: digest(name.encode()) for name in trial.WORKSPACES}
        ids = {name: dict(original_lock_sha256=value, linked_lock_sha256=value)
               for name, value in locks.items()}
        archive = self.args.work / f"target/package/qleisli-tooling-{trial.VERSION}.crate"
        archive.parent.mkdir(parents=True)
        archive.write_bytes(b"staged")
        pin = dict(commit="c" * 40, locks=locks)
        with patch.object(trial, "verify_package", return_value={"Cargo.lock": File(b"local")}), \
                patch.object(trial, "capture_companion", return_value=({}, ids)):
            self.assertEqual(trial.companion(self.args, {}, pin)[-1], digest(b"staged"))
            for name in trial.WORKSPACES:
                for key in ("original_lock_sha256", "linked_lock_sha256"):
                    with self.subTest(name=name, key=key), patch.dict(ids[name], {key: "f" * 64}):
                        with self.assertRaisesRegex(DistributionError, "lock"):
                            trial.companion(self.args, {}, pin)

    def test_preparation_binds_the_tools_workspace_logs_package_and_control(self):
        self.args.evidence = self.args.work / "evidence"
        self.args.evidence.mkdir()
        target = self.args.work / "target"
        (target / "debug").mkdir(parents=True)
        (target / "package").mkdir()
        files = [target / "debug" / name for name in trial.TOOLS]
        files.extend(trial.workspace_log(self.args, name) for name in trial.WORKSPACES)
        files.append(target / f"package/qleisli-tooling-{trial.VERSION}.crate")
        for item in files:
            item.write_bytes(item.name.encode())
        prepared = trial.preparation(self.args)
        self.assertEqual(set(prepared["test_logs"]), set(trial.WORKSPACES))
        for item in files:
            before = item.read_bytes()
            item.write_bytes(before + b"changed")
            with self.subTest(item=item):
                self.assertNotEqual(prepared, trial.preparation(self.args))
            item.write_bytes(before)
        self.assertEqual(prepared, trial.preparation(self.args))
        self.args.legacy_kernel.write_bytes(b"swapped")
        with self.assertRaisesRegex(DistributionError, "legacy control"):
            trial.preparation(self.args)

    def test_ignored_probes_cannot_start_after_a_failed_workspace(self):
        from unittest.mock import Mock
        self.args.root = self.args.work
        self.args.work /= "new-work"
        self.args.evidence = self.args.root / "results"
        failed = Mock(side_effect=DistributionError("failed workspace"))
        with patch.object(trial, "capture", return_value=({}, {}, {"commit": self.args.commit})), \
                patch.object(trial, "check_images"), patch.object(trial, "fetch_companion"), \
                patch.object(trial, "extract_checked"), patch.object(trial.subprocess, "run"), \
                patch.object(trial, "companion", return_value=({}, {}, {}, "")), \
                patch.object(trial, "test_workspace", failed):
            with self.assertRaisesRegex(DistributionError, "failed workspace"):
                trial.prepare(self.args)
        failed.assert_called_once()
        self.assertFalse((self.args.work / "prepared.json").exists())
        self.assertFalse((self.args.evidence / "receipt.json").exists())

    def test_only_the_linux_prebuilt_route_selects_musl(self):
        self.assertEqual(len(set(trial.PROBES)), 4)
        for target in (trial.GNU, "aarch64-apple-darwin", "x86_64-apple-darwin"):
            for name in trial.PROBES:
                command = trial.probe_command(name, target)
                self.assertEqual(trial.MUSL in command, target == trial.GNU and name.endswith("prebuilt_pair"))
                self.assertIn("--frozen", command)
                self.assertIn("--exact", command)
                self.assertIn("--ignored", command)
                self.assertIn(f"qlirgo::qualification::tests::{name}", command)

    def test_empty_skipped_or_different_selection_is_not_success(self):
        name = trial.PROBES[0]
        ok = (f"test qlirgo::qualification::tests::{name} ... ok\n\n"
              "test result: ok. 1 passed; 0 failed; 0 ignored; 102 filtered out\n")
        trial.verify_probe(ok, name)
        for bad in ("", ok * 2, ok.replace(name, "other"), ok.replace("1 passed", "0 passed"),
                    ok.replace("0 ignored", "1 ignored"), ok.replace("0 failed", "1 failed")):
            with self.subTest(bad=bad), self.assertRaises(DistributionError):
                trial.verify_probe(bad, name)

    def test_trial_transcript_requires_both_images_and_every_reviewed_stage(self):
        source, pair = "1" * 64, "2" * 64
        rows = [
            f"{trial.VERSION} {trial.GNU} {stage} {route} three passes reviewed, synthetic only sha256:{image}"
            for stage, route, image in (("candidate", "candidate", source), ("public", "candidate", source),
                                        ("pair", "crates_io", pair))
        ]
        log = "\n".join(rows) + "\n"
        trial.verify_trial_log(log, trial.GNU, "crates_io", source, pair)
        for changed in ("", log + log, "\n".join(rows[:-1]), "\n".join(reversed(rows)),
                        log.replace(source, pair), log.replace(pair, source), log.replace(trial.GNU, trial.MUSL),
                        log.replace("crates_io", "prebuilt"), log.replace(trial.VERSION, "0.3.2")):
            with self.subTest(changed=changed), self.assertRaises(DistributionError):
                trial.verify_trial_log(changed, trial.GNU, "crates_io", source, pair)

    def test_trial_routes_select_the_physical_installation_and_native_bundle(self):
        root = self.args.work
        self.args.evidence = root / "evidence"
        self.args.evidence.mkdir()
        registry = root / "tracked-trial/bin"
        host = root / "target/debug"
        bundle = root / "target" / trial.MUSL / "debug"
        for directory in (host, bundle):
            (directory / "examples").mkdir(parents=True)
            (directory / "examples/review_pair_trial").write_bytes(b"reviewer")
            for tool in trial.TOOLS:
                (directory / tool).write_bytes(str(directory / tool).encode())

        def execute(argv, **kw):
            if argv[0] == "cargo":
                if "install" in argv:
                    self.assertIn("--locked", argv)
                    self.assertIn("--offline", argv)
                    self.assertEqual(argv[argv.index("--root") + 1], registry.parent)
                    registry.mkdir()
                    for tool in trial.TOOLS:
                        (registry / tool).write_bytes(tool.encode())
                else:
                    self.assertIn("--frozen", argv)
                return
            route = argv[argv.index("--route") + 1]
            if route == "crates_io":
                self.assertEqual(argv[argv.index("--registry-bin") + 1], registry)
                source, target, pair = host, trial.GNU, registry
            else:
                self.assertNotIn("--registry-bin", argv)
                source, target, pair = bundle, trial.MUSL, bundle
            self.assertEqual(argv[argv.index("--bin-dir") + 1], source)
            self.assertEqual(argv[argv.index("--target") + 1], target)
            for stage in ("candidate", "public", "pair"):
                selected, image = (route, pair) if stage == "pair" else ("candidate", source)
                first = f"{trial.VERSION} {target} {stage} {selected} three passes reviewed, synthetic only"
                kw["stdout"].write(f"{first} sha256:{trial.file_digest(image / 'qlirgo')}\n".encode())

        with patch.object(trial.subprocess, "run", side_effect=execute):
            reports = trial.run_cli_trials(self.args, {"HOME": str(root)}, trial.MUSL)
        self.assertEqual(reports["crates_io"]["pair_tools"], trial.tool_ids(registry))
        self.assertEqual(reports["prebuilt"]["pair_tools"], trial.tool_ids(bundle))
        for route, report in reports.items():
            self.assertEqual(report["log_sha256"], trial.file_digest(self.args.evidence / f"trial-{route}.log"))

    def test_direct_programs_require_the_real_qrate_checker_and_bundled_sources(self):
        kernel = self.args.work / "bin/qleisli-kernel"
        ids = {tool: digest(tool.encode()) for tool in trial.TOOLS}
        tools = {name: dict(name=name, executable_sha256="sha256:" + value, version=trial.VERSION,
                            qleisli_version=trial.VERSION) for name, value in ids.items()}
        rows = [dict(name=name, status="ready", tool=tools[name]) for name in trial.TOOLS[1:]]
        rows.append(dict(name="native_checker", status="ready", tool=None))
        files = {"stdlib/Qlirgo.toml": digest(b"manifest"), "stdlib/src/gate.qli": digest(b"gate")}
        module = dict(name="std::gate", sha256="sha256:" + files["stdlib/src/gate.qli"])
        std = dict(edition="2026", version=trial.VERSION, modules=[module],
                   manifest_sha256="sha256:" + files["stdlib/Qlirgo.toml"])
        shared = dict(tool=tools["qlirgo"], effective_std=dict(qleisli_version=trial.VERSION, std=std))
        native = dict(complete=True, requests_checked=1, count=2, checker_paths=[str(kernel)],
                      concrete_ir_roots=dict(local=1, bundled=1))
        check = dict(**shared, native_decisions=native, source_count=1, qleisli_check=dict(status="passed"))
        summary = dict(selected=1, matched=1, status="passed")
        doc = dict(**shared, checker_sha256="sha256:" + self.args.kernel_sha256,
                   summary=summary, examples=[dict(verification="passed")])
        records = {"new": dict(name="first", created=["src/lib.qli"]), "check": check, "doc-test": doc,
                   "doctor": dict(tool=tools["qlirgo"], checks=rows)}
        args = (records, ids, kernel, self.args.kernel_sha256, files)
        trial.validate_cli(*args)
        for obj, edit in ((native, dict(requests_checked=0)), (native, dict(checker_paths=["ambient"])),
                          (rows[0], dict(status="failed")), (tools["qlidoc"], dict(version="0.3.2")),
                          (check, dict(source_count=0)), (summary, dict(matched=0, selected=0)),
                          (doc, dict(checker_sha256="wrong")), (module, dict(sha256="wrong")),
                          (std, dict(manifest_sha256="wrong"))):
            with self.subTest(edit=edit), patch.dict(obj, edit), self.assertRaises(DistributionError):
                trial.validate_cli(*args)

    def test_build_environment_has_no_inherited_path_or_checker(self):
        with patch.dict("os.environ", QLEISLI_KERNEL="other", RUSTFLAGS="other", PATH="other"):
            env = trial.environment(self.args, self.args.work / "home")
        self.assertNotIn("QLEISLI_KERNEL", env)
        self.assertNotIn("RUSTFLAGS", env)
        self.assertNotIn("other", env["PATH"])
        self.assertEqual(env["CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER"], "musl-gcc")


class NativeCompanion(unittest.TestCase):
    def test_native_build_binds_the_exact_versioned_companion_before_building(self):
        import native_companion as native
        import v034_companion as previous
        import v035_companion as current

        for builder in (previous, current):
            with self.subTest(version=builder.VERSION), tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                product, companion = work / "product", work / "companion"
                selected = previous.COMPANION if builder is previous else "c" * 40
                tree = previous.COMPANION_TREE if builder is previous else "d" * 40
                version = builder.VERSION
                plan = dict(target=builder.GNU, source="a" * 40, tree="b" * 40, companion=selected,
                            companion_tree=tree, support_sha256=builder.pin(b"support"))
                (work / builder.SUPPORT).write_bytes(b"support")
                locks = {name: digest(name.encode()) for name in native.WORKSPACES}
                pin = (f'format = 1\n[support-pair."{version}"]\nversion = "{version}"\nlinter = "qlilint"\n'
                       f'commit = "{selected}"\n[support-pair."{version}".locks]\n' +
                       "".join(f'"{name}" = "{sha}"\n' for name, sha in locks.items())).encode()
                checkouts = {product: dict(commit=plan["source"], tree=plan["tree"], clean=True),
                             companion: dict(commit=selected, tree=tree, clean=True)}
                record = dict(product_version=version, source_tree=plan["tree"])
                package = {"Cargo.lock": File(b"support lock")}
                linked = {"Cargo.toml": File(b"[package]\npublish = false\n")}
                identities = {name: dict(original_lock_sha256=value) for name, value in locks.items()}

                def build(**changes):
                    return builder.build(work, product, companion, work / "rust", plan | changes)

                with (patch.object(native, "native_host"),
                      patch.object(native, "clean_candidate", side_effect=checkouts.__getitem__),
                      patch.object(native, "git", return_value=pin) as read,
                      patch.object(native, "support_files", return_value=({}, record)),
                      patch.object(native, "verify_package", return_value=package) as verify,
                      patch.object(native, "capture_companion", return_value=(linked, identities)) as capture,
                      patch.object(native, "extract_checked", side_effect=RuntimeError("reached extraction"))):
                    # Stop at the first extraction, after all identity checks and before starting Cargo.
                    with self.assertRaisesRegex(RuntimeError, "reached extraction"):
                        build()
                    read.assert_called_once_with(product, "--no-replace-objects", "show", plan["source"] + ":" + native.PIN)
                    verify.assert_called_once_with(b"support", {}, version)
                    capture.assert_called_once_with(companion, selected, work / "support", version, b"support lock")
                    for changes in (dict(tree="e" * 40), dict(source="f" * 40),
                                    dict(support_sha256=builder.pin(b"other"))):
                        with self.subTest(changes=changes), self.assertRaises(ValueError):
                            build(**changes)
                    if builder is current:
                        for changes in (dict(companion=previous.COMPANION), dict(companion_tree=previous.COMPANION_TREE),
                                        dict(companion="main"), dict(companion_tree=None)):
                            with self.subTest(changes=changes), self.assertRaises(ValueError):
                                build(**changes)
                    with patch.dict(checkouts[companion], commit="e" * 40), self.assertRaises(ValueError):
                        build()
                    with patch.dict(identities["."], original_lock_sha256="0" * 64), self.assertRaises(ValueError):
                        build()
                    read.return_value = pin.replace(selected.encode(), b"e" * 40)
                    with self.assertRaisesRegex(ValueError, "unreviewed pair"):
                        build()


class IntelPackageTransfer(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.original = self.root / "builder"
        for name in handoff.REQUIRED:
            path = self.original / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(("original " + name).encode())
        self.args = Namespace(commit="a" * 40, run_id="13", attempt="2", mode="stage",
                              archive=self.root / "input.zip", work=self.root / "staged")
        self.args.sha256 = handoff.pack(self.original, self.args.archive)

    def stub_stage(self, archive, selection, destination, *, unsigned_version):
        self.assertEqual(unsigned_version, handoff.VERSION)
        self.assertEqual(archive, self.args.archive)
        self.assertEqual(selection, dict(source_commit="a" * 40, target="x86_64-apple-darwin",
                                        run_id="13", attempt="2",
                                        artifact=dict(size=archive.stat().st_size, sha256=self.args.sha256)))
        destination.mkdir()
        (destination / "legacy-checker").write_bytes(b"pinned")

    def test_transfer_checks_all_bytes_again_after_companion_replay(self):
        with patch.object(handoff, "stage_input", side_effect=self.stub_stage) as stage:
            handoff.transfer(self.args)
            stage.assert_called_once()
        for name in handoff.REQUIRED:
            self.assertEqual((self.args.work / name).read_bytes(), (self.original / name).read_bytes())
        self.args.mode = "verify"
        handoff.transfer(self.args)
        for name in (handoff.PACKAGE, handoff.CONTROL, "evidence/checker-selection.json",
                     "evidence/book-qft/report.json", "gmp-install/lib/libgmp.a"):
            path = self.args.work / name
            original = path.read_bytes()
            path.write_bytes(b"X" * len(original))
            with self.assertRaisesRegex(ValueError, "different package"):
                handoff.transfer(self.args)
            path.write_bytes(original)

    def test_mixed_transfer_refused_before_expansion(self):
        with patch.object(handoff, "stage_input") as stage:
            for field, bad in (("sha256", "b" * 64), ("run_id", "13.1"), ("attempt", "0"), ("commit", "main")):
                with patch.object(self.args, field, bad), self.assertRaises(ValueError):
                    handoff.transfer(self.args)
            stage.assert_not_called()
        with patch("stage_github_macos_signing_input.source_product", return_value=(trial.VERSION, "a" * 40)):
            with self.assertRaisesRegex(ValueError, "archive run context"):
                handoff.transfer(self.args)
        self.assertFalse((self.args.work / "evidence").exists())

    def test_intel_builder_must_include_checker_selection_before_upload(self):
        name = "evidence/checker-selection.json"
        items = [(key, 10) for key in handoff.REQUIRED if key != name]
        with self.assertRaisesRegex(ValueError, "missing or excessive Intel"):
            handoff.check_entries(items)
        handoff.check_entries(items + [(name, 10)])

    def test_transfer_inventory_is_bounded_and_preserves_every_control(self):
        items = [(p, 10) for p in handoff.REQUIRED]
        for bad in (items[:-1], items + items[:1], items + [("evidence/a", handoff.MAX_COMPONENT + 1)],
                    items + [("../other", 1)], items + [("evidence/../other", 1)],
                    items + [("evidence/source-companion/receipt.json", 1)], items + [("/tmp/pkg", 1)]):
            with self.assertRaises(ValueError):
                handoff.check_entries(bad)
        original = self.original / handoff.PACKAGE
        original.rename(self.root / "other")
        original.symlink_to(self.root / "other")
        with self.assertRaisesRegex(ValueError, "regular file"):
            handoff.pack(self.original, self.root / "second.zip")

    def test_only_completion_can_emit_the_intel_rehearsal_artifact(self):
        root = Path(__file__).resolve().parents[1] / ".github"
        action = (root / "actions/unsigned-package-rehearsal/action.yml").read_text()
        self.assertEqual(action.count("if: inputs.intel-handoff != 'true'"), 2)
        workflow = (root / "workflows/unsigned-package-macos-intel.yml").read_text()
        build, completion = workflow.split("\n  paired-package-rehearsal:")
        completion = completion.split("\n  d12-relink:")[0]
        self.assertIn("intel-handoff: 'true'", build)
        self.assertNotIn("development-macos-pair", build)
        self.assertIn("needs: build-intel-package", completion)
        for job, minutes in ((build, 120), (completion, 90)):
            self.assertIn("runs-on: macos-15-intel", job)
            self.assertIn("intermediate-intel-${{ github.run_id }}-${{ github.run_attempt }}", job)
            self.assertIn(f"timeout-minutes: {minutes}\n", job)
            self.assertNotIn("secrets.", job)
        order = ("needs.build-intel-package.outputs.sha256", "actions/download-artifact@",
                 "scripts/intel_package_handoff.py stage", "scripts/rehearse_source_companion.py",
                 '--payload "$work/expanded/payload"', 'test -s "$work/evidence/source-companion/receipt.json"',
                 "scripts/intel_package_handoff.py verify", "development-macos-pair-x86_64-apple-darwin-")
        self.assertEqual(sorted(order, key=completion.index), list(order))


if __name__ == "__main__":
    unittest.main()
