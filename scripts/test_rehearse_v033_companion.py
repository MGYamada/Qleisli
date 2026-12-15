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
import rehearse_v033_companion as trial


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
        archive = self.args.work / "target/package/qleisli-tooling-0.3.3.crate"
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
        files.append(target / "package/qleisli-tooling-0.3.3.crate")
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
            f"0.3.3 {trial.GNU} {stage} {route} three passes reviewed, synthetic only sha256:{image}"
            for stage, route, image in (("candidate", "candidate", source), ("public", "candidate", source),
                                        ("pair", "crates_io", pair))
        ]
        log = "\n".join(rows) + "\n"
        trial.verify_trial_log(log, trial.GNU, "crates_io", source, pair)
        for changed in ("", log + log, "\n".join(rows[:-1]), "\n".join(reversed(rows)),
                        log.replace(source, pair), log.replace(pair, source), log.replace(trial.GNU, trial.MUSL),
                        log.replace("crates_io", "prebuilt"), log.replace("0.3.3", "0.3.2")):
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
                first = f"0.3.3 {target} {stage} {selected} three passes reviewed, synthetic only"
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


if __name__ == "__main__":
    unittest.main()
