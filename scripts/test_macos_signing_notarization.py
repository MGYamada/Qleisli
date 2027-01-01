#!/usr/bin/env python3
"""Exercise macOS signing preconditions and resumable notarization without credentials.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from hashlib import sha256
import json
from pathlib import Path
import plistlib
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

from build_pinned_gmp import load_baselines

from check_macos_signing_credentials import INPUT_NAMES, check_credentials, read_inputs, run_tool, temporary_credentials
from check_paired_checker import smoke
from check_ratification_packet import PacketError
from check_v031_first_use import EXECUTION
from notarize_macos_package import (
    finish, isolated_process, load_submission, route, submit, verify_installation, verify_offline_first_use,
)
from rehearse_macos_pkg import CHECKER, CLI
from sign_macos_package import checked_copy, identity_of, require_identity, require_native_target
from stage_github_macos_signing_input import (
    API, read_component, read_gmp, select_artifact, source_product, stage_legacy_control, verify_wide_observation,
)

TEAM = "TESTTEAM01"
ID = "f1cd10c4-a220-4146-8845-eb1fb38d55aa"


class NotarizationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        archive = self.root / "signed.pkg"
        archive.write_bytes(b"signed package")
        self.args = SimpleNamespace(archive=archive, sha256=identity_of(archive)["sha256"],
                                    target="x86_64-apple-darwin", minimum_macos="15.7", team=TEAM,
                                    notary_profile="test-only", submission=self.root / "submission.json",
                                    output=self.root / "stapled.pkg", wait_seconds=2)
        self.enterContext(patch("notarize_macos_package.checked_product", return_value=({"verified": True}, None)))
        self.enterContext(patch("notarize_macos_package.verify_gatekeeper"))

    def test_timeout_resumes_same_submission_and_preserves_signed_bytes(self):
        self.args.keychain = self.root / "notary.keychain-db"

        def submit_reply(*command, **options):
            self.assertEqual(command[command.index("--keychain") + 1], self.args.keychain)
            pending = json.loads(self.args.submission.read_bytes())
            self.assertEqual(pending["status"], "pending")
            self.assertIn("--no-wait", command)
            return json.dumps({"id": ID}).encode()

        with patch("notarize_macos_package.run", side_effect=submit_reply) as apple:
            receipt = submit(self.args)
            self.assertEqual(receipt["id"], ID)
            self.assertEqual(receipt["archive"], identity_of(self.args.archive))
            with self.assertRaisesRegex(PacketError, "receipt already exists"):
                submit(self.args)
            apple.assert_called_once()

        with patch("notarize_macos_package.run", side_effect=PacketError("timed out")):
            with self.assertRaisesRegex(PacketError, "timed out"):
                finish(self.args)
        self.assertFalse(self.args.output.exists())
        self.assertEqual(load_submission(self.args.submission, route(self.args), identity_of(self.args.archive)), ID)

        def finish_reply(*command, **options):
            if command[1:3] == ("notarytool", "wait"):
                self.assertEqual(command[3], ID)
                self.assertEqual(command[command.index("--keychain") + 1], self.args.keychain)
                return json.dumps({"id": ID, "status": "Accepted"}).encode()
            if command[1:3] == ("stapler", "staple"):
                command[3].write_bytes(b"signed package with ticket")
            return b""

        with patch("notarize_macos_package.run", side_effect=finish_reply) as apple:
            result = finish(self.args)
            self.assertEqual([row.args[2] for row in apple.call_args_list], ["wait", "staple", "validate"])
        self.assertEqual(result["submission_id"], ID)
        self.assertEqual(self.args.archive.read_bytes(), b"signed package")
        self.assertEqual(self.args.output.read_bytes(), b"signed package with ticket")

    def test_ambiguous_upload_keeps_pending_receipt_and_disables_reupload(self):
        with patch("notarize_macos_package.run", side_effect=PacketError("network failed")) as apple:
            with self.assertRaisesRegex(PacketError, "network failed"):
                submit(self.args)
            with self.assertRaisesRegex(PacketError, "receipt already exists"):
                submit(self.args)
            apple.assert_called_once()
        self.assertEqual(json.loads(self.args.submission.read_bytes())["status"], "pending")
        with self.assertRaisesRegex(PacketError, "check Apple history"):
            load_submission(self.args.submission, route(self.args), identity_of(self.args.archive))

    def test_different_signed_archive_and_rejected_apple_reply_cannot_staple(self):
        with patch("notarize_macos_package.run", return_value=json.dumps({"id": ID}).encode()):
            submit(self.args)
        with self.assertRaisesRegex(PacketError, "different signed archive"):
            load_submission(self.args.submission, route(self.args), dict(sha256="0" * 64, size=10))
        with patch("notarize_macos_package.run",
                   return_value=json.dumps({"id": ID, "status": "Invalid"}).encode()) as apple:
            with self.assertRaisesRegex(PacketError, "Apple did not accept"):
                finish(self.args)
            apple.assert_called_once()
        self.assertFalse(self.args.output.exists())

    def test_preflight_rejects_wrong_hash_before_contacting_apple(self):
        self.args.sha256 = "0" * 64
        with patch("notarize_macos_package.run") as apple:
            with self.assertRaisesRegex(PacketError, "differs from its reviewed digest"):
                submit(self.args)
            apple.assert_not_called()
        self.assertFalse(self.args.submission.exists())


class CheckerSelectionTests(unittest.TestCase):
    def test_wrong_release_and_one_byte_change_use_independent_temporary_copies(self):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        cli, checker, legacy = (directory / name for name in ("qleisli", "qleisli-kernel", "old"))
        cli.write_bytes(b"current CLI")
        checker.write_bytes(b"current checker")
        legacy.write_bytes(b"old checker")
        cases = []

        def run(command, *, env, cwd, **_):
            self.assertNotEqual(Path(command[0]), cli)
            adjacent = Path(command[0]).with_name("qleisli-kernel")
            self.assertTrue((cwd / "qleisli-kernel").is_file())
            report = dict(format="qleisli.result", version=1, command=command[1], outcome="ok", result=None)
            if command[1] == "run":
                report["result"] = EXECUTION
            elif command[-1].startswith("--lean-kernel="):
                message = "omit --lean-kernel and --kernel"
            elif not adjacent.exists():
                message = "missing (os error 2); reinstall the matching package"
            elif adjacent.is_symlink():
                message = "expected a regular executable file"
            elif adjacent.read_bytes() == checker.read_bytes():
                report["result"] = dict(checker_paths=[str(adjacent)], native_decisions={"requests_checked": 1})
            elif adjacent.read_bytes() == legacy.read_bytes():
                cases.append("legacy")
                message = "file length differs from the packaged checker"
            else:
                cases.append("modified")
                self.assertEqual(adjacent.read_bytes()[1:], checker.read_bytes()[1:])
                message = "SHA-256 differs from the packaged checker"
            if report["result"] is None:
                report.update(outcome="error", diagnostics=[dict(code="project", message=message)])
            return subprocess.CompletedProcess(command, int(report["outcome"] == "error"), json.dumps(report).encode())

        pin = identity_of(legacy)["sha256"]
        # The current package rehearsal requires positive binding evidence
        # for both direct and ambient-override probes.
        def current(command, **options):
            process = run(command, **options)
            if command[1] == "check" and not process.returncode:
                payload = json.loads(process.stdout)
                payload["result"]["checker_identity"] = "package-bound-sha256-v1"
                process.stdout = json.dumps(payload).encode()
            return process

        with self.assertRaisesRegex(PacketError, "verified sibling identity"):
            smoke(cli, checker, runner=run, require_bound_identity=True)

        def stale_ambient(command, **options):
            process = current(command, **options)
            if command[1] == "check" and "QLEISLI_KERNEL" in options["env"] and not process.returncode:
                process.stdout = process.stdout.replace(b"package-bound-sha256-v1", b"unpinned")
            return process

        with self.assertRaisesRegex(PacketError, "verified sibling identity"):
            smoke(cli, checker, runner=stale_ambient, require_bound_identity=True)
        result = smoke(cli, checker, legacy=(legacy, pin), runner=current, require_bound_identity=True)
        self.assertEqual(cases, ["modified", "legacy"])
        self.assertEqual(result["legacy_kernel_sha256"], pin)
        self.assertEqual(set(result["refusals"]), {"explicit", "missing", "symlink", "modified", "wrong_release"})
        self.assertEqual(checker.read_bytes(), b"current checker")
        with self.assertRaisesRegex(PacketError, "target pin"):
            smoke(cli, checker, legacy=(legacy, "0" * 64), runner=run)

        def fallback(command, **options):
            (Path(options["env"]["HOME"]) / "substitute-started").touch()
            return run(command, **options)

        with self.assertRaisesRegex(PacketError, "ambient checker"):
            smoke(cli, checker, runner=fallback)

    def test_new_rehearsals_require_a_target_pinned_legacy_control_outside_the_payload(self):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        target = "aarch64-apple-darwin"
        data = b"previous checker"
        with zipfile.ZipFile(directory / "unsigned.zip", "w") as bundle:
            stage_legacy_control(bundle, target, directory)
            self.assertFalse((directory / "legacy-checker").exists())
            bundle.writestr("evidence/legacy-r3-compatibility.json", "{}")
            with self.assertRaisesRegex(PacketError, "missing"):
                stage_legacy_control(bundle, target, directory)
            bundle.writestr("evidence/v0.3.1-compatibility-checker", data)
            with self.assertRaisesRegex(PacketError, "pinned v0.3.1"):
                stage_legacy_control(bundle, target, directory)
            destination = directory / "stage"
            destination.mkdir()
            pins = {"targets": {target: {"checker_sha256": sha256(data).hexdigest()}}}
            with patch("stage_github_macos_signing_input.load_pins", return_value=pins):
                stage_legacy_control(bundle, target, destination)
            self.assertEqual((destination / "legacy-checker").read_bytes(), data)

    def test_v033_never_stages_a_package_without_the_previous_checker(self):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        target = "x86_64-apple-darwin"
        with zipfile.ZipFile(directory / "current.zip", "w") as bundle:
            bundle.writestr("evidence/legacy-compatibility.json", "{}")
            with self.assertRaisesRegex(PacketError, "missing"):
                stage_legacy_control(bundle, target, directory)
        with zipfile.ZipFile(directory / "no-receipt.zip", "w") as bundle:
            with self.assertRaisesRegex(PacketError, "missing"):
                stage_legacy_control(bundle, target, directory, version="0.3.3")


class InstallationTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        archive = root / "stapled.pkg"
        archive.write_bytes(b"stapled package")
        self.args = SimpleNamespace(archive=archive, sha256=identity_of(archive)["sha256"],
                                    target="x86_64-apple-darwin", minimum_macos="15.0",
                                    team=TEAM, install_rehearsal=True, offline_first_use=False, legacy_kernel=None)
        self.product = dict(component=dict(identifier="io.github.mgyamada.qleisli.rehearsal.x86-64",
                                           version="0.3.2"),
                            install_location="/Library/Qleisli-Rehearsal/0.3.2",
                            payload={CLI: {"sha256": "0" * 64}, CHECKER: {"sha256": "1" * 64}})
        self.enterContext(patch("notarize_macos_package.require_native_target"))
        self.enterContext(patch.object(Path, "resolve", autospec=True, side_effect=lambda path, **_: path))
        self.enterContext(patch("notarize_macos_package.os.path.lexists", return_value=False))

    def test_installer_uses_the_same_snapshot_after_checks_and_runs_first_use(self):
        for target, architecture in (("x86_64-apple-darwin", "x86-64"), ("aarch64-apple-darwin", "arm64")):
            with self.subTest(target=target):
                self.args.target = target
                self.product["component"]["identifier"] = f"io.github.mgyamada.qleisli.rehearsal.{architecture}"
                self.args.legacy_kernel = None
                self.args.offline_first_use = target == "aarch64-apple-darwin"
                self.check_installation()
                self.args.offline_first_use = True
                self.args.legacy_kernel = self.args.archive.with_name("control")
                self.args.legacy_kernel.write_bytes(target.encode())
                digest = identity_of(self.args.legacy_kernel)["sha256"]
                pins = {"targets": {target: {"checker_sha256": digest}}}
                with patch("notarize_macos_package.load_pins", return_value=pins):
                    self.check_installation()
                    self.args.legacy_kernel.write_bytes(b"different checker")
                    with patch("notarize_macos_package.run") as run, \
                            self.assertRaisesRegex(PacketError, "input SHA-256 differs"):
                        verify_installation(self.args)
                    run.assert_not_called()

    def test_v033_rehearsal_selects_the_version_on_the_installed_component(self):
        self.product["component"]["version"] = "0.3.3"
        self.product["install_location"] = "/Library/Qleisli-Rehearsal/0.3.3"
        self.args.offline_first_use = True
        self.check_installation()
        self.product["component"]["version"] = "0.3.4"
        self.product["install_location"] = "/Library/Qleisli-Rehearsal/0.3.4"
        self.check_installation()
        for version in ("0.3.5", "0.3.6"):
            self.product["component"]["version"] = version
            with self.assertRaisesRegex(PacketError, "unreviewed wide-phase"):
                self.check_installation()

    def test_distribution_requires_its_own_prefix_and_both_controls(self):
        self.args.install_rehearsal = False
        self.args.install_distribution = True
        with self.assertRaisesRegex(PacketError, "offline and legacy"):
            self.check_installation()
        self.args.offline_first_use = True
        self.args.legacy_kernel = self.args.archive.with_name("control")
        self.args.legacy_kernel.write_bytes(b"previous checker")
        digest = identity_of(self.args.legacy_kernel)["sha256"]
        pins = {"targets": {self.args.target: {"checker_sha256": digest}}}
        with patch("notarize_macos_package.load_pins", return_value=pins):
            with self.assertRaisesRegex(PacketError, "distribution component"):
                self.check_installation()
            self.product.update(target=self.args.target, minimum_macos="15.0", install_location="/Library/Qleisli/0.3.2")
            self.product["component"]["identifier"] = "io.github.mgyamada.qleisli.x86-64"
            self.check_installation()
            self.args.distribution_version = "0.3.3"
            with self.assertRaisesRegex(PacketError, "distribution component"):
                self.check_installation()
            self.product["component"]["version"] = "0.3.3"
            with self.assertRaisesRegex(PacketError, "distribution component"):
                self.check_installation()
            self.product["install_location"] = "/Library/Qleisli/0.3.3"
            self.check_installation()
            for version in ("0.3.4", "0.3.5", "0.3.6"):
                self.args.distribution_version = version
                self.product["component"]["version"] = version
                with self.assertRaisesRegex(PacketError, "distribution component"):
                    self.check_installation()
                self.product["install_location"] = f"/Library/Qleisli/{version}"
                self.check_installation()
            self.args.distribution_version = self.product["component"]["version"] = "0.3.7"
            with self.assertRaisesRegex(PacketError, "unreviewed wide-phase"):
                self.check_installation()

    def check_installation(self):
        commands = []
        observations = {"bell": {"check": {"outcome": "ok"}}}

        def installer(*command, **_):
            commands.append(command[0])
            if command[0] == "/usr/bin/sudo":
                self.assertEqual(command[1:4], ("-n", "/usr/sbin/installer", "-pkg"))
                self.assertEqual(command[4], checked.call_args.args[0])
                self.assertEqual(identity_of(command[4])["sha256"], self.args.sha256)
                self.assertEqual(command[5:], ("-target", "/"))
            if command[1:2] == ("--pkg-info-plist",):
                return plistlib.dumps({"pkg-version": self.product["component"]["version"], "volume": "/",
                                       "install-location": self.product["install_location"]})
            return b""

        def check_product(*_):
            commands.append("checked-product")
            return self.product, None

        def require_first_use(_):
            commands.append("first-use")
            return observations

        def require_offline(payload, expected, *, version, legacy):
            self.assertEqual(version, self.product["component"]["version"])
            self.assertEqual(payload, Path(self.product["install_location"]))
            self.assertEqual(expected, self.product["payload"])
            self.assertEqual(legacy, selection.call_args.kwargs["legacy"])
            if self.args.legacy_kernel is not None:
                control, digest = legacy
                self.assertNotEqual(control, self.args.legacy_kernel)
                self.assertEqual(control.read_bytes(), self.args.legacy_kernel.read_bytes())
                self.assertEqual(digest, identity_of(control)["sha256"])
            else:
                self.assertIsNone(legacy)
            commands.append("offline-first-use")
            return {"isolation": {"control_denied": True}}

        with patch("notarize_macos_package.run", side_effect=installer), \
                patch("notarize_macos_package.verify_gatekeeper", side_effect=lambda _: commands.append("Gatekeeper")), \
                patch("notarize_macos_package.checked_product", side_effect=check_product) as checked, \
                patch("notarize_macos_package.inventory", return_value=self.product["payload"]), \
                patch("notarize_macos_package.first_use", side_effect=require_first_use), \
                patch("notarize_macos_package.check_checker_selection", return_value={"refusals": {}}) as selection, \
                patch("notarize_macos_package.verify_offline_first_use", side_effect=require_offline), \
                patch("notarize_macos_package.check_wide_phase", return_value={"checked": True}) as wide:
            result = verify_installation(self.args)
        self.assertEqual(commands, ["/usr/bin/xcrun", "Gatekeeper", "checked-product",
                                    "/usr/sbin/pkgutil", "/usr/bin/sudo", "/usr/sbin/pkgutil",
                                    "first-use",
                                    *(["offline-first-use"] if self.args.offline_first_use else []),
                                    "/usr/bin/sw_vers"])
        self.assertEqual(result["first_use"], observations)
        prefix = Path(self.product["install_location"])
        snapshot = None
        if self.args.legacy_kernel is not None:
            snapshot = (checked.call_args.args[0].with_name("legacy-checker"),
                        identity_of(self.args.legacy_kernel)["sha256"])
        selection.assert_called_once_with(prefix / CLI, prefix / CHECKER, legacy=snapshot)
        self.assertEqual(result["checker_selection"], selection.return_value)
        self.assertTrue(result["wide_phase"]["checked"])
        self.assertEqual(wide.call_args.kwargs["version"], self.product["component"]["version"])
        if self.args.offline_first_use:
            self.assertTrue(result["offline_first_use"]["isolation"]["control_denied"])
        else:
            self.assertNotIn("offline_first_use", result)

    def test_offline_probes_wait_for_verified_deny_control(self):
        payload = Path(self.product["install_location"])
        expected = self.product["payload"]
        with patch("notarize_macos_package.verify_network_isolation") as control, \
                patch("notarize_macos_package.check_checker_selection") as selection, \
                patch("notarize_macos_package.first_use") as first_use, \
                patch("notarize_macos_package.check_wide_phase") as wide:
            control.side_effect = PacketError("live control did not confirm denial")
            with self.assertRaisesRegex(PacketError, "live control did not confirm denial"):
                verify_offline_first_use(payload, expected, version="0.3.3")
            first_use.assert_not_called()
            selection.assert_not_called()
            wide.assert_not_called()
            control.side_effect = None
            control.return_value = {"control_denied": True}
            legacy = (Path("legacy-checker"), "a" * 64)
            result = verify_offline_first_use(payload, expected, version="0.3.3", legacy=legacy)
            selection.assert_called_once_with(payload / CLI, payload / CHECKER, legacy=legacy, runner=isolated_process)
            self.assertEqual(result["checker_selection"], selection.return_value)
            first_use.assert_called_once_with(payload, runner=isolated_process)
            wide.assert_called_once_with(payload, expected[CLI]["sha256"], expected[CHECKER]["sha256"],
                                         version="0.3.3", runner=isolated_process)
            self.assertEqual(result["isolation"], control.return_value)

    def test_existing_receipt_and_other_package_routes_refuse_automatic_installation(self):
        existing = self.product["component"]["identifier"].encode()
        with patch("notarize_macos_package.run", return_value=existing + b"\n") as commands, \
                patch("notarize_macos_package.verify_gatekeeper"), \
                patch("notarize_macos_package.checked_product", return_value=(self.product, None)):
            with self.assertRaisesRegex(PacketError, "package receipt already exists"):
                verify_installation(self.args)
            self.args.target = "aarch64-apple-darwin"
            with self.assertRaisesRegex(PacketError, "isolated rehearsal package for the selected target"):
                verify_installation(self.args)
            self.args.target = "x86_64-apple-darwin"
            self.product["install_location"] = "/Library/Qleisli/0.3.2"
            with self.assertRaisesRegex(PacketError, "isolated rehearsal package for the selected target"):
                verify_installation(self.args)
        self.assertNotIn("/usr/bin/sudo", [call.args[0] for call in commands.call_args_list])


class SigningTests(unittest.TestCase):
    def test_input_snapshot_rejects_symlink_and_changed_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "checker"
            source.write_bytes(b"reviewed")
            digest = identity_of(source)["sha256"]
            link = root / "link"
            link.symlink_to(source)
            with self.assertRaisesRegex(PacketError, "regular input"):
                checked_copy(link, digest, root / "copy")
            source.write_bytes(b"changed!")
            with self.assertRaisesRegex(PacketError, "reviewed digest"):
                checked_copy(source, digest, root / "copy")

    def test_application_identity_and_installer_identity_are_distinct(self):
        require_identity(f"Developer ID Application: Test ({TEAM})", "Application", TEAM)
        with self.assertRaisesRegex(PacketError, "Developer ID Installer"):
            require_identity(f"Developer ID Application: Test ({TEAM})", "Installer", TEAM)
        with self.assertRaisesRegex(PacketError, "selected team"):
            require_identity("Developer ID Installer: Test (ABCDEFGHIJ)", "Installer", TEAM)

    def test_rosetta_cannot_supply_native_intel_evidence(self):
        with patch("sign_macos_package.platform.system", return_value="Darwin"), \
                patch("sign_macos_package.platform.machine", return_value="x86_64"), \
                patch("sign_macos_package.subprocess.run") as sysctl:
            sysctl.return_value = subprocess.CompletedProcess([], 0, "\n", "")
            require_native_target("x86_64-apple-darwin")
            sysctl.return_value = subprocess.CompletedProcess([], 0, "1\n", "")
            with self.assertRaisesRegex(PacketError, "without Rosetta"):
                require_native_target("x86_64-apple-darwin")


class RunnerCredentialTests(unittest.TestCase):
    def setUp(self):
        self.inputs = dict.fromkeys(INPUT_NAMES, "c2FtcGxl")
        self.inputs.update(
            APPLE_TEAM_ID=TEAM,
            APPLE_APPLICATION_IDENTITY=f"Developer ID Application: Test ({TEAM})",
            APPLE_INSTALLER_IDENTITY=f"Developer ID Installer: Test ({TEAM})",
        )
        self.commands = []
        self.drop_installer = False
        self.drop_application_signing = False
        self.apple_error = False
        self.issuer_name = "DeveloperIDG2CA.cer"
        self.issuer_bytes = b"sample developer ID issuer"
        self.login_keychain = "/tmp/runner keychains/login.keychain-db"
        self.enterContext(patch("check_macos_signing_credentials.DEVELOPER_ID_ISSUERS",
                                {self.issuer_name: sha256(self.issuer_bytes).hexdigest()}))

    def apple_tool(self, label, *command, **options):
        self.commands.append(command)
        if command[0] == "/usr/bin/curl":
            destination = command[command.index("--output") + 1]
            self.assertEqual(command[-1], f"https://www.apple.com/certificateauthority/{self.issuer_name}")
            destination.write_bytes(self.issuer_bytes)
        elif command[1] == "list-keychains" and "-s" not in command:
            return f'    "{self.login_keychain}"\n'
        elif command[1] == "add-certificates":
            self.assertEqual(command[3], self.keychain)
            self.assertEqual(command[4].read_bytes(), self.issuer_bytes)
        elif command[1] == "create-keychain":
            self.keychain = command[-1]
            self.keychain.touch()
        elif command[1] == "import":
            self.assertEqual(command[2].read_bytes(), b"sample")
            self.assertEqual(command[2].stat().st_mode & 0o777, 0o600)
            self.assertEqual(command[4], self.keychain)
        elif command[1] == "find-identity":
            if command[4] == "codesigning" and self.drop_application_signing:
                return "    0 valid identities found"
            categories = ("APPLICATION",) if self.drop_installer else ("APPLICATION", "INSTALLER")
            return "\n".join(f'  {i}) {"A" * 40} "{self.inputs[f"APPLE_{category}_IDENTITY"]}"'
                             for i, category in enumerate(categories, 1))
        elif command[1] == "notarytool":
            self.assertEqual(command[2], "store-credentials")
            self.assertEqual(command[-2:], (self.keychain, "--validate"))
            self.assertEqual(command[5].read_bytes(), b"sample")
            if self.apple_error:
                raise PacketError(label)
        return ""

    def test_configuration_requires_complete_inputs_and_the_selected_team(self):
        with self.assertRaisesRegex(PacketError, "APPLE_NOTARY_KEY_P8_BASE64"):
            read_inputs({})
        self.inputs["APPLE_INSTALLER_IDENTITY"] = "Developer ID Installer: Test (OTHERTEAM1)"
        with self.assertRaisesRegex(PacketError, "selected team"):
            read_inputs(self.inputs)

    def test_ephemeral_keychain_validates_both_identities_and_authenticates(self):
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            check_credentials(read_inputs(self.inputs))
        self.assertEqual([command[1] for command in self.commands],
                         ["create-keychain", "set-keychain-settings", "unlock-keychain",
                          "import", "import", "find-identity", "notarytool", "delete-keychain"])
        self.assertFalse(self.keychain.parent.exists())

    def test_missing_installer_identity_stops_before_contacting_apple(self):
        self.drop_installer = True
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            with self.assertRaisesRegex(PacketError, "valid Developer ID Installer"):
                check_credentials(self.inputs)
        self.assertEqual(self.commands[-2][1], "find-identity")
        self.assertEqual(self.commands[-1][1], "delete-keychain")
        self.assertFalse(self.keychain.parent.exists())

    def test_apple_authentication_failure_still_cleans_up(self):
        self.apple_error = True
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            with self.assertRaisesRegex(PacketError, "Apple notary credential validation"):
                check_credentials(self.inputs)
        self.assertEqual(self.commands[-1][1], "delete-keychain")
        self.assertFalse(self.keychain.parent.exists())

    def test_signing_stage_only_imports_requested_identity(self):
        categories = ("Application",)
        inputs = read_inputs(self.inputs, categories=categories, notary=False)
        self.assertEqual(set(inputs), {"APPLE_TEAM_ID", "APPLE_APPLICATION_IDENTITY",
                                       "DEVELOPER_ID_APPLICATION_P12_BASE64", "DEVELOPER_ID_APPLICATION_P12_PASSWORD"})
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            with temporary_credentials(inputs, categories=categories, notary=False, signing=True) as keychain:
                self.assertEqual(list(keychain.parent.iterdir()), [keychain])
        commands = [command[1] for command in self.commands if command[0] != "/usr/bin/curl"]
        self.assertEqual(commands, ["list-keychains", "create-keychain", "set-keychain-settings", "unlock-keychain",
                                    "import", "find-certificate", "add-certificates", "list-keychains",
                                    "set-key-partition-list", "find-identity", "find-identity", "delete-keychain",
                                    "list-keychains"])
        search_updates = [command[-2:] for command in self.commands if command[1] == "list-keychains"
                          and "-s" in command]
        self.assertEqual(search_updates, [(self.keychain, self.login_keychain), ("-s", self.login_keychain)])
        self.assertFalse(self.keychain.parent.exists())

    def test_basic_identity_without_signing_trust_is_refused(self):
        self.drop_application_signing = True
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            with self.assertRaisesRegex(PacketError, r"valid Developer ID Application identity \(codesigning\)"):
                with temporary_credentials(self.inputs, categories=("Application",), notary=False, signing=True):
                    self.fail("An untrusted signing identity reached the signing stage")
        self.assertEqual(self.commands[-2][1], "delete-keychain")
        self.assertEqual(self.commands[-1][-2:], ("-s", self.login_keychain))
        self.assertFalse(self.keychain.parent.exists())

    def test_mismatched_issuer_is_never_imported(self):
        self.issuer_bytes = b"changed certificate"
        with patch("check_macos_signing_credentials.run_tool", side_effect=self.apple_tool):
            with self.assertRaisesRegex(PacketError, "issuer digest mismatch"):
                with temporary_credentials(self.inputs, categories=("Application",), notary=False, signing=True):
                    self.fail("A mismatched issuer reached the signing stage")
        self.assertNotIn("add-certificates", [command[1] for command in self.commands])
        self.assertFalse(self.keychain.parent.exists())

    def test_tool_failure_keeps_arguments_and_output_out_of_diagnostic(self):
        failed = subprocess.CompletedProcess([], 9, "private stdout", "private stderr")
        with patch("check_macos_signing_credentials.subprocess.run", return_value=failed):
            with self.assertRaises(PacketError) as raised:
                run_tool("Authentication", "example", "private argument")
        self.assertEqual(str(raised.exception), "Authentication failed (exit 9)")


class HostedSigningInputTests(unittest.TestCase):
    def setUp(self):
        self.source = "a" * 40
        self.digest = "b" * 64
        self.target = "x86_64-apple-darwin"
        self.routes = {
            f"{API}/runs/32/attempts/2": dict(
                id=32, run_attempt=2, head_sha=self.source, head_branch="main", event="workflow_dispatch",
                path=".github/workflows/unsigned-package-macos-intel.yml", head_repository=dict(full_name="MGYamada/Qleisli"),
                status="completed", conclusion="success",
            ),
            f"{API}/runs/32/attempts/2/jobs?per_page=100": dict(jobs=[
                dict(name=f"Rehearse unsigned package ({self.target})", status="completed", conclusion="success"),
            ]),
            f"{API}/runs/32/artifacts?name=development-macos-pair-{self.target}-{self.source}-2&per_page=100":
                dict(artifacts=[dict(
                    id=19, name=f"development-macos-pair-{self.target}-{self.source}-2",
                    expired=False, size_in_bytes=40, digest=f"sha256:{self.digest}",
                    workflow_run=dict(id=32, head_sha=self.source),
                )]),
        }

    def select(self, digest=None):
        return select_artifact(self.source, "32", "2", self.target, digest or self.digest,
                               api=lambda path: json.dumps(self.routes[path]).encode())

    def test_authenticated_producer_and_artifact_are_bound_to_exact_approval(self):
        selection = self.select()
        self.assertEqual(selection["artifact_id"], 19)
        self.assertEqual(selection["source_commit"], self.source)
        self.assertEqual(selection["artifact"], dict(size=40, sha256=self.digest))
        with self.assertRaisesRegex(PacketError, "metadata differs"):
            self.select("c" * 64)
        self.routes[f"{API}/runs/32/attempts/2"]["head_branch"] = "unreviewed"
        with self.assertRaisesRegex(PacketError, "selected main commit"):
            self.select()

    def test_signing_accepts_the_previous_manual_workflow_and_rejects_other_producers(self):
        metadata = self.routes[f"{API}/runs/32/attempts/2"]
        metadata["path"] = ".github/workflows/ci.yml"
        self.assertEqual(self.select()["artifact_id"], 19)
        for workflow in ("unsigned-package-macos-arm64.yml", "unsigned-package-linux.yml", "other.yml"):
            with self.subTest(workflow=workflow), self.assertRaisesRegex(PacketError, "selected main commit"):
                metadata["path"] = f".github/workflows/{workflow}"
                self.select()

    def test_selected_source_determines_the_rehearsal_version_and_tree(self):
        with patch("stage_github_macos_signing_input.git") as git:
            for version in ("0.3.2", "0.3.3", "0.3.4"):
                git.side_effect = [f'[package]\nname="qleisli"\nversion="{version}"'.encode(), b"f" * 40]
                self.assertEqual(source_product(self.source), (version, "f" * 40))
                self.assertEqual(git.call_args_list[-2].args[-1], f"{self.source}:Cargo.toml")
                self.assertEqual(git.call_args.args[-1], f"{self.source}^{{tree}}")
            git.side_effect = [b'[package]\nname="qleisli"\nversion="0.3.5"']
            with self.assertRaisesRegex(PacketError, "unsupported unsigned"):
                source_product(self.source)
            with self.assertRaisesRegex(PacketError, "exact unsigned"):
                source_product("main")

    def test_unsigned_probes_bind_both_executables_and_product(self):
        payload = {CLI: dict(sha256="a" * 64), CHECKER: dict(sha256="b" * 64)}
        executables = {"qleisli": "a" * 64, "qleisli-kernel": "b" * 64}
        wide = dict(format="qleisli.packaged-wide-phase-preflight", version=1,
                    product_version="0.3.3", executables=executables)
        verify_wide_observation(dict(payload=payload, wide_phase=wide), "0.3.3")
        for mutation in (dict(version=True), dict(product_version="0.3.2"), dict(format="unknown"),
                         *(dict(executables=executables | {name: "0" * 64}) for name in executables)):
            with self.subTest(mutation=mutation), self.assertRaisesRegex(PacketError, "wide-phase"):
                verify_wide_observation(dict(payload=payload, wide_phase=wide | mutation), "0.3.3")

    def test_wrong_digest_stops_before_opening_zip_or_writing_component(self):
        selection = self.select()
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "unverified.zip"
            component = Path(directory) / "component.pkg"
            archive.write_bytes(b"not an archive")
            with self.assertRaisesRegex(PacketError, "downloaded archive differs"):
                read_component(archive, selection, component, Path(directory) / "staged")
            self.assertFalse(component.exists())
            self.assertFalse((Path(directory) / "staged").exists())

    def gmp_bundle(self, directory, shipped=b"pinned archive"):
        header, library = b"#define __GNU_MP_VERSION 6\n", b"pinned archive"
        gmp = load_baselines()["gmp"]
        receipt = dict(
            format="qleisli.gmp-build", version=1, target=self.target,
            source=dict(name=gmp["tarball"], sha256=gmp["sha256"], size=gmp["size"]),
            configure=dict(host="core2-apple-darwin", build="core2-apple-darwin",
                           path=["x86_64/core2", "x86_64", "generic"]),
            environment=dict(MACOSX_DEPLOYMENT_TARGET="15.0"),
            header=dict(sha256=sha256(header).hexdigest(), version="6.3.0", limb_bits=64, nail_bits=0),
            library=dict(sha256=sha256(library).hexdigest(), minimum_macos="15.0"),
        )
        receipt_bytes = json.dumps(receipt).encode()
        binding = dict(receipt_sha256=sha256(receipt_bytes).hexdigest(),
                       library_sha256=receipt["library"]["sha256"], header_sha256=receipt["header"]["sha256"])
        paired = dict(format="qleisli.paired-native-build", version=1, target=self.target,
                                source_commit=self.source, gmp=binding, checker=dict(sha256="c" * 64),
                                cli=dict(sha256="d" * 64, link_map=dict(gmp_archive_sha256=binding["library_sha256"])))
        archive = Path(directory) / "unsigned.zip"
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr("evidence/gmp-build.json", receipt_bytes)
            bundle.writestr("evidence/paired-native-build.json", json.dumps(paired))
            bundle.writestr("gmp-install/include/gmp.h", header)
            bundle.writestr("gmp-install/lib/libgmp.a", shipped)
        report = dict(payload={CHECKER: dict(sha256="c" * 64), CLI: dict(sha256="d" * 64)},
                      deployment=dict(minimum_macos="15.0", image_minimum_macos={CHECKER: "15.0", CLI: "15.0"}))
        return archive, report, binding, paired

    def test_signing_reuses_the_unsigned_gmp_prefix_bound_by_both_receipts(self):
        with tempfile.TemporaryDirectory() as directory:
            archive, report, binding, _ = self.gmp_bundle(directory)
            staged = Path(directory) / "staged"
            with zipfile.ZipFile(archive) as bundle:
                self.assertEqual(read_gmp(bundle, report, self.source, self.target, staged), ("15.0", binding))
            self.assertEqual((staged / "gmp-install/lib/libgmp.a").read_bytes(), b"pinned archive")
            self.assertEqual(sha256((staged / "gmp-build.json").read_bytes()).hexdigest(),
                             binding["receipt_sha256"])

    def test_signing_refuses_gmp_bytes_another_link_or_floor_did_not_use(self):
        cases = (
            ("prefix", "the GMP prefix differs"),
            ("cli", "does not bind this package"),
            ("floor", "reviewed macOS floor"),
        )
        for case, message in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                archive, report, _, paired = self.gmp_bundle(directory)
                if case == "prefix":
                    archive.unlink()
                    archive, report, _, paired = self.gmp_bundle(directory, shipped=b"rebuilt archive")
                elif case == "cli":
                    report["payload"][CLI]["sha256"] = "e" * 64
                else:
                    report["deployment"]["image_minimum_macos"][CLI] = "15.7.9"
                with zipfile.ZipFile(archive) as bundle, self.assertRaisesRegex(PacketError, message):
                    read_gmp(bundle, report, self.source, self.target, Path(directory) / "staged")


if __name__ == "__main__":
    unittest.main()
