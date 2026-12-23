#!/usr/bin/env python3
"""Check protected dispatch, immutable build inputs and signed trial boundaries.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import base64
from copy import deepcopy
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import test_v033_acquisition as fixtures
import v034_clock as clock
import v034_companion as build
import v034_inputs as inputs
import v034_install as install
import v034_native as native
import v034_public as public
import v034_pair_use as paired
import v034_pair_checks as paired_checks
import v034_macos as mac
import v034_trial as trial
import v034_tool_images as images
from v034_transfer import SECRET, digest, put


def plan():
    return dict(format="qleisli.v034-native-plan", version=1, controller="a" * 40, source="b" * 40,
                tree="c" * 40, base="d" * 40, approval="e" * 40, challenge="f" * 32, phase="measure",
                companion=build.COMPANION, support_sha256=build.pin(b"archive"), requirements_sha256=digest(b"scope"),
                support=dict(run_id=11, attempt=1, artifact_id=12, zip_sha256="a" * 64),
                hosts={target: {"modes": ["build-a", "build-b"]} for target in build.TARGETS})


def dispatch(data):
    raw = build.encode(data)
    return inputs.dispatch(raw, digest(raw), "a" * 40)


class AcquisitionClock(unittest.TestCase):
    def setUp(self):
        self.ref = dict(start=self.tick(99), end=self.tick(100), date="Thu, 01 Jan 1970 00:01:40 GMT",
                        age=0, source_id=clock.TIME_SOURCE)
        self.acquisition = dict(stage="candidate", clock="system_utc", time_source_id=clock.TIME_SOURCE,
                                acquired_at=101, expires_at=164, max_offline_seconds=50)

    @staticmethod
    def tick(wall, mono=None):
        return dict(utc_ns=wall * clock.SECOND, monotonic_ns=((wall if mono is None else mono) + 10) * clock.SECOND)

    def test_public_reference_and_elapsed_time(self):
        clock.check(self.ref, self.acquisition, self.tick(102))
        clock.check(self.ref, self.acquisition, self.tick(102), self.tick(150))
        with self.assertRaises(ValueError):
            clock.NoRedirect().redirect_request()
        self.assertEqual(clock.TIME_SOURCE, build.pin(build.encode(clock.RULE)))

    def test_unusable_reference(self):
        for field, value in (("age", True), ("age", 2), ("age", -1), ("date", "not UTC"),
                             ("date", "Thu, 01 Jan 1970 00:01:46 GMT"), ("date", "Thu, 01 Jan 1970 00:01:33 GMT"),
                             ("source_id", "other"), ("start", self.tick(88)), ("end", self.tick(98))):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                clock.check_reference(dict(self.ref, **{field: value}))

    def test_public_clock_cannot_reuse_the_candidate_pin(self):
        self.assertEqual(clock.source_id("candidate"), clock.TIME_SOURCE)
        public_id = clock.source_id("public")
        self.assertNotEqual(public_id, clock.TIME_SOURCE)
        published = dict(self.acquisition, stage="public", time_source_id=public_id)
        observed = dict(self.ref, source_id=public_id)
        clock.check(observed, published, self.tick(102))
        for ref, receipt in ((observed, self.acquisition), (self.ref, published),
                             (self.ref, dict(self.acquisition, stage="public"))):
            with self.assertRaises(ValueError):
                clock.check(ref, receipt, self.tick(102))
        with self.assertRaises(ValueError):
            clock.reference("unsupported")
        self.assertEqual(len({clock.source_id(s) for s in ("candidate", "public", "pair", "installed")}), 4)

    def test_receipt_binding_drift_and_deadlines(self):
        for change in (dict(time_source_id="other"), dict(clock="local"), dict(acquired_at=99),
                       dict(acquired_at=103), dict(expires_at=110), dict(max_offline_seconds=9)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                clock.check(self.ref, self.acquisition | change, self.tick(102), self.tick(110))
        for finish in (self.tick(101), self.tick(103, 101), self.tick(115, 105),
                       self.tick(151), self.tick(150, 151), self.tick(165)):
            with self.subTest(finish=finish), self.assertRaises(ValueError):
                clock.check(self.ref, self.acquisition, self.tick(102), finish)

    def test_response_is_unique_fresh_and_credential_free(self):
        from email.message import Message
        from unittest.mock import MagicMock

        for status, redirect, count, ages in ((200, False, 1, []), (200, False, 1, ["1"]),
                                              (200, True, 1, []), (403, False, 1, []), (200, False, 0, []),
                                              (200, False, 2, []), (200, False, 1, ["0", "1"]),
                                              (200, False, 1, ["-1"]), (200, False, 1, ["2"])):
            response = MagicMock(status=status, url="other" if redirect else clock.RULE["source"], headers=Message())
            for _ in range(count):
                response.headers["Date"] = self.ref["date"]
            for value in ages:
                response.headers["Age"] = value
            with patch.object(clock.urllib.request, "build_opener") as opener, \
                    patch.object(clock, "sample", side_effect=[self.tick(99), self.tick(100)]):
                opener.return_value.open.return_value.__enter__.return_value = response
                if status == 200 and not redirect and count == 1 and ages in ([], ["1"]):
                    self.assertEqual(clock.reference(), self.ref | dict(age=int(ages[0]) if ages else 0))
                else:
                    with self.assertRaises(ValueError):
                        clock.reference()
                request = opener.return_value.open.call_args.args[0]
                self.assertEqual(request.full_url, clock.RULE["source"])
                self.assertEqual(set(k.lower() for k in request.headers), {"pragma", "cache-control", "user-agent"})
                self.assertIsNone(request.data)
                self.assertEqual(opener.call_args.args[0].proxies, {})


class Controller(unittest.TestCase):
    def test_public_job_has_one_secret_step_and_one_success_only_record(self):
        workflow = (inputs.CONTROLLER / ".github/workflows/v034-native-qualification.yml").read_text()
        self.assertNotIn("pull_request", workflow)
        self.assertNotIn("write", workflow)
        self.assertIn("github.ref_protected", workflow)
        self.assertIn("github.actor_id == '26708589'", workflow)
        self.assertIn("github.run_attempt == '1'", workflow)
        self.assertEqual(workflow.count("environment: qleisli-v034-qualification"), 1)
        self.assertEqual(workflow.count("bash scripts/check_v034_environment.sh"), 2)
        self.assertEqual(workflow.count("secrets."), 1)
        self.assertIn("secrets." + SECRET, workflow)
        self.assertIn("matrix.target != 'x86_64-unknown-linux-gnu'", workflow)
        self.assertEqual(workflow.count("persist-credentials: false"), workflow.count("uses: actions/checkout@"))
        self.assertEqual(workflow.count("actions/upload-artifact@"), 1)
        self.assertIn("if: success()\n        uses: actions/upload-artifact@", workflow)
        paths = [s.strip() for s in workflow.splitlines() if s.strip().startswith("path:")]
        self.assertEqual(paths, ["path: companion", "path: ${{ env.MEASURE }}/observation.json"])
        order = ["v034_inputs.py fetch", "secrets." + SECRET, "v034_transfer.py open", "worktree add",
                 "repository: MGYamada/qlirgo", "v034_native.py", "actions/upload-artifact@"]
        indices = [workflow.index(s) for s in order]
        self.assertEqual(indices, sorted(indices))
        self.assertIn("ref: " + build.COMPANION, workflow)
        self.assertIn("report: ${{ env.MEASURE }}/legacy.json", workflow)
        for variable, output in (("LEGACY_KERNEL", "checker"), ("LEGACY_KERNEL_SHA256", "sha256")):
            self.assertIn(variable + ": ${{ steps.legacy.outputs." + output + " }}", workflow)
        self.assertNotIn("include-hidden-files: true", workflow)

    def test_native_matrix_and_scope_cannot_select_other_runners(self):
        data = plan()
        _, rows = dispatch(data)
        self.assertEqual(len(rows), 6)
        self.assertEqual({(row["target"], row["runner"]) for row in rows},
                         set(zip(build.TARGETS, ("macos-15", "macos-15-intel", "ubuntu-24.04"))))
        for field, value in (("version", True), ("challenge", "1"), ("phase", "publish"),
                             ("controller", "b" * 40), ("source", "main"), ("companion", "0" * 40),
                             ("hosts", {}), ("hosts", {"self-hosted": {"modes": ["build-a"]}})):
            with self.subTest(field=field), self.assertRaises(ValueError):
                dispatch(dict(data, **{field: value}))
        for modes in ([], ["build-a"] * 2, ["online"], ["replay"]):
            with self.subTest(modes=modes), self.assertRaises(ValueError):
                dispatch(dict(data, hosts={build.GNU: {"modes": modes}}))
        with self.assertRaises(ValueError):
            inputs.dispatch(build.encode(data), "f" * 64, data["controller"])
        duplicate = b'{"version":1,' + build.encode(data)[1:]
        with self.assertRaises(ValueError):
            inputs.dispatch(duplicate, digest(duplicate), data["controller"])

    def test_plan_is_bounded_and_rejects_undeclared_inputs(self):
        data = plan()
        dispatch(data)
        for changed in (dict(data, extra=0), dict(data, support=dict(data["support"], attempt=False)),
                        dict(data, support=dict(data["support"], path="other")),
                        dict(data, hosts={build.GNU: dict(modes=["build-b"], documents={})})):
            with self.assertRaises(ValueError):
                dispatch(changed)
        too_large = build.encode(data) + b" " * 48001
        with self.assertRaises(ValueError):
            inputs.dispatch(too_large, digest(too_large), data["controller"])

    def test_recheck_owner_ref_and_attempt_on_runner(self):
        raw = build.encode(plan())
        env = dict(GITHUB_REPOSITORY=inputs.REPO, GITHUB_REPOSITORY_ID="1388276590", GITHUB_ACTOR_ID="26708589",
                   GITHUB_ACTOR="MGYamada", GITHUB_REF="refs/heads/main", GITHUB_REF_PROTECTED="true",
                   GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_RUN_ATTEMPT="1",
                   GITHUB_SHA="a" * 40, GITHUB_WORKFLOW_SHA="a" * 40,
                   PLAN_SHA256=digest(raw), NATIVE_PLAN=base64.b64encode(raw).decode())
        with patch.object(inputs, "git", return_value=b"a" * 40), patch.dict(os.environ, env, clear=True):
            self.assertEqual(inputs.inputs()[0], plan())
            for key in env:
                with self.subTest(field=key), patch.dict(os.environ, {key: "2"}), self.assertRaises(ValueError):
                    inputs.inputs()

    def test_changed_hosted_record_does_not_select_a_download(self):
        item = dict(full_name=inputs.REPO)
        selected = plan()["support"]
        metadata = dict(id=11, run_attempt=1, head_sha="c", head_branch="main", event="push", repository=item,
                        head_repository=item, path=".github/workflows/ci.yml", status="completed", conclusion="success")
        inputs.verify_run(metadata, selected, "ci.yml", "c", "push")
        for name in metadata:
            wrong = dict(metadata)
            wrong[name] = dict(full_name="unknown") if name.endswith("repository") else "other"
            with self.subTest(name=name), self.assertRaises(ValueError):
                inputs.verify_run(wrong, selected, "ci.yml", "c", "push")
        with self.assertRaises(ValueError):
            inputs.verify_run(metadata, dict(selected, attempt=True), "ci.yml", "c", "push")

    def test_download_has_both_zip_and_member_checks(self):
        raw = io.BytesIO()
        with zipfile.ZipFile(raw, "w") as archive:
            archive.writestr("pkg", b"selected")
        data = raw.getvalue()
        self.assertEqual(inputs.member(data, "pkg", 8), b"selected")
        with self.assertRaises(ValueError):
            inputs.member(data, "pkg", 7)
        with self.assertRaises(ValueError):
            inputs.member(data, "../pkg", 8)
        artifact = dict(id=12, name="package", expired=False, workflow_run=dict(id=11, head_sha="c"),
                        digest=build.pin(data), size_in_bytes=len(data))
        selected = dict(plan()["support"], zip_sha256=digest(data))
        with patch.object(inputs, "verify_run"), patch.object(inputs, "api", return_value=artifact), \
                patch.object(inputs.subprocess, "check_output", return_value=data) as get:
            self.assertEqual(inputs.download(selected, "ci.yml", "c", "package", "pkg"), b"selected")
            get.return_value = data[:-1] + b"X"
            with self.assertRaises(ValueError):
                inputs.download(selected, "ci.yml", "c", "package", "pkg")
            artifact["expired"] = True
            with self.assertRaises(ValueError):
                inputs.download(selected, "ci.yml", "c", "package", "pkg")
            self.assertEqual(get.call_count, 2)

    def test_companion_has_exact_modes_paths_and_bytes(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in build.TOOLS:
            put(root / name, name.encode())
            (root / name).chmod(0o755)
        path = root / "archive"
        identities = build.pack(root, path)
        self.assertEqual(identities, build.pack(root, root / "second"))
        self.assertEqual(path.read_bytes(), (root / "second").read_bytes())
        receipt = dict(executables=identities, companion_asset=build.identity(path.read_bytes()))
        build.install(path, receipt, root / "tools")
        self.assertEqual(sorted(p.name for p in (root / "tools").iterdir()), sorted(build.TOOLS))
        with self.assertRaises(ValueError):
            build.install(path, dict(receipt, companion_asset={}), root / "changed")
        identities["qlirgo"] = build.identity(b"other")
        with self.assertRaises(ValueError):
            build.install(path, receipt, root / "other")

    def test_only_current_native_baselines_are_accepted(self):
        with patch.object(build.native.platform, "freedesktop_os_release", return_value={"VERSION_ID": "24.04",
                          "ID": "ubuntu", "PRETTY_NAME": "Ubuntu 24.04"}), \
             patch.object(build.native.platform, "system", return_value="Linux"), \
             patch.object(build.native.platform, "machine", return_value="x86_64"), \
             patch.object(build.native.os, "confstr", return_value="glibc 2.39") as libc:
            self.assertEqual(build.native_host(build.GNU)["libc"], "2.39")
            libc.return_value = "glibc 2.40"
            with self.assertRaises(ValueError):
                build.native_host(build.GNU)
        with patch("sign_macos_package.require_native_target"), patch.object(build.native.platform, "mac_ver",
                return_value=("27.3", (), "")), self.assertRaises(ValueError):
            build.native_host(build.TARGETS[0])


class PairedInstallation(unittest.TestCase):
    def test_separate_hosts_routes_and_stages(self):
        for route in ("crates_io", "prebuilt"):
            for target in build.TARGETS:
                is_static = target == build.GNU and route == "prebuilt"
                companion = paired.MUSL if is_static else target
                for stage in ("pair", "installed"):
                    approval = dict(route=route, target=target, companion_target=companion, stage=stage)
                    record = dict(route=route, target=target, companion_target=companion,
                                  candidate_id=build.pin(b"candidate"), public_id=build.pin(b"public"))
                    if stage == "installed":
                        record.update(schema=1, pair_id=build.pin(b"pair"))
                    else:
                        record.update(schema=2, test_scope=dict(stage=stage))
                    self.assertEqual(paired.routes(approval, record), route)
                    for name, wrong in (("schema", 3), ("schema", True), ("route", "other"), ("companion_target", "other"),
                                        ("target", "other"), ("candidate_id", record["public_id"]),
                                        ("pair_id", None if stage == "installed" else build.pin(b"self"))):
                        with self.subTest(route=route, target=target, stage=stage, field=name), self.assertRaises(ValueError):
                            paired.routes(approval, dict(record, **{name: wrong}))
                    alternate = "installed" if stage == "pair" else "pair"
                    with self.assertRaises(ValueError):
                        paired.routes(dict(approval, stage=alternate), record)
                    if target == build.GNU:
                        wrong = build.GNU if is_static else paired.MUSL
                        with self.assertRaises(ValueError):
                            paired.routes(dict(approval, companion_target=wrong), dict(record, companion_target=wrong))

    def test_install_requires_a_distinct_request_and_replay_requires_its_pin(self):
        host = build.TARGETS[0]
        installer = dict(installer_sha256=build.pin(b"installer"))
        replay = dict(replay_sha256=build.pin(b"issued"))
        modes = ("online", "fresh_offline")
        for phase, stage, passes in (("installed", "installed", modes), ("pair_initial", "pair", modes),
                                     ("pair_replay", "pair", ("replay",))):
            for mode in passes:
                report = dict(phase=phase, target=host, mode=mode)
                control = dict(stage=stage, target=host)
                if phase == "installed":
                    report.update(installer)
                if mode == "replay":
                    control.update(replay)
                paired.check_pass(report, control)
                for key, values in (("phase", ("measure", "candidate", "public_initial")),
                                    ("target", (build.GNU,)), ("mode", set((*modes, "replay", "unknown")) - set(passes))):
                    for value in values:
                        with self.assertRaises(ValueError):
                            paired.check_pass(dict(report, **{key: value}), control)
                changed = dict(report, **installer)
                if phase == "installed":
                    del changed["installer_sha256"]
                with self.assertRaises(ValueError):
                    paired.check_pass(changed, control)
                changed = dict(control, **replay)
                if mode == "replay":
                    del changed["replay_sha256"]
                with self.assertRaises(ValueError):
                    paired.check_pass(report, changed)

    def test_refusal_requires_the_specific_failure(self):
        response = dict(format="qlirgo.result", version=2, command="doctor", outcome="error", result=None,
                        diagnostics=[dict(id="pair_qualification", message="the selected image is revoked")])
        tool = Path("/test/qlirgo")

        def inspect(value, status=1):
            binary = subprocess.CompletedProcess([], status, stdout=build.encode(value))
            with patch.object(paired_checks.subprocess, "run", return_value=binary):
                return paired_checks.refusal(tool, ["doctor"], tool.parent, {}, "pair_qualification", "is revoked")

        self.assertEqual(inspect(response)["id"], "pair_qualification")
        for change in [dict(outcome="ok"), dict(result={}), dict(version=1), dict(diagnostics=[]),
                       dict(diagnostics=[dict(id="other", message="is revoked")]),
                       dict(diagnostics=[dict(id="pair_qualification", message="wrong path")])]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                inspect(response | change)
        with self.assertRaises(ValueError):
            inspect(response, 0)

    def test_unavailable_backend_is_not_a_completed_test(self):
        binary = Path("/test/qlirgo")
        report = dict(format="qlirgo.result", version=2, command="test", outcome="error",
                      result=dict(backend=dict(name="QLT", status="unavailable", reason="not_implemented")),
                      diagnostics=[dict(id="backend_unavailable", message="QLT execution is not implemented.")])
        with patch.object(paired_checks.subprocess, "run") as cmd:
            cmd.return_value = subprocess.CompletedProcess([], 1, stdout=build.encode(report))
            paired_checks.refusal(binary, ["test"], binary.parent, {}, "backend_unavailable")
            report["result"]["backend"]["status"] = "success"
            cmd.return_value = subprocess.CompletedProcess([], 1, stdout=build.encode(report))
            with self.assertRaises(ValueError):
                paired_checks.refusal(binary, ["test"], binary.parent, {}, "backend_unavailable")

    def test_fresh_layout_and_inventory(self):
        def fixture(work, route):
            root = work / "pair-source"
            (root / "bin").mkdir(parents=True)
            files, executables = {}, {}
            for name in sorted({"bin/" + k for k in build.TOOLS} | paired.EXTRAS[route]):
                path = root / name
                raw = ("test-only " + name).encode()
                put(path, raw)
                files[name] = build.identity(raw)
                if name.startswith("bin/"):
                    path.chmod(0o700)
                    executables[path.name] = files[name]
                else:
                    path.chmod(0o600)
            return dict(files=files, executables=executables), dict(executables=executables, route=route)

        def protected(path):
            # Test directories can be below a shared system temporary directory.
            if path.resolve(strict=True) != path or path.stat().st_mode & 0o022:
                raise ValueError("unexpected local path")

        with patch.object(trial, "private", side_effect=protected):
            for route, relative in (("crates_io", "tracked/bin"), ("prebuilt", "bundle/lib/qlirgo/paired/bin")):
                with tempfile.TemporaryDirectory() as tmp:
                    work = Path(tmp).resolve()
                    spec, snapshot = fixture(work, route)
                    installed = paired.install(work, spec, snapshot)
                    self.assertEqual(installed, work / relative)
                    for name in spec["files"]:
                        self.assertEqual((installed.parent / name).read_bytes(), (work / "pair-source" / name).read_bytes())
                    with self.assertRaises(ValueError):
                        paired.install(work, spec, snapshot)
                for change in ("missing", "extra", "modified", "linked", "mode", "bound"):
                    with self.subTest(route=route, change=change), tempfile.TemporaryDirectory() as tmp:
                        work = Path(tmp).resolve()
                        spec, snapshot = fixture(work, route)
                        tools = work / "pair-source/bin"
                        file = tools / "qlirgo"
                        if change == "missing":
                            (tools.parent / sorted(paired.EXTRAS[route])[0]).unlink()
                        elif change == "extra":
                            put(tools.parent / "unexpected", b"additional")
                        elif change == "modified":
                            file.write_bytes(b"other")
                        elif change == "linked":
                            file.unlink()
                            file.symlink_to(tools / "qlilint")
                        elif change == "mode":
                            file.chmod(0o600)
                        else:
                            snapshot["executables"] = dict(spec["executables"], qlirgo=build.identity(b"other"))
                        with self.assertRaises(ValueError):
                            paired.install(work, spec, snapshot)
                        self.assertFalse((work / relative).exists())

    def test_linux_static_bundle_has_no_dynamic_loader_or_libraries(self):
        image = dict(kind="DYN", interpreter=[], needed=[], soname=[], runpath=[])
        path = Path("/test/bin/qlirgo")
        with patch.object(images.elf, "run"), patch.object(images.elf, "parse_elf", return_value=image):
            self.assertEqual(images.linux_image(path, {}, static=True)["startup"], {})
            for key in ("interpreter", "needed", "soname", "runpath", "kind"):
                with self.subTest(field=key), patch.dict(image, {key: "other"}), self.assertRaises(ValueError):
                    images.linux_image(path, {}, static=True)


class FirstUse(unittest.TestCase):
    def test_image_correlation_requires_complete_exact_uuid_paths_and_addresses(self):
        exe = Path("/Library/Qleisli/0.3.4/bin/qleisli")
        paths = [str(exe), mac.DYLD, mac.DIRECT[1]]
        vm = "\n".join(f"__TEXT {i}000-{i}fff [ 4K] SM=COW {path}" for i, path in enumerate(paths, 1))
        vm += "\n__TEXT total 3"
        uuids = [mac.uuid(str(i) * 32) for i in (1, 2, 3)]
        sampled = "Binary Images:\n" + "\n".join(
            f"0x{i}000 - 0x{i}fff image <{u}> {p}" for i, (p, u) in enumerate(zip(paths, uuids), 1))
        mapped = mac.mappings(vm, exe)
        self.assertEqual(mac.correlate(sampled, exe, uuids[0], mapped), dict(zip(paths, uuids)))
        for changed in (vm.replace("total 3", "total 4"), vm.replace(paths[-1], "/tmp/x.dylib"),
                        vm.replace(paths[-1], paths[1]), vm.splitlines()[0]):
            with self.assertRaises(ValueError):
                mac.mappings(changed, exe)
        for changed in (sampled.replace(uuids[0], uuids[1]), sampled.replace("0x2000", "0x2100"),
                        sampled.replace(paths[-1], "/tmp/x.dylib"), sampled.rsplit("\n", 1)[0]):
            with self.assertRaises(ValueError):
                mac.correlate(changed, exe, uuids[0], mapped)

    def test_sample_masks_only_the_installed_program_with_matching_uuid_and_address(self):
        ids = [mac.uuid(str(i) * 32) for i in (1, 2, 3)]
        for name in ("qleisli", "qleisli-kernel"):
            exe = Path("/Library/Qleisli/0.3.4/bin") / name
            paths = [str(exe), mac.DYLD, mac.DIRECT[1]]
            vm = "\n".join(f"__TEXT {i}000-{i}fff [ 4K] SM=COW {p}" for i, p in enumerate(paths, 1))
            vm += "\n__TEXT total 3"
            mapped = mac.mappings(vm, exe)
            for mask in ("/Library/Qleisli/*/" + name, "/Library/*/" + name):
                sample = "Binary Images:\n" + "\n".join(
                    f"0x{i}000 - 0x{i}fff image <{u}> {p}"
                    for i, (p, u) in enumerate(zip([mask, *paths[1:]], ids), 1))
                self.assertEqual(mac.correlate(sample, exe, ids[0], mapped), dict(zip(paths, ids)))
                with self.assertRaises(ValueError):
                    mac.mappings(vm.replace(str(exe), mask), exe)
                for changed in (sample.replace(ids[0], ids[1]), sample.replace("0x1000", "0x1100"),
                                sample.replace(mask, "/Library/Other/*/" + name),
                                sample.replace(mask, "/Library/Qleisli/0.3.3/bin/" + name),
                                sample.replace(mask, mask + ".dylib"), sample.replace(paths[2], mask),
                                sample.replace(mask, "/Library/Qleisli/*/other")):
                    with self.subTest(mask=mask, changed=changed), self.assertRaises(ValueError):
                        mac.correlate(changed, exe, ids[0], mapped)
        self.assertFalse(mac.executable_spelling("/Library/Qleisli/*/qleisli", Path("/tmp/qleisli")))
        self.assertFalse(mac.executable_spelling("/Library/*/lib.dylib", Path("/Library/Qleisli/0.3.4/bin/lib.dylib")))

    def test_resolve_required_edges_and_keep_unloaded_weak_declarations(self):
        extra = "/usr/lib/extra.dylib"
        weak = "/usr/lib/weak.dylib"
        ids = {p: mac.uuid(str(i) * 32) for i, p in enumerate((*mac.DIRECT, extra), 1)}

        def dyld(*args, **kwargs):
            lines = []
            for path in args[4:]:
                lines.extend([f"{path} [arm64e]:", "-uuid:", ids[path], "-dependents:"])
                if path == mac.DYLD:
                    lines.extend([extra, "weak " + weak])
            return "\n".join(lines)

        with patch.object(mac, "command", side_effect=dyld), patch.object(mac.platform, "machine", return_value="arm64"):
            result = mac.resolve_system({mac.DYLD: ids[mac.DYLD]})
            self.assertEqual(set(result), set(ids))
            self.assertEqual(result[mac.DYLD]["dependencies"][1], dict(attributes="weak", observed=False, path=weak))
            with self.assertRaises(ValueError):
                mac.resolve_system({mac.DYLD: ids[extra]})
        with self.assertRaises(ValueError):
            mac.dependency_rows(dyld("", "", "", "", mac.DYLD).replace(extra, "/tmp/x"), [mac.DYLD], "arm64")

    def test_tool_edges_use_the_upstream_baseline(self):
        path = Path("/tools/qlirgo")
        libs = {name: {"uuid": mac.uuid(str(i) * 32)} for i, name in enumerate(mac.DIRECT, 1)}
        declared = dict(deployment=dict(minimum="15.0"), rpaths=[],
                        dependencies=[dict(install_name=p) for p in mac.DIRECT[:2]])
        with patch.object(images.macho, "inspect", return_value=declared):
            result = images.mac_image(path, build.TARGETS[0], libs)
            self.assertEqual(result["os_dependencies"][0]["uuid"], libs[mac.DYLD]["uuid"])
            for field, value in (("rpaths", ["/usr/local/lib"]), ("deployment", dict(minimum="15.1")),
                                 ("dependencies", [dict(install_name="/usr/local/lib/libgmp.dylib")])):
                with patch.dict(declared, {field: value}), self.assertRaises(ValueError):
                    images.mac_image(path, build.TARGETS[0], libs)
        loader = "/lib64/" + images.elf.LOADER_NAME
        policy = dict(interpreter=loader, os_libraries={images.elf.LOADER_NAME: {}, "libc.so.6": {}})
        elf = dict(kind="DYN", interpreter=[loader], soname=[], runpath=[], needed=["libc.so.6"])
        startup = {name: "/" + name for name in policy["os_libraries"]}
        with patch.object(images.elf, "parse_elf", return_value=elf), patch.object(images.elf, "run"), \
                patch.object(images.elf, "parse_startup", return_value=startup), \
                patch.object(images.elf, "bound_os_file", return_value={}):
            self.assertEqual(set(images.linux_image(path, policy)["startup"]), set(startup))
            for field, value in (("interpreter", ["/other"]), ("needed", ["libgmp.so"]), ("runpath", ["$ORIGIN"])):
                with patch.dict(elf, {field: value}), self.assertRaises(ValueError):
                    images.linux_image(path, policy)
            with patch.dict(startup, {}, clear=True), self.assertRaises(ValueError):
                images.linux_image(path, policy)

    def test_network_probes_distinguish_connected_and_isolated_modes(self):
        for target in (build.GNU, build.TARGETS[0]):
            for disconnected in (True, False):
                expectation = "denied" if disconnected else "connected"
                with patch.object(install.socket, "create_connection") as connect, \
                        patch.object(install, "check_isolation") as check_isolation:
                    self.assertEqual(install.check_network(100, target != build.GNU, disconnected), expectation)
                    self.assertEqual((connect.call_count, check_isolation.call_count),
                                     (int(not disconnected), int(disconnected)))
                    connect.side_effect = check_isolation.side_effect = RuntimeError
                    with self.assertRaises(RuntimeError):
                        install.check_network(100, target != build.GNU, disconnected)


def legacy_fixture(work):
    pins = native.load_pins()
    entry = pins["targets"][build.GNU]
    assert "checker_sha256" not in entry
    old = work / "legacy/bin/qleisli-kernel"
    old.parent.mkdir(parents=True)
    data = b"legacy fixture"
    put(old, data)
    old.chmod(0o755)
    archive = work / "legacy" / entry["archive"]
    with tarfile.open(archive, "w:gz") as bundle:
        bundle.add(old, arcname="release/bin/qleisli-kernel")
    entry["archive_sha256"] = digest(archive.read_bytes())
    receipt = dict(format="qleisli.legacy-kernel", version=1, product_version="0.3.1", route="release",
                   checker=str(old), checker_sha256=digest(data), target=build.GNU,
                   archive=dict(filename=entry["archive"], sha256=entry["archive_sha256"]))
    put(work / "legacy.json", build.encode(receipt))
    return pins, {"LEGACY_KERNEL": str(old), "LEGACY_KERNEL_SHA256": digest(data)}, receipt


class LegacyControl(unittest.TestCase):
    def test_linux_only_pins_the_archive(self):
        entry = native.load_pins()["targets"][build.GNU]
        self.assertEqual(set(entry), {"archive", "archive_sha256"})
        path = Path("/tmp/legacy/bin/qleisli-kernel")
        sha = "91e02b43202a653ac302670ab734adc4cc90695b807df743b039845fe913ba5f"
        record = dict(format="qleisli.legacy-kernel", version=1, product_version="0.3.1",
                      route="release", checker=str(path), checker_sha256=sha, target=build.GNU,
                      archive=dict(filename=entry["archive"], sha256=entry["archive_sha256"]))
        self.assertEqual(native.legacy_identity(build.GNU, record, path, sha), sha)
        for key, value in (("checker_sha256", "0" * 64), ("product_version", "0.3.4"), ("version", True),
                           ("route", "tag-build"), ("target", "another"), ("checker", "/tmp/other"),
                           ("archive", dict(record["archive"], sha256="0" * 64))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                native.legacy_identity(build.GNU, record | {key: value}, path, sha)

    def test_changed_release_archive_or_checker_is_rejected(self):
        for change in ("archive", "checker", "mixed", "action"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as folder:
                root = Path(folder).resolve()
                pins, env, receipt = legacy_fixture(root)
                if change == "archive":
                    (root / "legacy" / receipt["archive"]["filename"]).write_bytes(b"different")
                if change in ("checker", "mixed"):
                    Path(receipt["checker"]).write_bytes(b"substitution!")
                if change in ("action", "mixed"):
                    env["LEGACY_KERNEL_SHA256"] = digest(b"substitution!")
                if change == "mixed":
                    receipt["checker_sha256"] = env["LEGACY_KERNEL_SHA256"]
                    (root / "legacy.json").write_bytes(build.encode(receipt))
                with patch.object(native, "load_pins", return_value=pins), patch.dict(os.environ, env), self.assertRaises(ValueError):
                    native.legacy_control(root, build.GNU)
                self.assertFalse((root / "old-checker").exists())

    def test_both_macs_still_require_the_direct_checker_pin(self):
        pins = native.load_pins()
        checker = Path("/tmp/bin/qleisli-kernel")
        for target in ("aarch64-apple-darwin", "x86_64-apple-darwin"):
            entry = pins["targets"][target]
            sha = entry["checker_sha256"]
            report = dict(format="qleisli.legacy-kernel", version=1, product_version="0.3.1", target=target,
                          route=native.choose_route(target, entry), checker=str(checker), checker_sha256=sha)
            if "archive" in entry:
                report["archive"] = dict(filename=entry["archive"], sha256=entry["archive_sha256"])
            else:
                report["source"] = {k: pins["source"][k] for k in ("tag", "commit", "toolchain")}
            self.assertEqual(native.legacy_identity(target, report, checker, sha), sha)
            with self.assertRaises(ValueError):
                native.legacy_identity(target, dict(report, checker_sha256="0" * 64), checker, "0" * 64)


class AcquiredTrial(unittest.TestCase):
    def setUp(self):
        fixture = fixtures.Acquisition034()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.policy["time_source_id"] = clock.TIME_SOURCE
        fixture.snap["test_scope"]["time_source_id"] = clock.TIME_SOURCE
        self.receipt = fixture.verify()
        self.fixture = fixture
        self.root = fixture.root.resolve()
        self.host = dict(policy_sha256=self.receipt["policy_sha256"], os_abi="test",
                         authority_sha256=self.receipt["key_sha256"])
        self.report = dict(source="a" * 40, requirements_sha256=digest(b"criteria"), mode="online", phase="initial",
                           target=build.GNU, acquisition=self.receipt, platform={}, challenge="b" * 32,
                           run_id=10, attempt=1, controller="c" * 40, plan_sha256="f" * 64)
        public = {name: self.root / name for name in native.PUBLIC}
        public.update({"authority.pub": fixture.args.key, "policy.sig": fixture.args.signature})
        self.host["documents"] = {name: base64.b64encode(p.read_bytes()).decode() for name, p in public.items()}

    def test_dispatch_binds_public_files_and_signing_artifacts(self):
        data = plan()
        host = deepcopy(self.host)
        host.update(build_sha256=build.pin(b"build"), platform_sha256=build.pin(b"host"), modes=["online"])
        data.update(hosts={build.GNU: host}, phase="initial")
        self.assertEqual(dispatch(data)[1][0]["mode"], "online")
        record = data["support"]
        target = build.TARGETS[0]
        mac = dict(host, signed_controller="a" * 40, transfer_sha256="c" * 64, apple_team="X" * 10,
                   envelope=dict(record, artifact_id=13), receipts=dict(record, artifact_id=14))
        data["hosts"][target] = mac
        self.assertEqual(len(dispatch(data)[1]), 2)
        for key, value in (("signed_controller", "main"), ("receipts", mac["envelope"]),
                           ("apple_team", "none"), ("receipts", dict(record, run_id=99)),
                           ("envelope", dict(record, attempt=2)), ("envelope", dict(record, artifact_id=True)),
                           ("transfer_sha256", "other")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                dispatch(dict(data, hosts={target: dict(mac, **{key: value})}))
        for filename in ("authority.key", "policy.json", "authority.pub", "policy.sig", "issued.json"):
            documents = dict(host["documents"], **{filename: "e30="})
            with self.subTest(filename=filename), self.assertRaises(ValueError):
                dispatch(dict(data, hosts={build.GNU: dict(host, documents=documents)}))
        with self.assertRaises(ValueError):
            dispatch(dict(data, phase="replay", hosts={build.GNU: dict(host, modes=["replay"])}))

    def test_retain_exact_trial_bytes_and_reject_substitutions(self):
        self.check_trial_bytes("candidate")

    def test_public_uses_the_exact_candidate_parent(self):
        self.fixture.advance("public", "candidate")
        self.receipt = self.fixture.verify()
        self.report.update(phase="public_initial", acquisition=self.receipt)
        self.check_trial_bytes("public")

    def check_pair(self, route, target):
        self.fixture.advance("public", "candidate")
        self.fixture.advance("pair", route)
        self.fixture.route(route, build.GNU, target)
        self.receipt = self.fixture.verify()
        self.report.update(phase="pair_initial", acquisition=self.receipt)
        self.check_trial_bytes("pair")

    def test_registry_uses_gnu_and_both_parents(self):
        self.check_pair("crates_io", build.GNU)

    def test_prebuilt_uses_musl_and_both_parents(self):
        self.check_pair("prebuilt", "x86_64-unknown-linux-musl")

    def check_trial_bytes(self, stage):
        snapshot = self.fixture.snap
        files = {"/test/" + name: item["sha256"] for name, item in snapshot["executables"].items()}
        control = trial.trial_control(self.report, "/prefix", "/bin", "/project/Qlirgo.toml")
        receipt = self.fixture.receipt(stage, "online", 138, snapshot.get("candidate_id"))
        receipt["subject"]["public_id"] = snapshot.get("public_id")
        receipt["environment_id"] = control["environment_id"]
        observation = {k: self.receipt[k] for k in ("snapshot_sha256", "revocations_sha256", "revocations_as_of")}
        observation.update(route=self.receipt["route"], checker_path="/prefix/bin/qleisli-kernel",
                           checker_sha256=snapshot["executables"]["kernel"]["sha256"], native_requests=1, verification_time=138,
                           upstream_target=build.GNU, companion_target=self.receipt["companion_target"],
                           compatibility_sha256=snapshot["compatibility_id"], declared_rinfty_write_profile="wide_gmp",
                           components=[dict(path=k, sha256=v) for k, v in files.items()])
        checks = [dict(name=k, status="ready", tool=dict(executable_sha256=files["/test/" + k]))
                  for k in ("qlilint", "qlifmt", "qlidoc")]
        checks.append(dict(name="native_checker", status="ready"))
        doctor = dict(qualification=deepcopy(observation), checks=checks)
        check = dict(qualification=deepcopy(observation), source_count=1, input_id=receipt["qrate_input_id"],
                     qleisli_check=dict(status="passed"),
                     native_decisions=dict(complete=True, count=1, requests_checked=1,
                                           checker_paths=[observation["checker_path"]]),
                     effective_std=dict(std=dict(content_id=snapshot["std_content_id"])))

        def make_result():
            inner = dict(doctor=build.encode(doctor).decode(), check=build.encode(check).decode().rstrip())
            for k, v in inner.items():
                receipt[k + "_sha256"] = build.pin(v.encode())
            body = build.encode(receipt)
            return dict(**inner, receipt=body.decode(), receipt_sha256=build.pin(body), trial_only=True,
                        release_authority=False, control_sha256=build.pin(build.encode(control)))

        def validate(result):
            return trial.validate(result, control, snapshot, self.receipt, files, 139)

        original = make_result()
        self.assertEqual(validate(original), original)
        for k, v in (("stage", "public" if stage == "pair" else "pair"), ("candidate_id", build.pin(b"other")), ("public_id", build.pin(b"self"))):
            with patch.dict(receipt["subject"], {k: v}), self.assertRaises(ValueError):
                validate(make_result())
        for name in original:
            bad = original[name] + " " if isinstance(original[name], str) else not original[name]
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate(dict(original, **{name: bad}))
        for record, key, value in ((receipt, "environment_id", build.pin(b"wrong")),
                                   (check["qualification"], "route", "other"),
                                   (doctor["qualification"], "companion_target", "other"),
                                   (receipt, "acquired_at", 134), (check, "source_count", 0),
                                   (doctor["qualification"], "verification_time", 137),
                                   (check["native_decisions"], "requests_checked", 2),
                                   (check["native_decisions"], "checker_paths", []),
                                   (check["qleisli_check"], "status", "rejected"),
                                   (check["native_decisions"], "complete", False), (checks[0], "status", "other"),
                                   (check["effective_std"]["std"], "content_id", build.pin(b"wrong")),
                                   (doctor["qualification"], "checker_path", "/ambient/bin/qleisli-kernel"),
                                   (check["qualification"], "native_requests", 0),
                                   (check["qualification"], "components", observation["components"][1:])):
            with self.subTest(key=key), patch.dict(record, {key: value}), self.assertRaises(ValueError):
                validate(make_result())

    def test_authority_and_clock_are_checked_before_use(self):
        native.bind_acquisition(self.receipt, self.report, build.GNU, "online", self.host)
        for name in ("source_commit", "requirements_sha256", "target", "companion_target", "os_abi", "key_sha256",
                     "policy_sha256", "stage", "route", "clock", "product_version"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                native.bind_acquisition(dict(self.receipt, **{name: "other"}), self.report, build.GNU, "online", self.host)
        with self.assertRaises(ValueError):
            native.bind_acquisition(self.receipt, self.report, build.GNU, "replay", self.host)
        for now in (136, 153, 180):
            with self.assertRaises(ValueError):
                trial.unexpired(self.receipt, now)
        trial.unexpired(self.receipt, 152)

    def test_only_exact_public_files_and_reviewed_key(self):
        for name in ("issued.json", "../other", "policy.key"):
            changed = deepcopy(self.host)
            changed["documents"][name] = "YWJj"
            with self.assertRaises(ValueError):
                native.record_inputs(self.root, changed, False)
        with self.assertRaises(ValueError):
            native.record_inputs(self.root, self.host, True)
        stored = native.record_inputs(self.root, self.host, False)
        self.assertEqual((stored / "policy.sig").read_bytes(), self.fixture.args.signature.read_bytes())
        new = self.root / "bad"
        new.mkdir()
        with self.assertRaises(ValueError):
            native.record_inputs(new, dict(self.host, authority_sha256=build.pin(b"other")), False)

    def test_acquisition_precedes_installer_and_rejects_changed_bytes(self):
        tools = {name: self.fixture.snap["executables"][name] for name in build.TOOLS}
        self.report["build"] = dict(executables=tools, support_crate=build.identity(b"support"),
                                    companion_asset=build.identity(b"companion"))
        self.host.update(build_sha256=build.pin(build.encode(self.report["build"])),
                         platform_sha256=build.pin(build.encode({})))
        put(self.root / build.SUPPORT, b"support")
        put(self.root / build.ARCHIVE, b"companion")
        put(self.root / native.upstream(build.GNU), b"upstream")
        put(self.root / "scope.json", build.encode(dict(source_audit=dict(std_content_id=build.pin(b"stdlib")))))
        policy, legacy_env, receipt = legacy_fixture(self.root)
        ref = dict(start=AcquisitionClock.tick(136), end=AcquisitionClock.tick(137),
                   date="Thu, 01 Jan 1970 00:02:17 GMT", age=0, source_id=clock.TIME_SOURCE)
        with patch.dict(os.environ, legacy_env), patch.object(native, "load_pins", return_value=policy), \
                patch.object(clock, "reference", return_value=ref), patch.object(clock, "sample", return_value=AcquisitionClock.tick(138)):
            selected = native.select(self.root, self.report, self.host)
        self.assertEqual(self.report["legacy_receipt"], receipt)
        self.assertEqual(self.report["legacy_sha256"], legacy_env["LEGACY_KERNEL_SHA256"])
        self.assertEqual((self.root / "old-checker").read_bytes(), b"legacy fixture")
        self.assertEqual(self.report["clock_reference"], ref)
        self.assertEqual(self.report["clock_acquired"], AcquisitionClock.tick(138))
        self.assertEqual(selected, install.snapshot_file(self.root, self.report))
        (self.root / self.report["package"]).write_bytes(b"other")
        with self.assertRaises(ValueError):
            install.snapshot_file(self.root, self.report)

    def test_replay_is_a_separate_environment_and_control(self):
        a = trial.trial_control(self.report, "/prefix", "/bin", "/project/Qlirgo.toml")
        b = trial.trial_control(dict(self.report, mode="fresh_offline"), "/prefix", "/bin", "/project/Qlirgo.toml")
        self.receipt["replay_sha256"] = build.pin(b"issued")
        c = trial.trial_control(dict(self.report, mode="replay"), "/prefix", "/bin", "/project/Qlirgo.toml")
        self.assertEqual(len({x["environment_id"] for x in (a, b, c)}), 3)
        self.assertEqual(c["pass"], dict(kind="replay", issued_sha256=self.receipt["replay_sha256"]))
        self.assertNotIn("issued_sha256", a["pass"])
        with self.assertRaises(ValueError):
            trial.validate({"trial_only": True, "release_authority": True}, a, {}, self.receipt, {}, 137)


class PublicRelease(unittest.TestCase):
    def setUp(self):
        fixture = fixtures.Acquisition034()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.fixture = fixture
        self.folder = fixture.root / "downloads"
        self.folder.mkdir()
        fixture.advance("public", "candidate")
        self.receipt = fixture.verify()
        self.files = {n: n.encode() for n in public.NAMES - {"SHA256SUMS"}}
        self.files[public.filename(build.GNU)] = b"upstream"
        self.files["SHA256SUMS"] = "".join(digest(self.files[n]) + "  " + n + "\n"
                                          for n in sorted(self.files)).encode()
        self.assets = {n: dict(id=120 + i, **build.identity(self.files[n]))
                       for i, n in enumerate(sorted(self.files))}
        key = " ".join(fixture.args.key.read_text().split()[:2])
        fingerprint = subprocess.check_output(["ssh-keygen", "-lf", fixture.args.key, "-E", "sha256"],
                                              text=True).split()[1]
        self.selection = dict(id=20, tag_object="1" * 40, tag_key=key, tag_fingerprint=fingerprint, assets=self.assets)
        self.release = dict(id=20, tag_name=public.TAG, html_url=public.ORIGIN + "/releases/tag/" + public.TAG,
                            immutable=True, draft=False, prerelease=False, published_at="2026-12-20T00:00:00Z",
                            assets=[dict(name=n, id=a["id"], size=a["bytes"], digest=a["sha256"],
                                         browser_download_url=public.DOWNLOAD + n, state="uploaded") for n, a in self.assets.items()])

    def test_release_checks_every_identity_and_exact_anonymous_bytes(self):
        def remote(url, limit):
            return (build.encode(self.release) if url == public.API + "tags/" + public.TAG
                    else self.files[url.removeprefix(public.DOWNLOAD)])

        for target in build.TARGETS:
            folder = self.folder / target
            folder.mkdir()
            with patch.object(public, "verify_tag", autospec=True, return_value="1" * 40) as verify, \
                    patch.object(public, "anonymous", side_effect=remote) as get:
                public.acquire(self.selection, "a" * 40, target, folder)
            self.assertEqual(verify.call_args.args[:2], (public.TAG, "a" * 40))
            self.assertEqual(get.call_count, 3)
            self.assertEqual(get.call_args.args[0], public.DOWNLOAD + public.filename(target))
            self.assertEqual(public.observation(self.selection, target, folder)["package"],
                             self.assets[public.filename(target)])
            (folder / public.filename(target)).write_bytes(b"changed")
            with self.assertRaises(ValueError):
                public.observation(self.selection, target, folder)
        for key, bad in (("draft", True), ("prerelease", True), ("immutable", False), ("id", 21),
                         ("published_at", None), ("tag_name", "v0.3.3"), ("assets", self.release["assets"][:-1])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                public.manifest(build.encode(dict(self.release, **{key: bad})), self.selection)
        for key, bad in (("id", True), ("digest", build.pin(b"different")), ("browser_download_url", "https://example.org/"),
                         ("state", "pending"), ("size", 1), ("name", "../INSTALL.md")):
            changed = deepcopy(self.release)
            changed["assets"][0][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                public.manifest(build.encode(changed), self.selection)
        with patch.dict(self.assets["INSTALL.md"], url="https://example.org/"), self.assertRaises(ValueError):
            public.decision(self.selection)
        with patch.object(public, "verify_tag", return_value="2" * 40), self.assertRaises(ValueError):
            public.tag(self.selection, "a" * 40)
        for key, bad in (("tag_fingerprint", "other"), ("tag_object", "main"), ("id", True),
                         ("tag_key", self.selection["tag_key"] + "\n"), ("assets", {})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                public.decision(dict(self.selection, **{key: bad}))
        for filename in ("SHA256SUMS", public.filename(build.GNU)):
            with patch.object(public, "verify_tag", return_value="1" * 40), \
                    patch.object(public, "anonymous", side_effect=remote), \
                    patch.dict(self.files, {filename: b"changed"}), self.assertRaises(ValueError):
                public.acquire(self.selection, "a" * 40, build.GNU, self.folder)

    def test_anonymous_download_omits_job_authentication(self):
        with patch.dict(os.environ, GH_TOKEN="ignored"), patch.object(subprocess, "check_output", return_value=b"test") as run:
            self.assertEqual(public.anonymous(public.DOWNLOAD + "INSTALL.md", 4), b"test")
            self.assertEqual(run.call_args.kwargs["env"], {"LC_ALL": "C"})
            args = run.call_args.args[0]
            self.assertEqual(args[1], "--disable")
            self.assertEqual(args.count("=https"), 2)
            self.assertNotIn("ignored", str(args))
            with self.assertRaises(ValueError):
                public.anonymous(public.DOWNLOAD + "INSTALL.md", 3)
            with self.assertRaises(ValueError):
                public.anonymous("https://example.org/INSTALL.md", 10)

    def test_public_trial_requires_the_candidate_replay_and_rejects_transfer_fields(self):
        names = inputs.PUBLIC | {"previous-replay.json"}
        paths = {name: self.fixture.root / name for name in names}
        paths.update({"authority.pub": self.fixture.args.key, "policy.sig": self.fixture.args.signature})
        docs = {name: base64.b64encode(path.read_bytes()).decode() for name, path in paths.items()}
        host = dict(modes=["online", "fresh_offline"], build_sha256=build.pin(b"build"),
                    platform_sha256=build.pin(b"platform"), documents=docs, os_abi="test",
                    policy_sha256=self.receipt["policy_sha256"], authority_sha256=self.receipt["key_sha256"])
        p = dict(plan(), phase="public_initial", release=self.selection, hosts={build.GNU: host})
        mac = dict(host, apple_team="A" * 10)
        p["hosts"][build.TARGETS[0]] = mac
        self.assertEqual(len(dispatch(p)[1]), 4)
        before = native.record_inputs(self.folder, host, False, published=True)
        self.assertEqual((before / "previous-replay.json").read_bytes(), paths["previous-replay.json"].read_bytes())
        scope = dict(phase="public_initial", source="a" * 40, requirements_sha256=digest(b"criteria"))
        native.bind_acquisition(self.receipt, scope, build.GNU, "online", host)
        with self.assertRaises(ValueError):
            native.bind_acquisition(self.receipt, dict(scope, phase="initial"), build.GNU, "online", host)
        with self.assertRaises(ValueError):
            dispatch(dict(p, phase="initial"))
        with self.assertRaises(ValueError):
            dispatch(dict(p, hosts={build.TARGETS[0]: dict(mac, envelope=p["support"])}))
        with self.assertRaises(ValueError):
            dispatch({k: v for k, v in p.items() if k != "release"})
        with patch.dict(docs, {}):
            del docs["previous-replay.json"]
            with self.assertRaises(ValueError):
                dispatch(p)
        replay = dict(p, phase="public_replay", hosts={build.GNU: dict(host, modes=["replay"])})
        with self.assertRaises(ValueError):
            dispatch(replay)
        docs["issued.json"] = base64.b64encode(b"{}").decode()
        self.assertEqual(dispatch(replay)[1][0]["mode"], "replay")
        workflow = (inputs.CONTROLLER / ".github/workflows/v034-native-qualification.yml").read_text()
        self.assertIn("(needs.plan.outputs.phase == 'initial' || needs.plan.outputs.phase == 'replay') &&", workflow)


if __name__ == "__main__":
    unittest.main()
