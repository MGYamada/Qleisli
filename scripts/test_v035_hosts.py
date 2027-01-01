#!/usr/bin/env python3
"""Run the v0.3.5 and v0.3.6 host checks on disposable unsigned inputs. Never grant approval.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import check_host_source as sources
import check_paired_checker as smoke
from check_distribution import File
from check_ratification_packet import ROOT
from check_release_ready import digest
import check_unsigned_hosts as unsigned
import check_v035_unsigned as v035_unsigned
import check_v036_unsigned as v036_unsigned
import macos_distribution as mac
import rust_notices
import stage_github_macos_signing_input as stage
from test_macos_distribution import mac_inputs
import native_measurement as native
import v035_measure
import v036_measure
from v035_companion import GNU, TOOLS, VERSION, encode, identity, pin

SOURCE = dict(commit="a" * 40, tree="b" * 40, clean=True)
LOCKS = {name: digest(name.encode()) for name in unsigned.companion.WORKSPACES}
PIN = dict(version=VERSION, commit="c" * 40, locks=LOCKS, linter="qlilint")
TOOLS_SHA = {name: digest(name.encode()) for name in TOOLS}
STD = {"stdlib/Qlirgo.toml": digest(b"manifest"), "stdlib/src/gate.qli": digest(b"gate")}
LEGACY = b"old checker fixture"
COMPILER = {name: dict(sha256=digest(name.encode())) for name in ("Cargo.toml", "Cargo.lock")}
SUPPORT_FILES = {"Cargo.toml": File(b'[package]\nname = "qleisli-tooling"\nversion = "0.3.5"\n'),
                 "stdlib/Qlirgo.toml": File(b"manifest"), "stdlib/src/gate.qli": File(b"gate")}


def support_fixture(version, files):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w:gz") as archive:
        for name, item in (files | {"Cargo.toml.orig": files["Cargo.toml"]}).items():
            member = tarfile.TarInfo(f"qleisli-tooling-{version}/" + name)
            member.size = len(item.data)
            archive.addfile(member, io.BytesIO(item.data))
    return stream.getvalue()


CRATE = support_fixture(VERSION, SUPPORT_FILES)


def pairing(version=VERSION):
    raw = (f'format = 1\n[support-pair."{version}"]\nversion = "{version}"\ncommit = "{PIN["commit"]}"\n'
           f'linter = "qlilint"\n[support-pair."{version}".locks]\n')
    return (raw + "".join(f'"{key}" = "{value}"\n' for key, value in LOCKS.items())).encode()


def artifact(index):
    return dict(run_id=index, attempt=1, artifact_id=10 + index, zip_sha256=digest(str(index).encode()))


def plan():
    return dict(format="qleisli.v035-native-plan", version=1, phase="measure", source=SOURCE["commit"],
                tree=SOURCE["tree"], controller="d" * 40, base="e" * 40, approval="f" * 40, challenge="1" * 32,
                requirements_sha256=digest(b"criteria"), support=artifact(1), support_sha256=pin(b"support"),
                companion=PIN["commit"], companion_tree="2" * 40, environment_id=11, branch_policy_id=12)


class HostSource(unittest.TestCase):
    def test_explicit_selection_requires_the_version_and_both_source_ids(self):
        def run(version=VERSION, selected=VERSION, tree=SOURCE["tree"], commit=SOURCE["commit"],
                publish="false", status=b"", config=None, unsigned=False):
            manifest = f'[package]\nname="qleisli"\nversion="{version}"\npublish={publish}\n'.encode()
            def get(_root, *args):
                self.assertEqual(args[0], "--no-replace-objects")
                if args[1] == "status":
                    return status
                return {"HEAD": SOURCE["commit"].encode(), "HEAD^{tree}": SOURCE["tree"].encode(),
                        SOURCE["commit"] + ":Cargo.toml": manifest,
                        SOURCE["commit"] + ":" + sources.PIN: pairing(version) if config is None else config}[args[-1]]
            with patch.object(sources, "git", side_effect=get):
                return sources.select(ROOT, commit, tree, selected, unsigned=unsigned)

        for version in ("0.3.4", VERSION, "0.3.6"):
            self.assertEqual(run(version=version, selected=version), version)
        for version in ("0.3.2", "0.3.3", "0.3.4", VERSION, "0.3.6"):
            self.assertEqual(run(version=version, tree="", selected=None, unsigned=True), version)
        for change in (dict(selected="0.3.4"), dict(tree=""), dict(tree="1" * 40), dict(commit="main"),
                       dict(config=pairing("0.3.4")), dict(status=b" M Cargo.lock"), dict(selected=None),
                       dict(publish="true"), dict(version="0.3.7", selected="0.3.7"),
                       dict(version="0.3.7", tree="", selected=None, unsigned=True)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                run(**change)

    def test_rehearsal_receipts_cannot_select_a_signing_profile(self):
        self.assertEqual(stage.SIGNING_VERSIONS, ("0.3.2", "0.3.3", "0.3.4"))
        manifest = b'[package]\nname="qleisli"\nversion="0.3.5"\npublish=false\n'
        with patch.object(stage, "git", side_effect=[manifest, manifest, manifest, SOURCE["tree"].encode()]):
            for version in (None, "0.3.4"):
                with self.assertRaisesRegex(ValueError, "unsupported unsigned"):
                    stage.source_product(SOURCE["commit"], unsigned_version=version)
            self.assertEqual(stage.source_product(SOURCE["commit"], unsigned_version=VERSION),
                             (VERSION, SOURCE["tree"]))
        records = mac_inputs(SOURCE["commit"], SOURCE["tree"], VERSION)
        self.assertEqual(mac.unsigned_inputs(encode(records), VERSION), records)
        with self.assertRaises(ValueError):
            mac.unsigned_inputs(encode(records), "0.3.4")
        self.assertEqual(mac.input_path(VERSION), "release/v0.3.5-unsigned-macos.json")
        with patch.object(stage, "git", side_effect=[manifest, SOURCE["tree"].encode(), manifest]):
            self.assertEqual(stage.source_product(SOURCE["commit"], distribution=True), (VERSION, SOURCE["tree"]))
            with self.assertRaisesRegex(ValueError, "exclusive"):
                stage.source_product(SOURCE["commit"], unsigned_version=VERSION, distribution=True)
        for target in records:
            with self.assertRaises(ValueError):
                mac.signing_input(records[target])
            self.assertNotEqual(mac.component(target, VERSION)[1], records[target]["install_location"])
            self.assertEqual(mac.component(target, "0.3.6")[1], "/Library/Qleisli/0.3.6")
            with self.assertRaises(ValueError):
                mac.component(target, "0.3.7")

    def test_recorded_refusals_require_unchanged_executables(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            a, b, out = root / "qleisli", root / "qleisli-kernel", root / "report.json"
            a.write_bytes(b"cli")
            b.write_bytes(b"checker")
            with patch.object(smoke, "smoke", side_effect=lambda *_args, **_kw: b.write_bytes(b"changed")):
                with self.assertRaisesRegex(ValueError, "changed pair"):
                    smoke.record_smoke(a, b, out)
            self.assertFalse(out.exists())
            with patch.object(smoke, "smoke", return_value={"refusals": {}}) as exercise:
                smoke.record_smoke(a, b, out)
                exercise.assert_called_once_with(a, b, require_bound_identity=True)
            self.assertEqual(json.loads(out.read_bytes())["executables"][b.name], digest(b"changed"))


class Measurements(unittest.TestCase):
    measure = v035_measure.PROFILE
    label = "v035"
    version = "0.3.5"

    def setUp(self):
        super().setUp()
        self.addCleanup(os.umask, os.umask(0o077))

    def selection(self):
        return plan() | dict(format=f"qleisli.{self.label}-native-plan")

    def test_measurement_is_manual_and_read_only(self):
        path = ROOT / f".github/workflows/{self.label}-native-qualification.yml"
        workflow = path.read_text()
        self.assertEqual(self.measure.version, self.version)
        self.assertEqual(self.measure.label, self.label)
        self.assertEqual(self.measure.environment, f"qleisli-{self.label}-qualification")
        self.assertIn("\non:\n  workflow_dispatch:\n", workflow)
        self.assertNotRegex(workflow, r"secrets\.|: write|pull_request|continue-on-error|installer |codesign")
        self.assertIn("github.ref_protected", workflow)
        self.assertIn("github.run_attempt == '1'", workflow)
        self.assertIn("environment: " + self.measure.environment, workflow)
        self.assertIn("ref: $" + "{{ needs.plan.outputs.companion }}", workflow)
        self.assertIn("mode: [build-a, build-b]", workflow)
        for target, runner in native.hosted.RUNNERS.items():
            self.assertIn(f"target: {target}\n            runner: {runner}", workflow)
        self.assertEqual(workflow.count("persist-credentials: false"), workflow.count("actions/checkout@"))
        self.assertEqual(workflow.count("actions/upload-artifact@"), 1)
        self.assertIn("path: $" + "{{ env.MEASURE }}/observation.json", workflow)
        positions = [workflow.index(f"{self.label}_measure.py " + name)
                     for name in ("plan", "fetch", "measure", "compare")]
        self.assertEqual(positions, sorted(positions))
        self.assertNotIn("GH_TOKEN", workflow[positions[1]:])

    def test_selection_has_no_installer_public_phase_or_unpinned_companion(self):
        original = self.selection()
        def parse(value):
            raw = encode(value)
            return self.measure.dispatch(raw, digest(raw), original["controller"])
        self.assertEqual(parse(original), original)
        other = "v036" if self.label == "v035" else "v035"
        with self.assertRaises(ValueError):
            parse(original | dict(format=f"qleisli.{other}-native-plan"))
        for change in (dict(phase="public_initial"), dict(phase="initial"), dict(phase="replay"),
                       dict(format="qleisli.v034-native-plan"), dict(version=True), dict(transfer={}),
                       dict(companion="main"), dict(companion_tree="not pinned"), dict(source="a" * 39),
                       dict(support=artifact(1) | dict(attempt=False)), dict(controller="0" * 40),
                       dict(environment_id=True), dict(branch_policy_id=0), dict(support_sha256="b" * 64)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                parse(original | change)
        with self.assertRaises(ValueError):
            self.measure.dispatch(encode(original), "0" * 64, original["controller"])

    def test_environment_requires_exact_owner_and_main_only(self):
        env = dict(GITHUB_ACTOR="example", GITHUB_ACTOR_ID="23")
        owner = dict(type="User", reviewer=dict(login="example", id=23))
        rules = [dict(type="required_reviewers", reviewers=[owner])]
        config = dict(name=self.measure.environment, id=11, can_admins_bypass=False, protection_rules=rules,
                      deployment_branch_policy=dict(protected_branches=False, custom_branch_policies=True))
        policies = dict(total_count=1, branch_policies=[dict(type="branch", name="main", id=12)])
        def check():
            with patch.object(native.hosted, "api", side_effect=[config, policies]):
                self.measure.check_environment(self.selection(), env)
        check()
        for obj, edit in ((config, dict(id=12)), (config, dict(can_admins_bypass=True)),
                          (config, dict(name="old")), (config, dict(protection_rules=[])),
                          (rules[0], dict(reviewers=[owner, owner])), (owner, dict(type="Team")),
                          (owner["reviewer"], dict(id=12)), (policies, dict(total_count=2)),
                          (policies["branch_policies"][0], dict(type="tag")),
                          (policies["branch_policies"][0], dict(id=13)),
                          (policies["branch_policies"][0], dict(name="*"))):
            with self.subTest(change=edit), patch.dict(obj, edit), self.assertRaises(ValueError):
                check()

    def test_missing_approval_stops_before_any_download(self):
        candidate = self.selection()
        with (patch.object(native.hosted, "protected_dispatch",
                           return_value=(encode(candidate), digest(encode(candidate)), candidate["controller"])),
              patch.dict(os.environ, GITHUB_ACTOR="operator", GITHUB_TRIGGERING_ACTOR="operator",
                         GITHUB_RUN_ID="19", TARGET=GNU, MODE="build-a", MEASURE="/no-build"),
              patch.object(self.measure, "check_environment"), patch.object(native, "native_host"),
              patch.object(native.hosted, "git", return_value=b""),
              patch.object(native.hosted, "read", side_effect=FileNotFoundError("no approval")),
              patch.object(native.hosted, "fetch_support") as download,
              self.assertRaises(FileNotFoundError)):
            self.measure.main("fetch")
        download.assert_not_called()

    def test_measurement_uses_the_pinned_companion_and_support_version(self):
        selected = self.selection()
        expected = native.Pair(self.version, selected["companion"], selected["companion_tree"])
        raw = encode(selected)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            env = dict(GITHUB_ACTOR="operator", GITHUB_TRIGGERING_ACTOR="operator", GITHUB_RUN_ID="19",
                       PLAN_SHA256=digest(raw), TARGET=GNU, MODE="build-a", MEASURE=str(work), RUST_BIN="/rust")
            with (patch.dict(os.environ, env, clear=True),
                  patch.object(native.hosted, "protected_dispatch",
                               return_value=(raw, digest(raw), selected["controller"])),
                  patch.object(native, "native_host"), patch.object(self.measure, "review") as review,
                  patch.object(native.hosted, "fetch_support") as fetch,
                  patch.object(native, "clean_candidate", return_value=SOURCE),
                  patch.object(native, "platform_record", return_value={}),
                  patch.object(native, "build", return_value={}) as build):
                self.measure.main("fetch")
                review.assert_called_once_with(selected)
                fetch.assert_called_once_with(selected, work, f"qleisli-tooling-{self.version}.crate")
                (work / expected.support).write_bytes(b"support")
                (work / "product").mkdir()
                for key in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL"):
                    with self.subTest(key=key), patch.dict(os.environ, {key: "fixture"}), self.assertRaises(ValueError):
                        self.measure.main("measure")
                build.assert_not_called()
                self.measure.main("measure")
                build.assert_called_once_with(work, work / "product", native.hosted.CONTROLLER / "companion",
                                              Path("/rust"), dict(selected, target=GNU), expected)
                observation = json.loads((work / "observation.json").read_bytes())
                self.assertIs(observation["release_authority"], False)
                self.assertEqual(observation["format"], f"qleisli.{self.label}-native-measurement")
                self.assertEqual(observation["plan_sha256"], digest(raw))

    def test_repeated_observations_must_match_on_every_host(self):
        candidate = self.selection()
        with (tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PLAN_SHA256=digest(encode(candidate))),
              patch.object(native.hosted, "git", return_value=pairing(self.version))):
            folder = Path(tmp)
            for target in native.TARGETS:
                for mode in native.MODES:
                    report = self.measure.context(candidate, 19, target, mode)
                    self.assertEqual(report["format"], f"qleisli.{self.label}-native-measurement")
                    platform = (dict(os="Ubuntu 24.04", architecture="x86_64", libc="2.39", baseline=pin(b"images"),
                                     libraries=["libc"]) if target == GNU else
                                dict(os="15.1", architecture="arm64" if target.startswith("aarch") else "x86_64",
                                     build="sample", xcode="sample"))
                    locks = {k: dict(original_lock_sha256=v, linked_lock_sha256=v) for k, v in LOCKS.items()}
                    command = ["cargo", "build", "--frozen", "--release"]
                    graphs = {name: dict(packages=1, sha256="sha256:" + sha) for name, sha in LOCKS.items()}
                    pair = dict(source=PIN["commit"], tree=candidate["companion_tree"], upstream=SOURCE["commit"],
                                target=target, locks=locks, support_crate=identity(b"support"), graphs=graphs,
                                rustc=f"release: 1.99.1\nhost: {target}", cargo="cargo 1.99.1 (test)",
                                commands=[[*command, "--bins"], [*command, "--example", "review_pair_trial"]],
                                strip="none", remap_root=f"/qleisli-{self.label}",
                                executables={tool: identity(tool.encode()) for tool in TOOLS},
                                companion_asset=identity(b"archive"), reviewer=identity(b"reviewer"))
                    report.update(started=10, completed=15, build=pair, platform=platform)
                    path = folder / f"measurement-{self.label}-{target}-{mode}-19-1" / "observation.json"
                    path.parent.mkdir()
                    path.write_bytes(encode(report))
            def compare():
                return self.measure.compare_all(folder, candidate, 19)
            self.assertEqual(set(compare()), set(native.TARGETS))
            for obj, change in ((graphs["."], dict(packages=True)), (pair, dict(commands=[["cargo", "build"]])),
                                (pair, dict(rustc="unverified")), (pair, dict(remap_root="/qleisli-v034"))):
                with self.subTest(change=change), patch.dict(obj, change), self.assertRaises(ValueError):
                    self.measure.compare(pair, platform, candidate, target, LOCKS)
            for obj, change in ((pair, dict(source="f" * 40)), (pair, dict(tree="1" * 40)),
                                (platform, dict(os="other")), (pair, dict(reviewer=identity(b"different"))),
                                (locks["."], dict(linked_lock_sha256="0" * 64)),
                                (report, dict(run_id=20)), (report, dict(release_authority=0)),
                                (report, dict(mode="build-a")), (report, dict(attempt=True))):
                with self.subTest(change=change), patch.dict(obj, change), self.assertRaises(ValueError):
                    path.write_bytes(encode(report))
                    compare()
            path.parent.rename(folder / "wrong-host")
            with self.assertRaises(ValueError):
                compare()


class Measurements036(Measurements):
    measure = v036_measure.PROFILE
    label = "v036"
    version = "0.3.6"

    def test_scope_binds_original_push_artifact_companion_and_mac_inputs(self):
        selected = self.selection()
        path = "release/v0.3.6-unsigned-macos.json"
        raw = encode(mac_inputs(selected["source"], selected["tree"], self.version))
        scope = dict(distribution=dict(required_targets=sorted(native.TARGETS)),
                     source_audit=dict(support_input=selected["support"].copy()),
                     companion=dict(tree=selected["companion_tree"], published=False),
                     validation=dict(push_run=selected["support"]["run_id"]),
                     macos_inputs=dict(path=path, sha256=digest(raw)))
        with (patch.object(self.measure, "check_environment") as environment,
              patch.object(native.hosted, "approved_scope", return_value=scope) as checked,
              patch.object(native.hosted, "git", return_value=raw) as source,
              patch.object(native, "read_file", return_value=raw)):
            self.assertEqual(self.measure.review(selected), scope)
            environment.assert_called_once_with(selected, os.environ)
            criteria = v036_measure.criteria
            checked.assert_called_once_with(selected, criteria.check, criteria.APPROVAL, criteria.REQUIREMENTS,
                                            selected["companion"])
            source.assert_called_once_with("show", selected["base"] + ":" + path)
            for row, change in ((scope["companion"], dict(tree="3" * 40)), (scope["companion"], dict(published=0)),
                                (scope["source_audit"]["support_input"], dict(artifact_id=404)),
                                (scope["source_audit"]["support_input"], dict(zip_sha256=digest(b"other"))),
                                (scope["source_audit"]["support_input"], dict(attempt=True)),
                                (scope["distribution"], dict(required_targets=[GNU])),
                                (scope["macos_inputs"], dict(path="release/v0.3.5-unsigned-macos.json")),
                                (scope["macos_inputs"], dict(sha256=digest(b"old")))):
                with self.subTest(change=change), patch.dict(row, change), self.assertRaises(ValueError):
                    self.measure.review(selected)


def receipt(name, **values):
    return dict(format="qleisli." + name, version=1, **values)


def source_logs(files, target, images, pair):
    """Generate inert records in the format of the four opt-in source exercises."""
    trial = unsigned.companion
    def log(name, data):
        files[unsigned.TOOLS + name] = data
        return digest(data)
    workspaces = {}
    for name, sha in LOCKS.items():
        path = (Path(name).name or "qlirgo") + ".log"
        workspaces[name] = dict(original_lock_sha256=sha, linked_lock_sha256=sha,
                                test_log_sha256=log(path, name.encode()))
    probes = {}
    for probe in trial.PROBES:
        raw = (f"test qlirgo::qualification::tests::{probe} ... ok\n"
               "test result: ok. 1 passed; 0 failed; 0 ignored; 0 filtered out\n").encode()
        probes[probe] = log(probe.split("::")[-1] + ".log", raw)
    tools = {name: dict(name=name, version=VERSION, qleisli_version=VERSION, executable_sha256="sha256:" + sha)
             for name, sha in TOOLS_SHA.items()}
    rows = [dict(name=name, status="ready", tool=tools[name]) for name in TOOLS[1:]]
    rows.append(dict(name="native_checker", status="ready", tool=None))
    std = dict(edition="2026", version=VERSION, manifest_sha256="sha256:" + STD["stdlib/Qlirgo.toml"],
               modules=[dict(name="std::gate", sha256="sha256:" + STD["stdlib/src/gate.qli"])])
    shared = dict(tool=tools["qlirgo"], effective_std=dict(qleisli_version=VERSION, std=std))
    native = dict(complete=True, requests_checked=1, count=2, checker_paths=["/test/bin/qleisli-kernel"],
                  concrete_ir_roots=dict(local=1, bundled=1))
    results = {
        "doctor": dict(tool=tools["qlirgo"], checks=rows),
        "new": dict(name="first", created=["src/lib.qli"]),
        "check": dict(**shared, native_decisions=native, source_count=1, qleisli_check=dict(status="passed")),
        "doc-test": dict(**shared, checker_sha256="sha256:" + images["qleisli-kernel"],
                         summary=dict(selected=1, matched=1, status="passed"), examples=[dict(verification="passed")]),
    }
    prebuilt = trial.MUSL if target == GNU else target
    direct, trials = {}, {}
    for route, triple in (("crates_io", target), ("prebuilt", prebuilt)):
        label = "host-cli" if target == triple else "musl-cli"
        logs = {}
        for cmd, result in results.items():
            name = f"{label}-{cmd}.json"
            logs[name] = log(name, encode(dict(format="qlirgo.result", version=2, outcome="ok", command=cmd,
                                               result=result, diagnostics=[])))
        direct[triple] = dict(logs=logs, tools=TOOLS_SHA)
        transcript = "".join(f"{VERSION} {triple} {stage} {kind} three passes reviewed, synthetic only "
                             f"sha256:{TOOLS_SHA['qlirgo']}\n"
                             for stage, kind in (("candidate", "candidate"), ("public", "candidate"), ("pair", route)))
        trials[route] = dict(target=triple, source_tools=TOOLS_SHA, pair_tools=TOOLS_SHA,
                             log_sha256=log("trial-" + route + ".log", transcript.encode()))
    routes = dict(prebuilt_target=prebuilt, source_cli=direct, probes=probes, cli_trials=trials)
    data = receipt("offline-source-companion", product_version=VERSION, source=SOURCE, target=target, pin=PIN,
                   workspace_tests="cargo-frozen-before-isolation", offline_checks=["probes", "source_cli", "matrix"],
                   network_control_denied=True, authority="test-fixtures-only", paired_build_sha256=digest(pair),
                   packaged_executables=images, legacy_kernel_sha256=digest(LEGACY), workspaces=workspaces,
                   stdlib=STD, tools=TOOLS_SHA, support_package_sha256=digest(CRATE), routes=routes,
                   matrix_sha256=log("matrix.json", files["evidence/matrix-wire-cutover.json"]))
    log("receipt.json", encode(data))


def package_fixture(files, target, images, pair, mac_record):
    linux = target == GNU
    prefix = f"qleisli-{VERSION}-{target}"
    name = prefix + (".tar.gz" if linux else "-rehearsal.pkg")
    payload = {"bin/" + key: key.encode() for key in images}
    if VERSION == "0.3.6":
        payload[rust_notices.PAYLOAD] = (ROOT / rust_notices.SOURCE).read_bytes()
    for item in ("LICENSE", "NOTICE"):
        payload["share/licenses/Qleisli/" + item] = (ROOT / item).read_bytes()
    for item in unsigned.GMP_LICENSES:
        payload["share/licenses/GMP/" + item] = item.encode()
    for item in ("LICENSE", "LICENSES"):
        folder = "Lean" if linux else "third-party"
        payload[f"share/licenses/{folder}/{item}"] = item.encode()
    inventory = {}
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w:gz") as archive:
        for path, data in payload.items():
            info = tarfile.TarInfo(prefix + "/" + path)
            info.size = len(data)
            info.mode = 0o755 if path.startswith("bin/") else 0o644
            archive.addfile(info, io.BytesIO(data))
            inventory[path] = dict(size=len(data), sha256=digest(data),
                                   mode=info.mode if linux else f"{0o100000 | info.mode:o}")
    raw = stream.getvalue() if linux else b"inert Mac test input"
    files["output/" + name] = raw
    measured = dict(native_requests=3)
    archive_id = dict(size=len(raw), sha256=digest(raw))
    if linux:
        value = receipt("linux-development-package-rehearsal", source=SOURCE, product_version=VERSION,
                        development_pair_sha256=digest(pair), native=dict(files=inventory), offline_runtime={"ok": True},
                        archive=dict(name=name, **archive_id),
                        first_use=dict(**measured, missing_checker_refused=True, bell=measured))
    else:
        mac_record["checker"] = inventory[unsigned.CHECKER]
        value = receipt("macos-pkg-rehearsal", checkout_version=VERSION, payload=inventory,
                        identifier=mac_record["identifier"], install_location=mac_record["install_location"],
                        deployment=dict(minimum_macos="15.0"), archive=dict(filename=name, **archive_id),
                        first_use={"first-qubit": measured, "bell": measured})
    value.update(target=target, wide_phase=dict(product_version=VERSION, executables=images))
    files["evidence/rehearsal.json"] = encode(value)


def rehearsal(target, spec, mac_record):
    commit = SOURCE["commit"]
    files = {
        "evidence/run-context.txt": (f"source_commit={commit}\nworkflow_commit={commit}\n"
                                     f"run_id={spec['run_id']}\nrun_attempt=1\n").encode(),
        "evidence/compiler-source.json": encode(receipt("cli-source", product_version=VERSION,
                                                       lock_sha256=COMPILER["Cargo.lock"]["sha256"],
                                                       manifest_sha256=COMPILER["Cargo.toml"]["sha256"],
                                                       source_commit=commit, source_tree=SOURCE["tree"])),
        "gmp-install/include/gmp.h": b"test header",
        "gmp-install/lib/libgmp.a": b"test library",
    }
    table = unsigned.load_baselines()
    source, entry = table["gmp"], table["targets"][target]
    files["evidence/gmp-build.json"] = encode(receipt(
        "gmp-build", target=target, source=dict(name=source["tarball"], size=source["size"], sha256=source["sha256"]),
        configure=dict(host=entry["gmp_triple"], build=entry["gmp_triple"], path=entry["gmp_path"]),
        environment=dict(MACOSX_DEPLOYMENT_TARGET=entry.get("minimum_macos")),
        header=dict(sha256=digest(files["gmp-install/include/gmp.h"]), version=source["version"], limb_bits=64, nail_bits=0),
        library=dict(sha256=digest(files["gmp-install/lib/libgmp.a"]), minimum_macos=entry.get("minimum_macos"))))
    gmp = dict(receipt_sha256=digest(files["evidence/gmp-build.json"]),
               header_sha256=digest(files["gmp-install/include/gmp.h"]),
               library_sha256=digest(files["gmp-install/lib/libgmp.a"]))
    if mac_record is not None:
        files["evidence/v0.3.1-compatibility-checker"] = LEGACY
        mac_record.update(gmp=gmp, artifact_id=spec["artifact_id"], run_id=str(spec["run_id"]))
    images = {name: digest(name.encode()) for name in ("qleisli", "qleisli-kernel")}
    pair = encode(receipt("paired-native-build", source_commit=commit, target=target, gmp=gmp,
                          cli=dict(sha256=images["qleisli"], link_map=dict(gmp_archive_sha256=gmp["library_sha256"])),
                          checker=dict(sha256=images["qleisli-kernel"])))
    files["evidence/paired-native-build.json"] = pair
    package_fixture(files, target, images, pair, mac_record)
    files["evidence/checker-selection.json"] = encode(receipt(
        "paired-checker-smoke", executables=images, ambient_substitution_refused=True,
        refusals=smoke.REFUSALS))
    qft = receipt("packaged-book-qft", product_version=VERSION, executables=images)
    for reverse, label in ((True, "reversal"), (False, "no-reversal")):
        outputs = {}
        for op in ("check", "entry-check", "run"):
            for part in ("result", "trace"):
                name = f"{label}-{op}-{part}.json"
                files["evidence/book-qft/" + name] = name.encode()
                outputs[name] = digest(name.encode())
        qft[label.replace("-", "_")] = dict(
            files={name: digest(data.encode()) for name, data in unsigned.lesson(reverse).items()},
            outputs=outputs, native_decisions=dict(complete=True, count=3, requests_checked=2))
    files["evidence/book-qft/report.json"] = encode(qft)
    files["evidence/legacy-kernel.json"] = encode(receipt(
        "legacy-kernel", product_version="0.3.1", target=target, checker="/test/legacy", checker_sha256=digest(LEGACY),
        route="release", archive=dict(filename="test.gz", sha256=digest(b"old archive"))))
    controls = dict(legacy_kernel_sha256=digest(LEGACY),
                    mixed_checker={key: dict(native_requests=0) for key in ("check", "run")})
    files["evidence/legacy-compatibility.json"] = encode(receipt(
        "packaged-wide-phase-preflight", executables=images, product_version=VERSION, legacy_compatibility=controls))
    files["evidence/matrix-wire-cutover.json"] = encode(receipt(
        "matrix-wire-cutover", product=VERSION, inputs={name: digest((ROOT / name).read_bytes())
                                                      for name in (unsigned.FIXTURE, unsigned.SPARSE_FIXTURE)},
        finite_matrices={str(i): dict(candidate=["case"]) for i in range(6)}, gates={"checked": True},
        executables=dict(reference=digest(LEGACY), candidate=images["qleisli-kernel"], compiler=images["qleisli"])))
    source_logs(files, target, images, pair)
    return files


class UnsignedReview(unittest.TestCase):
    command = v035_unsigned
    other_command = v036_unsigned

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        (self.directory / f"qleisli-tooling-{VERSION}.crate").write_bytes(CRATE)
        self.hosts = {name: artifact(i) for i, name in enumerate(unsigned.TARGETS, 1)}
        self.macs = mac_inputs(SOURCE["commit"], SOURCE["tree"], VERSION)
        self.files = {target: rehearsal(target, spec, self.macs.get(target)) for target, spec in self.hosts.items()}
        previous = dict(archive="test.gz", archive_sha256=digest(b"old archive"), checker_sha256=digest(LEGACY))
        pins = dict(source={"version": "0.3.1"}, targets={target: previous for target in self.hosts})
        for mock in (patch("v034_native.load_pins", return_value=pins), patch.object(unsigned.companion, "VERSION", VERSION)):
            mock.start()
            self.addCleanup(mock.stop)

    def bundle(self):
        for target, spec in self.hosts.items():
            path = self.directory / (target + ".zip")
            stream = io.BytesIO()
            with zipfile.ZipFile(stream, "w") as bundle:
                for name, data in self.files[target].items():
                    bundle.writestr(name, data)
            path.write_bytes(stream.getvalue())
            spec["zip_sha256"] = digest(stream.getvalue())
            if target in self.macs:
                self.macs[target]["artifact"] = dict(sha256=spec["zip_sha256"], size=path.stat().st_size)
        raw = encode(self.macs)
        (self.directory / "macos-inputs.json").write_bytes(raw)
        plan_data = encode(receipt("v" + VERSION.replace(".", "") + "-unsigned-hosts", source=SOURCE["commit"], tree=SOURCE["tree"],
                                   support_package_sha256=digest(CRATE),
                                   macos_inputs_sha256=digest(raw), hosts=self.hosts))
        (self.directory / "hosts.json").write_bytes(plan_data)
        return digest(plan_data)

    def verify(self, expected):
        manifest = dict(product_version=VERSION, source_tree=SOURCE["tree"], source_commit=SOURCE["commit"],
                        inputs=COMPILER)
        with (patch.object(unsigned, "select", return_value=VERSION), patch.object(unsigned, "selected_pin", return_value=PIN),
              patch.object(unsigned, "support_files", return_value=(SUPPORT_FILES, manifest))):
            return self.command.verify(self.directory, expected)

    def test_three_hosts_require_distinct_inputs_and_return_only_technical_evidence(self):
        expected = self.bundle()
        report = self.verify(expected)
        with self.assertRaises(ValueError):
            self.other_command.verify(self.directory, expected)
        with patch.object(unsigned.companion, "VERSION", "0.3.7"), self.assertRaises(ValueError):
            self.verify(expected)
        self.assertEqual(set(report["hosts"]), set(unsigned.TARGETS))
        self.assertEqual(report["product_version"], VERSION)
        other = "0.3.6" if VERSION == "0.3.5" else "0.3.5"
        raw = (self.directory / "hosts.json").read_bytes()
        for version in (other, "0.3.7"):
            with self.assertRaises(ValueError):
                unsigned.selection(raw, digest(raw), version)
        self.assertIs(report["release_authority"], False)
        self.assertIs(report["github_provenance_verified"], False)
        with self.assertRaises(ValueError):
            self.verify("1" * 64)
        path = self.directory / (GNU + ".zip")
        path.write_bytes(path.read_bytes() + b"changed")
        with self.assertRaisesRegex(ValueError, "unexpected unsigned ZIP"):
            self.verify(expected)
        (self.directory / f"qleisli-tooling-{VERSION}.crate").write_bytes(CRATE + b"changed")
        with self.assertRaisesRegex(ValueError, "different tooling package"):
            self.verify(expected)
        first, second, linux = unsigned.TARGETS
        for change in (lambda d: d.pop(linux), lambda d: d.update(other=artifact(9)),
                       lambda d: d[first].update(run_id=d[second]["run_id"]),
                       lambda d: d[linux].update(attempt=True)):
            selection = json.loads((self.directory / "hosts.json").read_bytes())
            change(selection["hosts"])
            raw = encode(selection)
            with self.assertRaises(ValueError):
                unsigned.selection(raw, digest(raw), VERSION)

    def test_different_inputs_still_fail_after_the_zip_digest_is_recomputed(self):
        first, second, linux = unsigned.TARGETS
        for target, path, edit in (
            (first, "evidence/run-context.txt", lambda raw: raw + b"\n"),
            (second, "evidence/v0.3.1-compatibility-checker", lambda raw: raw + b"other"),
            (linux, "evidence/source-companion/qlirgo.log", lambda raw: raw + b"changed"),
            (first, "evidence/source-companion/host-cli-doctor.json", lambda raw: raw + b" "),
            (linux, "evidence/source-companion/trial-prebuilt.log", lambda raw: raw.replace(b"musl", b"gnu")),
            (linux, "evidence/compiler-source.json", lambda raw: raw.replace(SOURCE["tree"].encode(), b"1" * 40)),
            (first, "evidence/compiler-source.json", lambda raw: raw.replace(b'"lock_sha256":"', b'"lock_sha256":"1')),
            (second, "evidence/source-companion/receipt.json", lambda raw: raw.replace(digest(CRATE).encode(), b"f" * 64)),
            (first, "evidence/checker-selection.json", lambda raw: raw.replace(b"modified", b"unknown")),
            (first, "evidence/gmp-build.json", lambda raw: raw.replace(b'"limb_bits":64', b'"limb_bits":32')),
            (first, "evidence/book-qft/no-reversal-check-trace.json", lambda raw: raw + b"extra"),
            (first, "evidence/matrix-wire-cutover.json", lambda raw: raw.replace(b'"candidate":["case"]', b'"candidate":[]')),
            (second, "evidence/legacy-compatibility.json", lambda raw: raw.replace(b"requests\":0", b"requests\":2")),
            (linux, "evidence/source-companion/receipt.json", lambda raw: raw.replace(b'"test-fixtures-only"', b'"official"')),
            (linux, "evidence/source-companion/receipt.json", lambda raw: raw.replace(b'"linked_lock_sha256":"', b'"linked_lock_sha256":"9')),
            (second, "evidence/source-companion/receipt.json", lambda raw: raw.replace(b'"network_control_denied":true', b'"network_control_denied":false')),
            (first, "evidence/rehearsal.json", lambda raw: raw.replace(b"/Qleisli/NOTICE", b"/Qleisli/other")),
            (linux, "output/qleisli-" + VERSION + "-" + linux + ".tar.gz", lambda raw: raw + b"extra"),
        ):
            files = self.files[target]
            changed = edit(files[path])
            self.assertNotEqual(files[path], changed)
            with self.subTest(path=path), patch.dict(files, {path: changed}), self.assertRaises(ValueError):
                self.verify(self.bundle())

    def test_versioned_rust_notices_after_recomputing_zip_digest(self):
        path = "evidence/rehearsal.json"
        for target, files in self.files.items():
            report = json.loads(files[path])
            inventory = report["native"]["files"] if target == GNU else report["payload"]
            if VERSION == "0.3.5":
                inventory[rust_notices.PAYLOAD] = inventory["share/licenses/Qleisli/NOTICE"]
                with self.subTest(target=target), patch.dict(files, {path: encode(report)}), \
                        self.assertRaisesRegex(ValueError, "unexpected payload inventory"):
                    self.verify(self.bundle())
                continue
            original = inventory[rust_notices.PAYLOAD]
            for change, error in (
                (None, "unexpected payload inventory"),
                ({"size": original["size"] + 1}, "Rust dependency notices"),
                ({"sha256": digest(b"other")}, "Rust dependency notices"),
                ({"mode": 0o755 if target == GNU else "100755"}, "unexpected packaged file"),
            ):
                if change is None:
                    del inventory[rust_notices.PAYLOAD]
                else:
                    inventory[rust_notices.PAYLOAD] = original | change
                with self.subTest(target=target, change=change), patch.dict(files, {path: encode(report)}), \
                        self.assertRaisesRegex(ValueError, error):
                    self.verify(self.bundle())

    def test_inconsistent_mac_input_or_missing_record(self):
        first, second = self.macs
        for target, key, other in ((first, "artifact_id", 77), (second, "source_tree", "e" * 40),
                                   (first, "product_version", "0.3.4")):
            with patch.dict(self.macs[target], {key: other}), self.assertRaises(ValueError):
                self.verify(self.bundle())
        self.files[GNU].pop("evidence/source-companion/receipt.json")
        with self.assertRaisesRegex(ValueError, "missing"):
            self.verify(self.bundle())


class Unsigned036Review(UnsignedReview):
    command = v036_unsigned
    other_command = v035_unsigned

    def setUp(self):
        # Run every positive and negative ZIP case with the second fixture set.
        files = SUPPORT_FILES | {"Cargo.toml": File(SUPPORT_FILES["Cargo.toml"].data.replace(b"0.3.5", b"0.3.6"))}
        fixture = patch.multiple(__name__, VERSION="0.3.6", PIN=dict(PIN, version="0.3.6"),
                                 SUPPORT_FILES=files, CRATE=support_fixture("0.3.6", files))
        fixture.start()
        self.addCleanup(fixture.stop)
        super().setUp()


if __name__ == "__main__":
    unittest.main()
