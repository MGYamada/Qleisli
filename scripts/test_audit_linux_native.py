#!/usr/bin/env python3
"""Check Linux startup audits with native ELF images and fixed parser cases.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import errno
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import rust_notices
from audit_linux_native import (
    EXECUTABLES, GMP_NAME, GMP_PATH, LOADER_NAME, RUNPATH, TARGET, audit,
    file_record, parse_elf, parse_startup, read_policy, run,
)
from audit_linux_runtime import RuntimeAudit, network_snapshot, offline_network, trace_paths
from check_distribution import DistributionError, File, digest, extract_checked, read_archive
from rehearse_linux_package import (
    LICENSES, REQUEST, audit_extracted_package, capture_payload, first_use, rehearse, source_metadata, write_archive,
)
from verify_linux_public_archive import PUBLIC_ASSETS, verify_public_archive


class LinuxAuditParsingTests(unittest.TestCase):
    def test_parses_gnu_elf_declarations(self):
        output = """ELF Header:
  Class:                             ELF64
  Data:                              2's complement, little endian
  Type:                              DYN (Position-Independent Executable file)
  Machine:                           Advanced Micro Devices X86-64
      [Requesting program interpreter: /lib64/ld-linux-x86-64.so.2]
 0x0000000000000001 (NEEDED)             Shared library: [libgmp.so.10]
 0x0000000000000001 (NEEDED)             Shared library: [libc.so.6]
 0x000000000000001d (RUNPATH)            Library runpath: [$ORIGIN/../lib]
"""
        image = parse_elf(output)
        self.assertEqual(image["needed"], [GMP_NAME, "libc.so.6"])
        self.assertEqual(image["runpath"], [RUNPATH])
        self.assertEqual(image["interpreter"], ["/lib64/" + LOADER_NAME])
        with self.assertRaisesRegex(DistributionError, "outside|without paths"):
            parse_elf(output.replace("[libgmp.so.10]", "[/tmp/libgmp.so.10]"))
        with self.assertRaisesRegex(DistributionError, "unsupported ELF dynamic tag"):
            parse_elf(output.replace("(RUNPATH)", "(RPATH)"))
        with self.assertRaisesRegex(DistributionError, "x86_64"):
            parse_elf(output.replace("Advanced Micro Devices X86-64", "AArch64"))

    def test_parses_loader_paths_without_addresses(self):
        output = """\tlinux-vdso.so.1 (0x7fff0000)
\tlibgmp.so.10 => /tmp/test prefix/bin/../lib/libgmp.so.10 (0x7f001000)
\t/lib64/ld-linux-x86-64.so.2 (0x7f000000)
"""
        paths = {
            GMP_NAME: Path("/tmp/test prefix/bin/../lib/libgmp.so.10"),
            LOADER_NAME: Path("/lib64/ld-linux-x86-64.so.2"),
        }
        self.assertEqual(parse_startup(output), paths)
        self.assertEqual(parse_startup(output.replace("linux-vdso.so.1", "")), paths)
        with self.assertRaisesRegex(DistributionError, "multiple virtual"):
            parse_startup("\t (0x7fff8000)\n" + output)
        with self.assertRaisesRegex(DistributionError, "cannot read dynamic loader entry"):
            parse_startup("libgmp.so.10 => not found\n")

    def test_refuses_unpinned_policy_and_gmp_in_system_libraries(self):
        policy = {
            "format": "qleisli.linux-native-baseline", "version": 1, "target": TARGET,
            "interpreter": "/lib64/" + LOADER_NAME, "gmp": None,
            "os_libraries": {LOADER_NAME: {"path": "/usr/lib64/" + LOADER_NAME, "sha256": "a" * 64}},
        }
        raw = json.dumps(policy).encode()
        self.assertEqual(read_policy(raw, digest(raw)), policy)
        with self.assertRaisesRegex(DistributionError, "policy digest"):
            read_policy(raw, "b" * 64)
        policy["os_libraries"][GMP_NAME] = {"path": "/usr/lib64/" + GMP_NAME, "sha256": "a" * 64}
        raw = json.dumps(policy).encode()
        with self.assertRaisesRegex(DistributionError, "invalid OS library identity"):
            read_policy(raw, digest(raw))


class LinuxRuntimeParsingTests(unittest.TestCase):
    def test_online_and_isolated_first_use_require_distinct_network_states(self):
        with patch("audit_linux_runtime.os.readlink", return_value="net:[2]"), \
                patch("audit_linux_runtime.socket.if_nameindex", return_value=[(1, "lo")]) as interfaces:
            self.assertEqual(network_snapshot("net:[1]")["interfaces"], ["lo"])
            with self.assertRaisesRegex(DistributionError, "beyond loopback"):
                network_snapshot(None)
            interfaces.return_value = [(1, "lo"), (2, "eth0")]
            self.assertEqual(network_snapshot(None)["interfaces"], ["eth0", "lo"])
            with self.assertRaisesRegex(DistributionError, "only loopback"):
                network_snapshot("net:[1]")

    def test_reads_successful_image_launches_and_file_backed_executable_mappings(self):
        rows = [
            'execve("/payload with spaces/bin/qleisli", ["qleisli"], 0x1 /* 5 vars */) = 0',
            'execve("/path/does not exist", ["unused"], 0x1 /* 5 vars */) = -1 ENOENT (No such file or directory)',
            'mmap(NULL, 8192, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x3000',
            'mmap(0x4000, 4096, PROT_READ|PROT_EXEC, MAP_PRIVATE|MAP_FIXED, 3</lib/libdemo.so>, 0x1000) = 0x4000',
            'mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, 4</etc/ld.so.cache>, 0) = 0x5000',
            '--- SIGCHLD {si_signo=SIGCHLD} ---',
        ]
        self.assertEqual(trace_paths(rows), ({"/payload with spaces/bin/qleisli"}, {"/lib/libdemo.so"}))

    def test_unresolved_native_images_are_refused(self):
        for row in ('mmap(NULL, 4096, PROT_EXEC, MAP_PRIVATE, 3, 0) = 0x4000',
                    'execveat(3</lib/libdemo.so>, "", ["a"], 0x1, AT_EMPTY_PATH) = 0',
                    'mmap(NULL, 4096, PROT_READ|PROT_EXEC, MAP_PRIVATE, 3 <unfinished ...>'):
            with self.subTest(row=row), self.assertRaises(DistributionError):
                trace_paths([row])


class LinuxPackageTests(unittest.TestCase):
    def test_first_use_checks_both_projects_and_seeded_shots(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        checker = root / EXECUTABLES[1]
        checker.parent.mkdir()
        checker.write_bytes(b"checker")
        actions = []
        bell_shot = [True, True]

        def invoke(scenario, command, **options):
            actions.append(scenario)
            _, operation, target, *flags = command
            self.assertEqual(command[0], root / EXECUTABLES[0])
            bell = scenario.startswith("bell-")
            self.assertEqual(target.name, "bell" if bell else "src")
            self.assertTrue((target / "main.qli").is_file())
            report = dict(format="qleisli.result", version=1, command=operation, outcome="ok")
            if scenario == "missing-kernel":
                self.assertFalse(checker.exists())
                report.update(outcome="error", diagnostics=[dict(message="reinstall the matching package")])
                return subprocess.CompletedProcess(command, 1, json.dumps(report).encode())
            self.assertNotIn("QLEISLI_KERNEL", options["env"])
            if operation == "check":
                result = dict(checker_paths=[str(checker)], native_decisions=dict(complete=True, requests_checked=2))
            elif operation == "run":
                bits = [[False, False], [True, True]] if bell else [[True]]
                result = dict(coefficient_paradigm="R_infty",
                              distribution=[dict(bits=row, probability=1 / len(bits)) for row in bits])
            else:
                self.assertEqual(flags, ["--format=json", "--shots=4", "--seed=7"])
                result = dict(coefficient_paradigm="R_infty", seed="7",
                              shots=[dict(bits=bell_shot if bell else [True])] * 4)
            return subprocess.CompletedProcess(command, 0, json.dumps(dict(report, result=result)).encode())

        with patch("rehearse_linux_package.probe_kernel", return_value={}):
            for version in ("0.3.2", "0.3.3"):
                actions.clear()
                result = first_use(root, root / version, version, b"", invoke)
                self.assertEqual(actions, ["check", "run", "sample", "bell-check", "bell-run", "bell-sample",
                                           "missing-kernel"])
                self.assertEqual(result["bell"]["sample"]["seed"], "7")
                self.assertEqual(checker.read_bytes(), b"checker")
            bell_shot[0] = False
            with self.assertRaisesRegex(DistributionError, "bell-sample"):
                first_use(root, root / "fail", "0.3.3", b"", invoke)
            actions.clear()
            historical = first_use(root, root / "previous", "0.3.1", b"", invoke)
            self.assertEqual(actions, ["check", "run", "missing-kernel"])
            self.assertNotIn("sample", historical)

    def test_wide_replay_and_checker_traces_are_mandatory_for_both_releases(self):
        files = {name: {"sha256": digest(name.encode())} for name in EXECUTABLES}
        kernel = dict(path=EXECUTABLES[1], location="payload", **files[EXECUTABLES[1]])
        operations = {name: {"executed": [kernel]} for name in
                      ("check", "run", "sample", "bell-check", "bell-run", "bell-sample")}
        with patch("rehearse_linux_package.audit", return_value=dict(files=files)), \
                patch("rehearse_linux_package.read_policy"), patch("rehearse_linux_package.first_use"), \
                patch("rehearse_linux_package.RuntimeAudit") as runtime, \
                patch("rehearse_linux_package.inventory", return_value=(files, set())), \
                patch("rehearse_linux_package.check_wide_phase", return_value={"checked": True}) as wide:
            runtime.return_value.report.return_value = dict(operations=operations)
            for version in ("0.3.2", "0.3.3"):
                for network, key in (("net:[1]", "offline_runtime"), (None, "online_runtime")):
                    result = audit_extracted_package(Path("payload"), Path("work"), version, b"", b"", "", network)
                    self.assertIn(key, result)
                    self.assertTrue(result["wide_phase"]["checked"])
                    self.assertEqual(wide.call_args.kwargs["version"], version)
            self.assertEqual(wide.call_count, 4)
            operations["bell-sample"]["executed"] = []
            with self.assertRaisesRegex(DistributionError, "bell-sample"):
                audit_extracted_package(Path("payload"), Path("work"), "0.3.3", b"", b"", "", "net:[1]")

    def test_requires_pinned_executables_and_the_actual_qleisli_notice(self):
        with tempfile.TemporaryDirectory(prefix="qleisli-payload-input-") as temporary:
            root = Path(temporary)
            staging = root / "stage"
            files = {name: b"license text" for name in LICENSES}
            files[rust_notices.PAYLOAD] = rust_notice_fixture(root)
            files.update({EXECUTABLES[0]: b"compiler", EXECUTABLES[1]: b"checker"})
            for name in ("LICENSE", "NOTICE"):
                (root / name).write_bytes(name.encode())
                files[f"share/licenses/Qleisli/{name}"] = name.encode()
            for name, data in files.items():
                path = staging / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            cli_hash, kernel_hash = (digest(files[name]) for name in EXECUTABLES)
            notice = staging / rust_notices.PAYLOAD
            notice.chmod(0o644)
            captured = capture_payload(root, staging, cli_hash, kernel_hash)
            self.assertEqual({name: item.data for name, item in captured.items()}, files)
            with self.assertRaisesRegex(DistributionError, "executable bytes differ"):
                capture_payload(root, staging, kernel_hash, cli_hash)
            (staging / "share/licenses/Qleisli/NOTICE").write_bytes(b"different")
            with self.assertRaisesRegex(DistributionError, "NOTICE differs"):
                capture_payload(root, staging, cli_hash, kernel_hash)
            (staging / "share/licenses/Qleisli/NOTICE").write_bytes(b"NOTICE")
            notice.write_bytes(files[rust_notices.PAYLOAD].replace(b"rustix", b"absent"))
            with self.assertRaisesRegex(DistributionError, "Rust dependency notices"):
                capture_payload(root, staging, cli_hash, kernel_hash)
            notice.unlink()
            with self.assertRaisesRegex(DistributionError, "missing paired payload files"):
                capture_payload(root, staging, cli_hash, kernel_hash)

    def test_archive_is_deterministic_and_retains_modes(self):
        with tempfile.TemporaryDirectory(prefix="qleisli-paired-archive-") as temporary:
            root = Path(temporary)
            prefix = "qleisli-0.3.2-x86_64-unknown-linux-gnu"
            files = {EXECUTABLES[0]: File(b"compiler", 0o755), EXECUTABLES[1]: File(b"checker", 0o755),
                     "share/licenses/Qleisli/LICENSE": File(b"license", 0o644)}
            left, right = root / "first.tar.gz", root / "second.tar.gz"
            write_archive(left, prefix, files)
            write_archive(right, prefix, dict(reversed(list(files.items()))))
            self.assertEqual(left.read_bytes(), right.read_bytes())
            expanded = root / "expanded"
            extract_checked(read_archive(left, prefix, expected=files), expanded)
            self.assertEqual({name: file_record(expanded / name)[0]["mode"] for name in files},
                             {name: item.mode for name, item in files.items()})
            changed = dict(files, **{EXECUTABLES[1]: File(b"changed", 0o755)})
            with self.assertRaisesRegex(DistributionError, "tracked bytes changed"):
                read_archive(left, prefix, expected=changed)


def rust_notice_fixture(source):
    for name in ("Cargo.lock", rust_notices.SOURCE):
        path = source / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes((rust_notices.ROOT / name).read_bytes())
    return (source / rust_notices.SOURCE).read_bytes()


class LinuxPublicArchiveTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="qleisli-public-archive-test-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = self.root / "source"
        (self.source / "stdlib").mkdir(parents=True)
        (self.source / REQUEST).parent.mkdir(parents=True)
        (self.source / "Cargo.toml").write_text('[package]\nversion = "0.3.2"\n', encoding="utf-8")
        (self.source / "stdlib/Qlirgo.toml").write_text('[qrate]\nversion = "0.3.2"\n', encoding="utf-8")
        (self.source / REQUEST).write_bytes(b"test request")
        self.commit = {"commit": "a" * 40, "tree": "b" * 40, "clean": True}
        for target, value in (
            ("rehearse_linux_package.clean_candidate", self.commit),
            ("verify_linux_public_archive.clean_candidate", self.commit),
            ("verify_linux_public_archive.network_snapshot", {"interfaces": ["lo"]}),
        ):
            mock = patch(target, return_value=value)
            mock.start()
            self.addCleanup(mock.stop)
        self.files = {EXECUTABLES[0]: File(b"compiler", 0o755), EXECUTABLES[1]: File(b"checker", 0o755)}
        self.prefix = f"qleisli-0.3.2-{TARGET}"
        self.download = self.root / "downloaded-file"
        self.url = f"{PUBLIC_ASSETS}/v0.3.2/{self.prefix}.tar.gz"
        write_archive(self.download, self.prefix, self.files)
        self.policy = json.dumps({
            "format": "qleisli.linux-native-baseline", "version": 1, "target": TARGET, "gmp": None,
            "interpreter": "/lib64/" + LOADER_NAME,
            "os_libraries": {LOADER_NAME: {"path": "/usr/lib64/" + LOADER_NAME, "sha256": "a" * 64}},
        }).encode()
        wide = dict(format="qleisli.packaged-wide-phase-preflight", version=1, product_version="0.3.2",
                    coefficients={"signed-131-bit": {"payload": ("R_infty", "membership")}})
        operations = {name: {"executed": list(EXECUTABLES)} for name in
                      ("check", "run", "sample", "bell-check", "bell-run", "bell-sample")}
        runtime = dict(format="qleisli.linux-offline-runtime-observation", network={"interfaces": ["lo"]},
                       operations=operations)
        self.observation = dict(native={"baseline_sha256": digest(self.policy)}, first_use={"native_requests": 2},
                                wide_phase=wide, offline_runtime=runtime)
        self.record = dict(format="qleisli.linux-package-rehearsal", version=1, target=TARGET,
                           **source_metadata(self.source), **self.observation,
                           archive=dict(name=self.prefix + ".tar.gz", sha256=digest(self.download.read_bytes()),
                                        size=self.download.stat().st_size))

    def verify(self, *, url=None, candidate_digest=None, online_netns="net:[1]"):
        blob = json.dumps(self.record).encode()
        return verify_public_archive(self.source, self.download, url or self.url, blob,
                                     candidate_digest or digest(blob), self.policy, online_netns=online_netns)

    def test_hosted_build_receipt_binds_payload_but_cannot_qualify_public_archive(self):
        payload, output = self.root / "payload", self.root / "output"
        output.mkdir()
        files = dict(self.files)
        files.update({name: File(b"test license") for name in LICENSES})
        files[rust_notices.PAYLOAD] = File(rust_notice_fixture(self.source))
        for name in ("LICENSE", "NOTICE"):
            (self.source / name).write_bytes(name.encode())
            files[f"share/licenses/Qleisli/{name}"] = File(name.encode())
        extract_checked(files, payload)
        pair = dict(format="qleisli.paired-native-build", version=1, target=TARGET,
                    source_commit=self.commit["commit"], cli={"sha256": digest(b"compiler")},
                    checker={"sha256": digest(b"checker")})

        def run_development(record):
            return rehearse(self.source, payload, output, self.policy, None, None, None,
                            online_netns="net:[1]", development_pair=json.dumps(record).encode())

        with (patch("rehearse_linux_package.network_snapshot"),
              patch("rehearse_linux_package.audit_extracted_package", return_value=self.observation) as audit):
            for key, value in (("target", "other"), ("source_commit", "c" * 40), ("version", True)):
                with self.subTest(key=key), self.assertRaisesRegex(DistributionError, "paired Linux build"):
                    run_development(pair | {key: value})
            for name in EXECUTABLES:
                with self.subTest(name=name):
                    path = payload / name
                    path.write_bytes(b"replacement")
                    with self.assertRaisesRegex(DistributionError, "executable bytes differ"):
                        run_development(pair)
                    path.write_bytes(files[name].data)
            audit.assert_not_called()
            self.assertEqual(list(output.iterdir()), [])
            self.record = run_development(pair)
            audit.assert_called_once()
        self.assertEqual(self.record["format"], "qleisli.linux-development-package-rehearsal")
        self.assertEqual(self.record["development_pair_sha256"], digest(json.dumps(pair).encode()))
        self.assertEqual(audit.call_args.args[5], digest(self.policy))
        self.download = output / self.record["archive"]["name"]
        with patch("verify_linux_public_archive.audit_extracted_package") as audit:
            with self.assertRaisesRegex(DistributionError, "unknown Linux candidate"):
                self.verify()
            self.record["format"] = "qleisli.linux-package-rehearsal"
            with self.assertRaisesRegex(DistributionError, "unknown Linux candidate"):
                self.verify()
            audit.assert_not_called()

    def test_manual_rehearsal_requires_separate_trusted_digests(self):
        payload, output = self.root / "payload", self.root / "output"
        payload.mkdir()
        output.mkdir()
        with patch("rehearse_linux_package.network_snapshot"):
            for missing in range(3):
                inputs = ["b" * 64] * 3
                inputs[missing] = None
                with self.subTest(missing=missing), self.assertRaisesRegex(DistributionError, "trusted policy"):
                    rehearse(self.source, payload, output, self.policy, *inputs, online_netns="net:[1]")
            with self.assertRaisesRegex(DistributionError, "development rehearsal requires offline"):
                rehearse(self.source, payload, output, self.policy, None, None, None, online_netns=None,
                         development_pair=b"{}")

    def test_observes_the_download_directly_and_binds_it_to_the_candidate(self):
        def audit_download(expanded, work, version, request, raw_policy, baseline, network, *, source):
            self.assertEqual(source, self.source.resolve())
            self.assertEqual(version, "0.3.2")
            self.assertEqual(request, b"test request")
            self.assertEqual((raw_policy, baseline, network), (self.policy, digest(self.policy), "net:[1]"))
            self.assertEqual(expanded.parent, work)
            self.assertEqual({name: (expanded / name).read_bytes() for name in self.files},
                             {name: item.data for name, item in self.files.items()})
            return self.observation

        with patch("verify_linux_public_archive.audit_extracted_package", side_effect=audit_download) as audit:
            report = self.verify()
        audit.assert_called_once()
        self.assertEqual(report["format"], "qleisli.linux-public-archive-offline-receipt")
        self.assertEqual(report["archive"], self.record["archive"])
        self.assertEqual(report["asset_url"], self.url)
        self.assertEqual(report["candidate_record_sha256"], digest(json.dumps(self.record).encode()))
        self.assertEqual(digest(self.download.read_bytes()), self.record["archive"]["sha256"])

    def test_online_replay_has_a_separate_receipt_and_cannot_replace_the_offline_candidate(self):
        observation = dict(self.observation)
        observation["online_runtime"] = observation.pop("offline_runtime")
        with patch("verify_linux_public_archive.audit_extracted_package", return_value=observation) as replay:
            report = self.verify(online_netns=None)
        self.assertIsNone(replay.call_args.args[-1])
        self.assertEqual(report["format"], "qleisli.linux-public-archive-online-receipt")
        self.assertIn("online_runtime", report)
        self.assertNotIn("offline_runtime", report)
        self.record["format"] = "qleisli.linux-online-package-rehearsal"
        with self.assertRaisesRegex(DistributionError, "unknown Linux candidate"):
            self.verify()

    def test_missing_candidate_wide_observation_refuses_before_execution(self):
        self.record.pop("wide_phase")
        with patch("verify_linux_public_archive.audit_extracted_package") as audit:
            with self.assertRaisesRegex(DistributionError, "missing its v0.3.2 wide-phase"):
                self.verify()
            audit.assert_not_called()

    def test_missing_or_different_candidate_checker_trace_blocks_public_receipt(self):
        self.record["offline_runtime"] = copy.deepcopy(self.observation["offline_runtime"])
        self.record["offline_runtime"]["operations"]["bell-run"]["executed"].pop()
        with patch("verify_linux_public_archive.audit_extracted_package", return_value=self.observation):
            with self.assertRaisesRegex(DistributionError, "bell-run executable identities"):
                self.verify()
            self.record.pop("offline_runtime")
            with self.assertRaisesRegex(DistributionError, "offline runtime trace"):
                self.verify()

    def test_refuses_wrong_record_source_url_and_archive_before_extraction(self):
        with patch("verify_linux_public_archive.read_archive") as extract:
            with self.assertRaisesRegex(DistributionError, "trusted SHA-256"):
                self.verify(candidate_digest="0" * 64)
            with self.assertRaisesRegex(DistributionError, "versioned GitHub Releases URL"):
                self.verify(url=self.url.replace("/v0.3.2/", "/latest/"))
            (self.source / "stdlib/Qlirgo.toml").write_text('[qrate]\nversion = "0.3.2"\n# changed\n',
                                                            encoding="utf-8")
            with self.assertRaisesRegex(DistributionError, "standard library manifest differs"):
                self.verify()
            (self.source / "stdlib/Qlirgo.toml").write_text('[qrate]\nversion = "0.3.2"\n', encoding="utf-8")
            data = self.download.read_bytes()
            self.download.write_bytes(b"X" + data[1:])
            with self.assertRaisesRegex(DistributionError, "download bytes differ"):
                self.verify()
            self.download.write_bytes(data[:-1])
            with self.assertRaisesRegex(DistributionError, "download size differs"):
                self.verify()
        extract.assert_not_called()

    def test_different_observed_startup_or_first_use_refuses_receipt(self):
        for key, message in (("native", "startup dependencies or installed files"),
                             ("first_use", "first use differs"),
                             ("wide_phase", "wide-phase observation differs")):
            with self.subTest(observation=key):
                observed = self.observation | {key: {}}
                with patch("verify_linux_public_archive.audit_extracted_package", return_value=observed):
                    with self.assertRaisesRegex(DistributionError, message):
                        self.verify()


@unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86_64 Linux only")
class NativeStartupAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix="qleisli-linux-native-test-")
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        cls.cc = shutil.which("cc")
        cls.readelf = shutil.which("readelf")
        if not cls.cc or not cls.readelf:
            raise RuntimeError("native dependency audit tests require cc and GNU readelf")
        (cls.root / "baseline.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
        (cls.root / "gmp_fixture.c").write_text("int test_library(void) { return 0; }\n", encoding="utf-8")
        (cls.root / "program.c").write_text(
            "extern int test_library(void);\nint main(void) { return test_library(); }\n", encoding="utf-8")
        baseline = cls.root / "baseline"
        run(cls.cc, "baseline.c", "-Wl,--no-as-needed", "-lm", "-ldl", "-o", baseline, cwd=cls.root)
        elf = run(cls.readelf, "-W", "-h", "-l", "-d", baseline, cwd=cls.root)
        cls.loader, = map(Path, parse_elf(elf)["interpreter"])
        paths = parse_startup(run(cls.loader, "--list", baseline, cwd=cls.root, trace_loader=True))
        cls.libraries = {name: {"path": str(path.resolve()), "sha256": file_record(path.resolve())[0]["sha256"]}
                         for name, path in paths.items()}

    def setUp(self):
        run_directory = tempfile.TemporaryDirectory(dir=self.root, prefix="test-")
        self.addCleanup(run_directory.cleanup)
        self.payload = Path(run_directory.name) / "payload with spaces"
        (self.payload / "bin").mkdir(parents=True)
        (self.payload / "lib").mkdir()
        library = self.payload / GMP_PATH
        run(self.cc, "-shared", "-fPIC", "gmp_fixture.c", f"-Wl,-soname,{GMP_NAME}",
            "-Wl,--no-as-needed", "-lm", "-o", library, cwd=self.root)
        for executable in EXECUTABLES:
            self.link_program(executable)
        self.policy = {
            "format": "qleisli.linux-native-baseline", "version": 1, "target": TARGET,
            "interpreter": str(self.loader), "os_libraries": copy.deepcopy(self.libraries),
            "gmp": {"path": GMP_PATH, "sha256": file_record(library)[0]["sha256"]},
        }

    def link_program(self, executable, runpath=RUNPATH):
        run(self.cc, "program.c", "-L", self.payload / "lib", "-l:" + GMP_NAME,
            "-Wl,--enable-new-dtags", "-Wl,-rpath," + runpath, "-o", self.payload / executable, cwd=self.root)

    def run_audit(self):
        raw = json.dumps(self.policy).encode()
        return audit(self.payload, raw, digest(raw), readelf=self.readelf)

    def test_binds_both_executables_gmp_and_its_transitive_os_dependency(self):
        report = self.run_audit()
        for executable in EXECUTABLES:
            self.assertEqual(report["startup"][executable][GMP_NAME]["path"], GMP_PATH)
            self.assertEqual(report["startup"][executable][GMP_NAME]["sha256"], self.policy["gmp"]["sha256"])
            self.assertEqual(report["startup"][executable]["libm.so.6"]["path"], self.libraries["libm.so.6"]["path"])
            self.assertNotIn("libm.so.6", report["declared_images"][executable]["needed"])
        self.assertIn("libm.so.6", report["declared_images"][GMP_PATH]["needed"])

    def test_audits_the_pair_and_gmp_from_the_extracted_archive(self):
        names = (*EXECUTABLES, GMP_PATH)
        files = {name: File((self.payload / name).read_bytes(), file_record(self.payload / name)[0]["mode"])
                 for name in names}
        prefix = "qleisli-0.3.2-x86_64-unknown-linux-gnu"
        archive = self.payload.parent / f"{prefix}.tar.gz"
        write_archive(archive, prefix, files)
        extracted = self.payload.parent / prefix
        extract_checked(read_archive(archive, prefix, expected=files), extracted)
        raw = json.dumps(self.policy).encode()
        report = audit(extracted, raw, digest(raw), readelf=self.readelf)
        self.assertEqual(set(report["startup"]), set(EXECUTABLES))
        self.assertTrue(all(report["startup"][name][GMP_NAME]["location"] == "payload" for name in EXECUTABLES))

    @unittest.skipUnless(os.environ.get("QLEISLI_ONLINE_NETNS"), "requires the native offline test namespace")
    def test_observes_a_late_library_and_the_kernel_child_without_network(self):
        online_netns = os.environ["QLEISLI_ONLINE_NETNS"]
        network = offline_network(online_netns)
        with self.assertRaisesRegex(DistributionError, "fresh network namespace"):
            offline_network(network["rehearsal_namespace"])
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as connection:
            with self.assertRaises(OSError) as blocked:
                connection.connect(("192.0.2.1", 443))
            self.assertEqual(blocked.exception.errno, errno.ENETUNREACH)
        late_source = self.payload.parent / "late.c"
        late_source.write_text(
            "#include <dlfcn.h>\n#include <unistd.h>\n"
            "int main(int argc, char **argv) {\n"
            "    if (argc != 3 || !dlopen(argv[1], RTLD_NOW)) return 1;\n"
            "    execl(argv[2], argv[2], (char *)0);\n"
            "    return 2;\n"
            "}\n",
            encoding="utf-8",
        )
        self.policy["gmp"] = None
        (self.payload / GMP_PATH).unlink()
        cli, checker = (self.payload / name for name in EXECUTABLES)
        run(self.cc, late_source, "-ldl", "-o", cli, cwd=self.root)
        run(self.cc, "baseline.c", "-o", checker, cwd=self.root)
        native = self.run_audit()
        library = self.libraries["libm.so.6"]
        self.assertTrue(all("libm.so.6" not in deps for deps in native["startup"].values()))
        runtime = RuntimeAudit(self.payload, native, self.policy, self.payload.parent, online_netns)
        command = [cli, library["path"], checker]
        options = dict(cwd=self.payload, env={"LC_ALL": "C"}, capture_output=True, timeout=30)
        result = runtime("case", command, **options)
        self.assertEqual(result.returncode, 0, result.stderr)
        observation = runtime.report()["operations"]["case"]
        self.assertEqual([entry["path"] for entry in observation["executed"]], list(EXECUTABLES))
        self.assertIn(dict(library, location="os-baseline"), observation["mapped"])

        policy_without_libm = copy.deepcopy(self.policy)
        del policy_without_libm["os_libraries"]["libm.so.6"]
        rejected = RuntimeAudit(self.payload, native, policy_without_libm, self.payload.parent, online_netns)
        with self.assertRaisesRegex(DistributionError, "outside the payload and reviewed OS baseline"):
            rejected("undeclared-library", command, **options)
        different_bytes = copy.deepcopy(self.policy)
        different_bytes["os_libraries"]["libm.so.6"]["sha256"] = "a" * 64
        rejected = RuntimeAudit(self.payload, native, different_bytes, self.payload.parent, online_netns)
        with self.assertRaisesRegex(DistributionError, "runtime file bytes differ"):
            rejected("different-bytes", command, **options)

    @unittest.skipUnless(os.environ.get("QLEISLI_ONLINE_NETNS"), "requires the native offline test namespace")
    def test_failed_first_use_leaves_no_archive_in_output_directory(self):
        source = self.payload.parent / "source"
        output = self.payload.parent / "output"
        (source / "stdlib").mkdir(parents=True)
        (source / REQUEST).parent.mkdir(parents=True)
        output.mkdir()
        (source / "Cargo.toml").write_text('[package]\nversion = "0.3.2"\n', encoding="utf-8")
        (source / "stdlib/Qlirgo.toml").write_text('[qrate]\nversion = "0.3.2"\n', encoding="utf-8")
        checkout = Path(__file__).resolve().parents[1]
        (source / REQUEST).write_bytes((checkout / REQUEST).read_bytes())
        for name in ("LICENSE", "NOTICE"):
            (source / name).write_bytes(name.encode())
        for name in (*LICENSES, "share/licenses/Qleisli/LICENSE", "share/licenses/Qleisli/NOTICE"):
            path = self.payload / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(path.name.encode())
        notice = self.payload / rust_notices.PAYLOAD
        notice.parent.mkdir(parents=True, exist_ok=True)
        notice.write_bytes(rust_notice_fixture(source))
        notice.chmod(0o644)
        raw = json.dumps(self.policy).encode()
        cli_hash, kernel_hash = (file_record(self.payload / name)[0]["sha256"] for name in EXECUTABLES)
        with patch("rehearse_linux_package.clean_candidate", return_value={"commit": "a" * 40}):
            with self.assertRaisesRegex(ValueError, "native response protocol"):
                rehearse(source, self.payload, output, raw, digest(raw), cli_hash, kernel_hash,
                         online_netns=os.environ["QLEISLI_ONLINE_NETNS"])
        self.assertEqual(list(output.iterdir()), [])
        # Even when the acquired bytes and qualified archive are identical, the
        # real installed checker has to pass the same first-use probe again.
        prefix = f"qleisli-0.3.2-{TARGET}"
        archive = self.payload.parent / f"{prefix}.tar.gz"
        write_archive(archive, prefix, capture_payload(source, self.payload, cli_hash, kernel_hash))
        with patch("rehearse_linux_package.clean_candidate", return_value={"commit": "a" * 40}):
            candidate = dict(format="qleisli.linux-package-rehearsal", version=1, target=TARGET,
                             **source_metadata(source), native=self.run_audit(), first_use={},
                             wide_phase=dict(format="qleisli.packaged-wide-phase-preflight", product_version="0.3.2"),
                             archive=dict(name=archive.name, sha256=file_record(archive)[0]["sha256"],
                                          size=archive.stat().st_size))
            record = json.dumps(candidate).encode()
            with self.assertRaisesRegex(ValueError, "native response protocol"):
                verify_public_archive(source, archive, f"{PUBLIC_ASSETS}/v0.3.2/{archive.name}",
                                      record, digest(record), raw, online_netns=os.environ["QLEISLI_ONLINE_NETNS"])
        with self.assertRaisesRegex(DistributionError, "fresh network namespace"):
            rehearse(source, self.payload, output, raw, digest(raw), cli_hash, kernel_hash,
                     online_netns=os.readlink("/proc/self/ns/net"))
        self.assertEqual(list(output.iterdir()), [])

    def test_audits_the_startup_closure_for_a_payload_without_a_shared_gmp(self):
        self.policy["gmp"] = None
        (self.payload / GMP_PATH).unlink()
        for executable in EXECUTABLES:
            shutil.copyfile(self.root / "baseline", self.payload / executable)
        report = self.run_audit()
        self.assertEqual(set(report["declared_images"]), set(EXECUTABLES))
        for executable in EXECUTABLES:
            self.assertEqual(report["startup"][executable].keys(), self.libraries.keys())

    def test_refuses_unknown_dependency_and_mismatched_os_bytes(self):
        identity = self.policy["os_libraries"].pop("libm.so.6")
        with self.assertRaisesRegex(DistributionError, "outside the reviewed baseline"):
            self.run_audit()
        self.policy["os_libraries"]["libm.so.6"] = dict(identity, sha256="a" * 64)
        with self.assertRaisesRegex(DistributionError, "library bytes differ"):
            self.run_audit()

    def test_refuses_ambient_runpath_and_mixed_gmp_pair(self):
        executable = EXECUTABLES[0]
        self.link_program(executable, str(self.payload / "lib"))
        with self.assertRaisesRegex(DistributionError, "unexpected ELF RUNPATH"):
            self.run_audit()
        shutil.copyfile(self.root / "baseline", self.payload / executable)
        with self.assertRaisesRegex(DistributionError, "GMP does not match"):
            self.run_audit()

    def test_refuses_unexpected_images_and_wrong_gmp_bytes(self):
        unexpected = self.payload / "lib" / "other.so"
        shutil.copyfile(self.payload / GMP_PATH, unexpected)
        with self.assertRaisesRegex(DistributionError, "native image inventory differs"):
            self.run_audit()
        unexpected.unlink()
        self.policy["gmp"]["sha256"] = "a" * 64
        with self.assertRaisesRegex(DistributionError, "GMP digest differs"):
            self.run_audit()


if __name__ == "__main__":
    unittest.main()
