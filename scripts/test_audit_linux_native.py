#!/usr/bin/env python3
"""Check Linux startup audits with native ELF images and fixed parser cases.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import json
from pathlib import Path
import platform
import shutil
import tempfile
import unittest

from audit_linux_native import (
    EXECUTABLES, GMP_NAME, GMP_PATH, LOADER_NAME, RUNPATH, TARGET, audit,
    file_record, parse_elf, parse_startup, read_policy, run,
)
from check_distribution import DistributionError, digest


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
        run(cls.cc, "baseline.c", "-Wl,--no-as-needed", "-lm", "-o", baseline, cwd=cls.root)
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
