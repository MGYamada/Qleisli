#!/usr/bin/env python3
"""Tests for the reviewed GMP table, the configure readout and the build receipt.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path
import re
import sys
import tempfile
import time
import unittest

from build_pinned_gmp import (ROOT, BuildError, build_environment, check_selection, configure_argv, load_baselines,
                              parse_check_log, parse_config_log, parse_header, run_step, verify_receipt,
                              verify_source)

ARM = "aarch64-apple-darwin"
INTEL = "x86_64-apple-darwin"
LINUX = "x86_64-unknown-linux-gnu"
CONFIG_LOG = """## ---------------- ##
## Cache variables. ##
## ---------------- ##
ABI=64
CC=gcc
CFLAGS=-O2 -pedantic -march=armv8-a
path= arm64 generic

## ----------------- ##
## Output variables. ##
## ----------------- ##

ABI='64'
CC='gcc'
CFLAGS='-O2 -pedantic -march=armv8-a'
GMP_LIMB_BITS='64'
build='aarch64-apple-darwin'
host='aarch64-apple-darwin'
"""
HEADER = """#define GMP_LIMB_BITS                      64
#define GMP_NAIL_BITS                      0
#define __GMP_CFLAGS "-O2 -pedantic -march=armv8-a"
#define __GNU_MP_VERSION            6
#define __GNU_MP_VERSION_MINOR      3
#define __GNU_MP_VERSION_PATCHLEVEL 0
"""


class ReviewedTable(unittest.TestCase):
    def setUp(self):
        self.baselines = load_baselines()

    def test_old_python_reports_the_prerequisite_before_loading_tomllib(self):
        result = subprocess.run(
            [sys.executable, "-c",
             "import runpy, sys; sys.version_info = (3, 10, 0); "
             "sys.modules['tomllib'] = None; runpy.run_path(sys.argv[1], run_name='__main__')",
             str(ROOT / "scripts/build_pinned_gmp.py"), "--help"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("requires Python 3.11 or later", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_pins_generic_triples_and_floors_for_the_three_rehearsal_hosts(self):
        targets = self.baselines["targets"]
        self.assertEqual(sorted(targets), [ARM, INTEL, LINUX])
        self.assertEqual(targets[ARM]["gmp_path"], ["arm64", "generic"])
        # configure's x86_64/k8 code failed GMP's own tests on macOS, so Intel macOS uses core2.
        self.assertEqual((targets[INTEL]["gmp_triple"], targets[INTEL]["gmp_path"]),
                         ("core2-apple-darwin", ["x86_64/core2", "x86_64", "generic"]))
        self.assertEqual(targets[LINUX]["gmp_path"], ["x86_64/k8", "x86_64", "generic"])
        self.assertEqual({targets[name]["minimum_macos"] for name in (ARM, INTEL)}, {"15.0"})
        self.assertEqual((targets[LINUX]["os_release"], targets[LINUX]["glibc"]), ("ubuntu:24.04", "2.39"))
        self.assertEqual(self.baselines["gmp"]["sha256"],
                         "a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898")

    def test_runners_match_the_rehearsal_and_signing_workflows(self):
        runners = {}
        for workflow in (ROOT / ".github/workflows").glob("unsigned-package-*.yml"):
            text = workflow.read_text()
            target = re.search(r"(?m)^          target: (\S+)$", text)[1]
            runner = re.search(r"(?m)^    runs-on: (\S+)$", text)[1]
            runners[target] = runner
        self.assertEqual(runners, {name: entry["runner"] for name, entry in self.baselines["targets"].items()})
        signing = (ROOT / ".github/workflows/macos-signing-rehearsal.yml").read_text()
        self.assertIn(f"inputs.target == '{INTEL}' && '{self.baselines['targets'][INTEL]['runner']}' || "
                      f"'{self.baselines['targets'][ARM]['runner']}'", signing)

    def test_configure_names_the_triple_for_both_build_and_host(self):
        argv = configure_argv(Path("/src"), self.baselines["targets"][INTEL], Path("/prefix"))
        self.assertEqual(argv, ["/src/configure", "--build=core2-apple-darwin", "--host=core2-apple-darwin",
                                "--disable-shared", "--enable-static", "--with-pic", "--prefix=/prefix"])

    def test_environment_refuses_ambient_compiler_settings_and_other_floors(self):
        arm, linux = self.baselines["targets"][ARM], self.baselines["targets"][LINUX]
        environment = build_environment(arm, {"PATH": "/usr/bin"})
        self.assertEqual((environment["MACOSX_DEPLOYMENT_TARGET"], environment["ZERO_AR_DATE"]), ("15.0", "1"))
        self.assertEqual(build_environment(arm, {"MACOSX_DEPLOYMENT_TARGET": "15.0"})["MACOSX_DEPLOYMENT_TARGET"],
                         "15.0")
        with self.assertRaisesRegex(BuildError, "differs from the reviewed baseline"):
            build_environment(arm, {"MACOSX_DEPLOYMENT_TARGET": "15.8.3"})
        with self.assertRaisesRegex(BuildError, "unset CC, CFLAGS"):
            build_environment(linux, {"CC": "clang", "CFLAGS": "-march=native"})
        self.assertNotIn("MACOSX_DEPLOYMENT_TARGET", build_environment(linux, {"MACOSX_DEPLOYMENT_TARGET": "15.0"}))

    def test_environment_refuses_make_and_tool_overrides(self):
        for name in ("MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEFILES", "MAKE", "AR", "ARFLAGS",
                     "RANLIB", "NM", "M4", "CPP", "AS", "LD"):
            with self.subTest(name=name), self.assertRaisesRegex(BuildError, f"unset {name}:"):
                build_environment(self.baselines["targets"][ARM], {name: "CFLAGS=-O1"})

    def test_only_host_paths_and_fixed_values_reach_the_build(self):
        paths = dict(PATH="/usr/bin:/bin", HOME="/home/builder", TMPDIR="/tmp/build")
        ambient = dict(paths, MAKEFLAGS="", MAKEOVERRIDES="CFLAGS=-O1", LIBRARY_PATH="/some/lib",
                       ac_cv_prog_CC="other-cc", LC_ALL="fr_FR", ZERO_AR_DATE="0")
        self.assertEqual(build_environment(self.baselines["targets"][LINUX], ambient),
                         dict(paths, LC_ALL="C", ZERO_AR_DATE="1"))


class ConfigureReadout(unittest.TestCase):
    def setUp(self):
        self.entry = load_baselines()["targets"][ARM]

    def test_reads_the_selected_path_and_flags(self):
        selected = parse_config_log(CONFIG_LOG)
        self.assertEqual(selected["path"], ["arm64", "generic"])
        self.assertEqual((selected["host"], selected["build"], selected["ABI"]), (ARM, ARM, "64"))
        header = parse_header(HEADER)
        self.assertEqual(header, dict(version="6.3.0", limb_bits=64, nail_bits=0,
                                      cflags="-O2 -pedantic -march=armv8-a"))
        check_selection(selected, header, self.entry)

    def test_refuses_cpu_specific_code_and_flag_drift(self):
        header = parse_header(HEADER)
        tuned = parse_config_log(CONFIG_LOG.replace("path= arm64 generic", "path= arm64/applem1 arm64 generic"))
        with self.assertRaisesRegex(BuildError, "not the generic"):
            check_selection(tuned, header, self.entry)
        native = parse_config_log(CONFIG_LOG.replace("-march=armv8-a'", "-march=native'"))
        with self.assertRaisesRegex(BuildError, "compiler flags"):
            check_selection(native, header, self.entry)
        with self.assertRaisesRegex(BuildError, "one mpn path"):
            parse_config_log(CONFIG_LOG.replace("path= arm64 generic\n", ""))
        with self.assertRaisesRegex(BuildError, "64-bit limbs"):
            check_selection(parse_config_log(CONFIG_LOG),
                            parse_header(HEADER.replace("NAIL_BITS                      0", "NAIL_BITS 2")),
                            self.entry)

    def test_make_check_must_pass_without_failures(self):
        summary = "# TOTAL: 3\n# PASS:  3\n# SKIP:  0\n# FAIL:  0\n# ERROR: 0\n"
        self.assertEqual(parse_check_log(summary * 2)["PASS"], 6)
        for broken in (summary.replace("# FAIL:  0", "# FAIL:  1"), summary.replace("# PASS:  3", "# PASS:  0"),
                       summary.replace("# ERROR: 0", "# ERROR: 2"), ""):
            with self.assertRaises(BuildError):
                parse_check_log(broken)


class BuildSteps(unittest.TestCase):
    def test_a_hung_step_and_its_children_stop_at_the_limit(self):
        with tempfile.TemporaryDirectory() as directory, open(Path(directory) / "log", "wb") as stream:
            marker = Path(directory) / "child-survived"
            command = ["/bin/sh", "-c", f"(sleep 3; touch {marker}) & wait"]
            with self.assertRaisesRegex(BuildError, "did not finish within"):
                run_step(command, directory, {"PATH": "/usr/bin:/bin"}, stream, 0.01, "log")
            time.sleep(3.5)
            self.assertFalse(marker.exists())
            with self.assertRaisesRegex(BuildError, "failed; see log"):
                run_step(["/bin/sh", "-c", "exit 2"], directory, {"PATH": "/usr/bin:/bin"}, stream, 1, "log")
            run_step(["/bin/sh", "-c", "exit 0"], directory, {"PATH": "/usr/bin:/bin"}, stream, 1, "log")


class Receipt(unittest.TestCase):
    def setUp(self):
        self.baselines = load_baselines()
        self.directory = tempfile.TemporaryDirectory()
        self.prefix = Path(self.directory.name)
        (self.prefix / "include").mkdir()
        (self.prefix / "lib").mkdir()
        (self.prefix / "include/gmp.h").write_text(HEADER)
        (self.prefix / "lib/libgmp.a").write_bytes(b"pinned archive")
        gmp = self.baselines["gmp"]
        digest = lambda path: hashlib.sha256((self.prefix / path).read_bytes()).hexdigest()
        self.receipt = dict(
            format="qleisli.gmp-build", version=1, target=INTEL,
            source=dict(name=gmp["tarball"], sha256=gmp["sha256"], size=gmp["size"]),
            configure=dict(host="core2-apple-darwin", build="core2-apple-darwin",
                           path=["x86_64/core2", "x86_64", "generic"]),
            environment=dict(MACOSX_DEPLOYMENT_TARGET="15.0", ZERO_AR_DATE="1"),
            header=dict(sha256=digest("include/gmp.h"), version="6.3.0", limb_bits=64, nail_bits=0),
            library=dict(sha256=digest("lib/libgmp.a"), minimum_macos="15.0"),
        )

    def tearDown(self):
        self.directory.cleanup()

    def test_binds_the_prefix_bytes_to_the_reviewed_table(self):
        self.assertEqual(verify_receipt(self.receipt, self.prefix, INTEL, self.baselines)["minimum_macos"], "15.0")
        (self.prefix / "lib/libgmp.a").write_bytes(b"rebuilt archive")
        with self.assertRaisesRegex(BuildError, "differs from its receipt"):
            verify_receipt(self.receipt, self.prefix, INTEL, self.baselines)

    def test_refuses_another_target_source_path_or_floor(self):
        changes = (("target", ARM, "unexpected GMP build receipt"),
                   ("source.sha256", "0" * 64, "another GMP source"),
                   ("configure.path", ["x86_64/zen3", "x86_64", "generic"], "generic GMP configuration"),
                   ("environment.MACOSX_DEPLOYMENT_TARGET", "15.7.9", "deployment floor"),
                   ("library.minimum_macos", "15.7.9", "deployment floor"))
        for field, value, message in changes:
            receipt = copy.deepcopy(self.receipt)
            *parents, name = field.split(".")
            node = receipt
            for parent in parents:
                node = node[parent]
            node[name] = value
            with self.subTest(field=field), self.assertRaisesRegex(BuildError, message):
                verify_receipt(receipt, self.prefix, INTEL, self.baselines)

    def test_source_must_match_the_pinned_size_and_digest(self):
        tarball = self.prefix / "gmp-6.3.0.tar.xz"
        tarball.write_bytes(b"source")
        pinned = dict(version="6.3.0", size=6, sha256=hashlib.sha256(b"source").hexdigest())
        verify_source(tarball, pinned)
        for other in (dict(pinned, size=7), dict(pinned, sha256="0" * 64)):
            with self.assertRaisesRegex(BuildError, "not the pinned GMP"):
                verify_source(tarball, other)
        with self.assertRaisesRegex(BuildError, "not the pinned GMP"):
            verify_source(tarball, self.baselines["gmp"])


class CargoReceipt(unittest.TestCase):
    def test_build_script_binds_the_exact_library_before_invoking_cc(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            script = root / "build-script"
            subprocess.run(["rustc", "--edition=2024", ROOT / "rinf-gmp/backend/build.rs",
                            "-o", script], check=True)
            receipt = root / "gmp-build.json"
            library = root / "lib/libgmp.a"
            library.parent.mkdir()
            header = root / "include/gmp.h"
            header.parent.mkdir()
            header.write_bytes(b"header")
            data = b"A" * 123
            record = dict(format="qleisli.gmp-build", version=1, source=dict(size=42),
                          library=dict(size=len(data), sha256=hashlib.sha256(data).hexdigest()))
            env = dict(os.environ, QLEISLI_GMP_PREFIX=str(root), QLEISLI_GMP_RECEIPT=str(receipt),
                       OUT_DIR=str(root), HOST=LINUX, TARGET=LINUX, CARGO_CFG_TARGET_OS="linux",
                       CC="true", AR="true")

            def check(body, archive, valid=False):
                receipt.write_text(body)
                library.write_bytes(archive)
                result = subprocess.run([script], env=env, capture_output=True, text=True)
                if valid:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("cargo:rustc-link-lib=static:-bundle=gmp", result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0, body)
                    self.assertIn("the GMP receipt does not describe", result.stderr)

            text = json.dumps(record, indent=2)
            check(text, data, valid=True)
            # Package builds drop the caller's PATH, which leaves the system
            # Python. On macOS that is 3.9.
            system = "/usr/bin:/bin:/usr/sbin:/sbin"
            if shutil.which("python3", path=system):
                caller, env["PATH"] = env["PATH"], system
                check(text, data, valid=True)
                check(text, data[:42])
                env["PATH"] = caller
            for bad in (data[:42], data[:12], b"B" * len(data)):
                with self.subTest(length=len(bad)):
                    check(text, bad)
            check(json.dumps(record, separators=(",", ":")), data, valid=True)
            for bad in (text.replace('"size": 123', '"size": 1230'),
                        text.replace('"size": 123', '"size": 42, "size": 123'),
                        text.replace('"size": 123', '"size": 123.0'),
                        text.replace('"library"', '"other"'), text[:-1]):
                with self.subTest(receipt=bad):
                    check(bad, data)


if __name__ == "__main__":
    unittest.main()
