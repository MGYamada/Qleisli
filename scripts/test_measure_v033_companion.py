#!/usr/bin/env python3
"""Exercise the four-image source rehearsal without publishing a bundle.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from measure_v033_companion import TOOLS, identity, linkage, measure, observe, pack, reconstruct, tool_identity


class Assembly(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.bins = self.work / "stock"
        self.bins.mkdir()
        for name in TOOLS:
            file = self.bins / name
            file.write_bytes(name.encode())
            file.chmod(0o755)
        self.archive = self.work / "tools.tar"
        self.tools, self.receipt = pack(self.bins, self.archive)

    def test_no_credentials_during_the_build(self):
        for variable in ("GH_TOKEN", "GITHUB_TOKEN", "CARGO_REGISTRY_TOKEN", "CARGO_REGISTRIES_LOCAL_TOKEN"):
            with self.subTest(variable=variable), patch.dict("os.environ", {variable: "fixture"}, clear=True):
                with self.assertRaisesRegex(ValueError, "without repository or registry credentials"):
                    measure(None)

    def test_reproducible_member_order_and_relocation(self):
        second = self.work / "second"
        self.assertEqual(pack(self.bins, second), (self.tools, self.receipt))
        self.assertEqual(self.archive.read_bytes(), second.read_bytes())
        dest = self.work / "bin"
        reconstruct(self.archive, self.tools, self.receipt, dest)
        self.assertEqual({f.name: tool_identity(f) for f in dest.iterdir()}, self.tools)

    def test_changed_archive_or_installed_file(self):
        variants = ((self.tools, identity(b"bad")),
                    (self.tools | dict(qlirgo=identity(b"other")), self.receipt),
                    (self.tools | dict(checker=identity(b"extra")), self.receipt))
        for i, (tools, receipt) in enumerate(variants):
            with self.subTest(i=i), self.assertRaises(ValueError):
                reconstruct(self.archive, tools, receipt, self.work / str(i))

    def test_reject_changed_members_even_with_an_updated_outer_hash(self):
        for i, fields in enumerate((dict(type=tarfile.SYMTYPE, linkname="../other"), dict(mode=0o775),
                                    dict(name="../qlirgo"), dict(uid=9), dict(mtime=1))):
            archive = self.work / f"altered-{i}.tar"
            with tarfile.open(archive, "x:", format=tarfile.USTAR_FORMAT) as tf:
                for name in sorted(TOOLS):
                    info = tarfile.TarInfo("bin/" + name)
                    info.size, info.mode = len(name), 0o755
                    if name == "qlirgo":
                        for k, v in fields.items():
                            setattr(info, k, v)
                    tf.addfile(info, io.BytesIO(name.encode()))
            with self.subTest(i=i), self.assertRaises(ValueError):
                reconstruct(archive, self.tools, identity(archive.read_bytes()), self.work / str(i))

    def test_duplicate_missing_linked_or_unexecutable(self):
        exe = self.bins / "qlirgo"
        exe.write_bytes(b"qlidoc")
        with self.assertRaises(ValueError):
            pack(self.bins, self.work / "duplicate")
        exe.chmod(0o644)
        with self.assertRaises(ValueError):
            tool_identity(exe)
        with self.assertRaises(ValueError):
            tool_identity(self.bins / "missing")
        invalid = self.bins / "wrong"
        invalid.symlink_to(self.bins / "qlilint")
        with self.assertRaises(ValueError):
            tool_identity(invalid)

    @patch("measure_v033_companion.subprocess.check_output")
    def test_direct_dependencies_are_baseline_specific(self, call):
        mac = "aarch64-apple-darwin"
        gnu = "x86_64-unknown-linux-gnu"
        libraries = "image:\n\t/usr/lib/libSystem.B.dylib (compatibility version 1)\n"
        libraries += "\t/usr/lib/libiconv.2.dylib (compatibility version 1)\n"
        version = "cmd LC_BUILD_VERSION\n minos 15.0\n"
        call.side_effect = [libraries, version]
        self.assertEqual(linkage("image", mac)["minimum_macos"], "15.0")
        for names, load in ((libraries + " /opt/local/lib.so\n", version), (libraries, "minos 16.0\n"),
                            (libraries, version + "cmd LC_RPATH\n")):
            call.side_effect = [names, load]
            with self.assertRaises(ValueError):
                linkage("image", mac)
        needed = "(NEEDED) Shared library: [libc.so.6]\n"
        call.side_effect = [needed]
        self.assertEqual(linkage("image", gnu)["needed"], ["libc.so.6"])
        for bad in ("(RUNPATH)", "(RPATH)", "(NEEDED) Shared library: [libgmp.so]"):
            call.side_effect = [needed + bad]
            with self.assertRaises(ValueError):
                linkage("image", gnu)

    @patch("measure_v033_companion.subprocess.run")
    def test_mismatched_version_identifier(self, run):
        run.return_value.stderr = b""
        run.return_value.stdout = b'{"result":{"version":"0.3.3"}}'
        with self.assertRaises(ValueError):
            observe(self.bins, self.tools, self.work)


if __name__ == "__main__":
    unittest.main()
