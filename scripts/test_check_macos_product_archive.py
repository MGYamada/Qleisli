#!/usr/bin/env python3
"""Check the pairing of product and payload deployment declarations.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import Mock, patch
from xml.etree import ElementTree

import rust_notices
from check_macos_product_archive import CHECKER, CLI, GMP, check_archive, verify_expanded
from check_ratification_packet import PacketError

ARM = "aarch64-apple-darwin"
INTEL = "x86_64-apple-darwin"


class RustNoticeTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.cache = self.root / "cache"
        (self.cache / "registry").mkdir(parents=True)
        (self.root / "release").mkdir()

    def add_crate(self, name, files):
        package = f"{name}-1.2.3"
        manifest = f'[package]\nname="{name}"\nversion="1.2.3"\nlicense="MIT"\n'
        archive = self.cache / "registry" / f"{package}.crate"
        with tarfile.open(archive, "w:gz") as stream:
            for path, data in [("Cargo.toml", manifest.encode()), *files]:
                entry = tarfile.TarInfo(f"{package}/{path}")
                entry.size = len(data)
                stream.addfile(entry, io.BytesIO(data))
        checksum = hashlib.sha256(archive.read_bytes()).hexdigest()
        with (self.root / "Cargo.lock").open("a") as lock:
            lock.write(f'[[package]]\nname="{name}"\nversion="1.2.3"\n'
                       f'source="{rust_notices.REGISTRY}"\nchecksum="{checksum}"\n')
        return archive

    def test_locked_notices_preserve_distinct_attributions_and_share_identical_texts(self):
        common = b"License with trailing newline\n"
        self.add_crate("second", [("LICENSE", common), ("COPYRIGHT", b"Copyright B")])
        self.add_crate("first", [("LICENSE-MIT", common), ("dep/NOTICE", b"Copyright A")])
        data = rust_notices.render(self.root, self.cache)
        self.assertLess(data.index(b"first 1.2.3  (MIT)"), data.index(b"second 1.2.3  (MIT)"))
        self.assertEqual(data.count(common), 1)
        for attribution in (b"Copyright A", b"Copyright B"):
            self.assertIn(attribution, data)
        (self.root / rust_notices.SOURCE).write_bytes(data)
        self.assertTrue(rust_notices.matches(self.root, data))
        self.add_crate("new-dependency", [("LICENSE", common)])
        self.assertFalse(rust_notices.matches(self.root, data))

    def test_rejects_archive_changed_after_locking(self):
        archive = self.add_crate("changed", [("LICENSE", b"license")])
        archive.write_bytes(archive.read_bytes() + b"changed")
        with self.assertRaisesRegex(ValueError, "missing verified"):
            rust_notices.render(self.root, self.cache)

    def test_notice_alone_cannot_replace_license(self):
        self.add_crate("incomplete", [("NOTICE", b"attribution")])
        with self.assertRaisesRegex(ValueError, "missing license"):
            rust_notices.render(self.root, self.cache)


class ProductArchiveTests(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        self.root = Path(directory)
        self.component = self.root / "component.pkg"
        self.payload = self.component / "Payload"
        (self.payload / "bin").mkdir(parents=True)
        self.notices = self.payload / rust_notices.PAYLOAD
        self.notices.parent.mkdir(parents=True)
        self.notices.write_bytes((rust_notices.ROOT / rust_notices.SOURCE).read_bytes())
        self.notices.chmod(0o644)
        for name in (CLI, CHECKER):
            path = self.payload / name
            path.write_bytes(name.encode())
            path.chmod(0o755)
        (self.component / "PackageInfo").write_text('<pkg-info identifier="org.example.paired" version="0.3.2"/>')
        self.distribution = ElementTree.fromstring("""
<installer-gui-script>
  <pkg-ref id="org.example.paired"/>
  <options hostArchitectures="arm64"/>
  <volume-check><allowed-os-versions><os-version min="15.8"/></allowed-os-versions></volume-check>
  <pkg-ref id="org.example.paired" version="0.3.2">#component.pkg</pkg-ref>
</installer-gui-script>
""")
        self.inspect_image = Mock(return_value={"deployment": {"minimum": "15.8.0"}})

    def verify(self, target=ARM, minimum="15.8.0"):
        ElementTree.ElementTree(self.distribution).write(self.root / "Distribution")
        return verify_expanded(self.root, target, minimum, inspect_image=self.inspect_image)

    def test_two_thin_targets_and_bundled_gmp(self):
        (self.payload / "lib").mkdir()
        (self.payload / GMP).write_bytes(b"GMP")
        for target, architecture in ((ARM, "arm64"), (INTEL, "x86_64")):
            with self.subTest(target=target):
                self.distribution.find("options").set("hostArchitectures", architecture)
                self.inspect_image.reset_mock()
                report = self.verify(target)
                self.assertEqual(report["host_architecture"], architecture)
                self.assertEqual(report["minimum_macos"], "15.8")
                self.assertEqual(report["image_minima"], {name: "15.8.0" for name in (CLI, CHECKER, GMP)})
                self.assertIn("sha256", report["payload"][CHECKER])
                self.inspect_image.assert_any_call(self.payload / GMP, target, "DYLIB")
                self.inspect_image.assert_any_call(self.payload / CHECKER, target, "EXECUTE")

    def test_missing_or_modified_locked_notices_are_refused(self):
        self.notices.write_bytes(self.notices.read_bytes().replace(b"winnow", b"absent"))
        with self.assertRaisesRegex(PacketError, "Rust dependency notices"):
            self.verify()
        self.notices.unlink()
        with self.assertRaisesRegex(PacketError, "Rust dependency notices"):
            self.verify()

    def test_default_dual_architecture_refused(self):
        self.distribution.find("options").set("hostArchitectures", "x86_64,arm64")
        with self.assertRaisesRegex(PacketError, "declare only arm64"):
            self.verify()
        self.inspect_image.assert_not_called()

    def test_missing_and_wrong_product_minima_refused(self):
        version = self.distribution.find("./volume-check/allowed-os-versions/os-version")
        for minimum in (None, "15.7", "15.9"):
            with self.subTest(minimum=minimum):
                version.attrib.clear()
                if minimum is not None:
                    version.set("min", minimum)
                with self.assertRaisesRegex(PacketError, "differs from the reviewed minimum"):
                    self.verify()
        self.inspect_image.assert_not_called()

    def test_newer_checker_refused_even_with_correct_product_declaration(self):
        self.inspect_image.side_effect = [
            {"deployment": {"minimum": "11.0"}}, {"deployment": {"minimum": "99.0"}},
        ]
        with self.assertRaisesRegex(PacketError, r"qleisli-kernel declares minimum macOS 99\.0"):
            self.verify()

    def test_path_outside_product_refused(self):
        self.distribution.findall("pkg-ref")[-1].text = "#../component.pkg"
        with self.assertRaisesRegex(PacketError, "invalid component archive name"):
            self.verify()

    def test_wrong_archive_digest_prevents_expansion(self):
        archive = self.root / "wrong.pkg"
        archive.write_bytes(b"wrong")
        with patch("check_macos_product_archive.run") as expand:
            with self.assertRaisesRegex(PacketError, "SHA-256 differs"):
                check_archive(archive, "0" * 64, ARM, "15.8")
            expand.assert_not_called()


if __name__ == "__main__":
    unittest.main()
