"""Regression tests for the pinned v0.3.1 checkers of the compatibility matrix.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import hashlib
import io
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

import legacy_kernel
from legacy_kernel import LegacyError, choose_route, load_pins, plan, prepare

CHECKER = b"published v0.3.1 checker\n"
BUILT = b"rebuilt v0.3.1 checker\n"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tar_bytes(members, *, gzip=False):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w:gz" if gzip else "w") as archive:
        for name, data, mode in members:
            info = tarfile.TarInfo(name)
            if data is None:
                info.type, info.linkname = tarfile.SYMTYPE, "elsewhere"
            else:
                info.size, info.mode = len(data), mode
            archive.addfile(info, None if data is None else io.BytesIO(data))
    return stream.getvalue()


class FakeHost:
    """Plays curl, git, lean and lake; tar runs for real on the fake bytes."""

    def __init__(self, archive=b"", *, toolchain="leanprover/lean4:v4.35.0\n", lean="4.35.0", built=BUILT,
                 have_commit=True, lake_fails=False):
        self.archive, self.toolchain, self.lean, self.built = archive, toolchain, lean, built
        self.lake_fails = lake_fails
        self.have_commit = have_commit
        self.commands = []
        self.environments = []

    def __call__(self, command, **options):
        self.commands.append([str(part) for part in command])
        name = Path(command[0]).name
        if name == "curl":
            Path(command[command.index("--output") + 1]).write_bytes(self.archive)
            return subprocess.CompletedProcess(command, 0)
        if name == "tar":
            return subprocess.run(command, check=True, **options)
        if command[:2] == ["git", "cat-file"]:
            return subprocess.CompletedProcess(command, 0 if self.have_commit else 1, b"", b"")
        if command[:2] == ["git", "fetch"]:
            self.have_commit = True
            return subprocess.CompletedProcess(command, 0)
        if command[:2] == ["git", "archive"]:
            tree = tar_bytes([("lean-kernel/lean-toolchain", self.toolchain.encode(), 0o644),
                              ("lean-kernel/Main.lean", b"def main : IO Unit := pure ()\n", 0o644)])
            return subprocess.CompletedProcess(command, 0, tree, b"")
        self.environments.append(options.get("env"))
        if command == ["lean", "--version"]:
            return subprocess.CompletedProcess(command, 0, f"Lean (version {self.lean}, x86_64, Release)\n", "")
        if command == ["lake", "build", "qleisli-kernel"]:
            options["stdout"].write(b"Build completed successfully.\n")
            if self.lake_fails:
                raise subprocess.CalledProcessError(1, command)
            binary = Path(options["cwd"]) / ".lake/build/bin/qleisli-kernel"
            binary.parent.mkdir(parents=True)
            binary.write_bytes(self.built)
            binary.chmod(0o755)
            return subprocess.CompletedProcess(command, 0)
        raise AssertionError(f"unexpected command {command}")


class LegacyKernelTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.pins = copy.deepcopy(load_pins())
        self.count = 0

    def work(self):
        self.count += 1
        return self.root / f"work-{self.count}"

    def published(self, members):
        archive = tar_bytes(members, gzip=True)
        entry = self.pins["targets"]["aarch64-apple-darwin"]
        entry.update(archive_sha256=sha(archive), checker_sha256=sha(CHECKER))
        return archive

    def test_the_reviewed_table_covers_every_paired_target(self):
        pins = load_pins()
        self.assertEqual(pins["source"]["commit"], "e36e64bee474b5bef58b7bb258778b3c89c5a2c9")
        self.assertEqual({target: choose_route(target, entry) for target, entry in pins["targets"].items()},
                         {"x86_64-unknown-linux-gnu": "release", "aarch64-apple-darwin": "release",
                          "x86_64-apple-darwin": "tag-build"})
        # The tag-built Intel checker is pinned to its first hosted rebuild.
        self.assertEqual(pins["targets"]["x86_64-apple-darwin"]["checker_sha256"],
                         "1f87439b5ac666acffbee99a379902a415c09e3ca5bb5020de7e912f164021fb")
        baselines = (legacy_kernel.ROOT / "packaging/baselines.toml").read_text()
        for target in pins["targets"]:
            self.assertIn(f"[targets.{target}]", baselines)

    def test_a_published_archive_yields_its_single_pinned_checker(self):
        archive = self.published([("pkg/bin/qleisli-kernel", CHECKER, 0o755), ("pkg/LICENSE", b"text\n", 0o644)])
        host = FakeHost(archive)
        report = prepare("aarch64-apple-darwin", self.work(), pins=self.pins, runner=host)
        self.assertEqual((report["route"], report["checker_sha256"]), ("release", sha(CHECKER)))
        self.assertEqual(Path(report["checker"]).read_bytes(), CHECKER)
        url = host.commands[0][-1]
        self.assertEqual(url, "https://github.com/MGYamada/Qleisli/releases/download/v0.3.1/"
                              "qleisli-kernel-0.3.1-aarch64-apple-darwin.tar.gz")
        self.assertIn("--max-filesize", host.commands[0])

    def test_published_archives_that_differ_are_refused(self):
        good = [("pkg/bin/qleisli-kernel", CHECKER, 0o755)]
        cases = [
            ("archive digest", None, "differs from its release digest"),
            ("two checkers", good + [("pkg/other/qleisli-kernel", CHECKER, 0o755)], "found 2"),
            ("no checker", [("pkg/LICENSE", b"text\n", 0o644)], "found 0"),
            ("not executable", [("pkg/bin/qleisli-kernel", CHECKER, 0o644)], "not an executable regular file"),
            ("symlink", [("pkg/bin/qleisli-kernel", None, 0o755)], "not an executable regular file"),
            ("other bytes", [("pkg/bin/qleisli-kernel", b"other\n", 0o755)], "differs from the pinned"),
        ]
        for label, members, message in cases:
            with self.subTest(label), self.assertRaisesRegex(LegacyError, message):
                archive = self.published(members or good)
                if members is None:
                    archive += b"\0"
                prepare("aarch64-apple-darwin", self.work(), pins=self.pins, runner=FakeHost(archive))

    def test_a_release_without_a_checker_pin_relies_on_its_archive_digest(self):
        archive = self.published([("pkg/bin/qleisli-kernel", CHECKER, 0o755)])
        del self.pins["targets"]["aarch64-apple-darwin"]["checker_sha256"]
        report = prepare("aarch64-apple-darwin", self.work(), pins=self.pins, runner=FakeHost(archive))
        self.assertEqual(report["checker_sha256"], sha(CHECKER))

    def test_the_intel_checker_is_rebuilt_from_the_tag_without_the_paired_floor(self):
        self.pins["targets"]["x86_64-apple-darwin"]["checker_sha256"] = sha(BUILT)
        host = FakeHost(have_commit=False)
        environ = {"PATH": "/elan/bin", "HOME": "/home", "MACOSX_DEPLOYMENT_TARGET": "15.0", "LEAN_CC": "cc"}
        report = prepare("x86_64-apple-darwin", self.work(), pins=self.pins, runner=host, environ=environ)
        self.assertEqual((report["route"], report["checker_sha256"]), ("tag-build", sha(BUILT)))
        self.assertEqual(report["source"]["commit"], self.pins["source"]["commit"])
        self.assertEqual(report["source"]["environment"], ["HOME", "PATH"])
        self.assertIn(["git", "fetch", "--no-tags", "--depth=1", "origin", self.pins["source"]["commit"]],
                      host.commands)
        self.assertEqual(host.environments, [{"PATH": "/elan/bin", "HOME": "/home"}] * 2)
        self.assertEqual(Path(report["checker"]).read_bytes(), BUILT)
        # The build's own output stays out of the report on stdout.
        self.assertEqual(Path(report["build_log"]).read_bytes(), b"Build completed successfully.\n")

    def test_tag_builds_fail_closed(self):
        target = "x86_64-apple-darwin"
        del self.pins["targets"][target]["checker_sha256"]
        with self.subTest("no pin"), self.assertRaisesRegex(LegacyError, f"this build produced {sha(BUILT)}"):
            prepare(target, self.work(), pins=self.pins, runner=FakeHost(), environ={})
        self.pins["targets"][target]["checker_sha256"] = sha(CHECKER)
        with self.subTest("other bytes"), self.assertRaisesRegex(LegacyError, "differs from the pinned"):
            prepare(target, self.work(), pins=self.pins, runner=FakeHost(), environ={})
        self.pins["targets"][target]["checker_sha256"] = sha(BUILT)
        for label, host, message in (
            ("tagged toolchain", FakeHost(toolchain="leanprover/lean4:v4.36.0\n"), "lean-toolchain differs"),
            ("installed Lean", FakeHost(lean="4.36.0"), "expected Lean 4.35.0"),
            ("failed build", FakeHost(lake_fails=True), "the tag build failed; see .*lake-build.log"),
        ):
            with self.subTest(label), self.assertRaisesRegex(LegacyError, message):
                prepare(target, self.work(), pins=self.pins, runner=host, environ={})

    def test_only_a_pinned_tag_build_has_a_cache_key(self):
        target = "x86_64-apple-darwin"
        del self.pins["targets"][target]["checker_sha256"]
        self.assertEqual(plan("aarch64-apple-darwin", pins=self.pins)["cache_key"], None)
        self.assertEqual(plan(target, pins=self.pins), dict(target=target, route="tag-build", cache_key=None))
        self.pins["targets"][target]["checker_sha256"] = sha(BUILT)
        self.assertEqual(plan(target, pins=self.pins)["cache_key"], f"qleisli-kernel-0.3.1-{target}-{sha(BUILT)}")
        rebuilt = plan("aarch64-apple-darwin", route="tag-build", pins=self.pins)
        pinned = self.pins["targets"]["aarch64-apple-darwin"]["checker_sha256"]
        self.assertEqual(rebuilt["cache_key"], f"qleisli-kernel-0.3.1-aarch64-apple-darwin-{pinned}")
        with self.assertRaisesRegex(LegacyError, "only a pinned tag build is cached"):
            prepare("aarch64-apple-darwin", self.work(), pins=self.pins, cached=self.root / "c", runner=FakeHost())

    def test_a_cached_checker_is_used_only_if_it_matches_the_pin(self):
        target = "x86_64-apple-darwin"
        self.pins["targets"][target]["checker_sha256"] = sha(BUILT)
        cached = self.root / "cache/qleisli-kernel"
        cached.parent.mkdir()
        outside = self.root / "outside"
        outside.write_bytes(BUILT)
        for label, setup, state in (
            ("miss", lambda: None, "miss"),
            ("hit", lambda: None, "hit"),
            ("other bytes", lambda: cached.write_bytes(b"planted\n"), "stale"),
            ("symlink", lambda: (cached.unlink(), cached.symlink_to(outside)), "stale"),
        ):
            with self.subTest(label):
                setup()
                host = FakeHost()
                report = prepare(target, self.work(), pins=self.pins, cached=cached, runner=host, environ={})
                self.assertEqual((report["cache"], report["checker_sha256"]), (state, sha(BUILT)))
                built = ["lake", "build", "qleisli-kernel"] in host.commands
                self.assertEqual(built, state != "hit")
                self.assertEqual(Path(report["checker"]).read_bytes(), BUILT)
                self.assertTrue(Path(report["checker"]).stat().st_mode & 0o100)
                # A rebuild refreshes the cache with the pinned bytes, never through a link.
                self.assertFalse(cached.is_symlink())
                self.assertEqual(cached.read_bytes(), BUILT)
                self.assertEqual(outside.read_bytes(), BUILT)
        with self.subTest("a wrong rebuild is not cached"), self.assertRaisesRegex(LegacyError, "differs from the pinned"):
            cached.write_bytes(b"planted\n")
            prepare(target, self.work(), pins=self.pins, cached=cached, runner=FakeHost(built=b"other\n"),
                    environ={})
        self.assertEqual(cached.read_bytes(), b"planted\n")

    def test_routes_and_work_directories_are_checked(self):
        with self.assertRaisesRegex(LegacyError, "needs a published archive or a pinned checker digest"):
            prepare("x86_64-unknown-linux-gnu", self.work(), route="tag-build", pins=self.pins, runner=FakeHost())
        with self.assertRaisesRegex(LegacyError, "needs a published archive"):
            prepare("x86_64-apple-darwin", self.work(), route="release", pins=self.pins, runner=FakeHost())
        with self.assertRaisesRegex(LegacyError, "no reviewed v0.3.1 checker"):
            prepare("riscv64gc-unknown-linux-gnu", self.work(), pins=self.pins, runner=FakeHost())
        busy = self.work()
        busy.mkdir()
        (busy / "left-over").write_text("x")
        with self.assertRaisesRegex(LegacyError, "empty work directory"):
            prepare("aarch64-apple-darwin", busy, pins=self.pins, runner=FakeHost())

    def test_the_table_rejects_malformed_pins(self):
        text = legacy_kernel.PINS.read_text()
        for label, old, new, message in (
            ("format", 'format = "qleisli.legacy-kernels"', 'format = "other"', "format"),
            ("commit", 'commit = "e36e64bee', 'commit = "e36e64be', "version, tag, commit"),
            ("archive name", 'archive = "qleisli-kernel-0.3.1-aarch64', 'archive = "qleisli-kernel-0.3.0-aarch64',
             "unexpected archive name"),
            ("digest", 'checker_sha256 = "f9182115', 'checker_sha256 = "F9182115', "not a SHA-256"),
            ("unknown field", "[targets.x86_64-apple-darwin]\n", "[targets.x86_64-apple-darwin]\nurl = \"x\"\n",
             "unknown legacy checker fields"),
        ):
            with self.subTest(label), self.assertRaisesRegex(LegacyError, message):
                path = self.root / f"{label}.toml"
                self.assertIn(old, text)
                path.write_text(text.replace(old, new, 1))
                load_pins(path)


if __name__ == "__main__":
    unittest.main()
