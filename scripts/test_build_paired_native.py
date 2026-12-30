#!/usr/bin/env python3
"""Tests for the paired native build: the toolchain copy, both link records and the map reader.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from build_paired_native import (ANALYSIS_V035, ANALYSIS_V036, CHECKER_BUILD, CHECKER_FIXTURES, COMPILER_INPUTS, POLICY, ROOT, SYSTEM_PATH,
                                 audit_checker, build_checker, build_pair,
                                 cli_environment, compare_symbol_sizes, copy_toolchain, link_command, link_search,
                                 link_tokens, map_archives, refuse_ambient, runtime_gmp_imports, stage_checker,
                                 stage_compiler)
from build_pinned_gmp import BuildError
from check_distribution import DistributionError

PINNED = "/work/gmp-install/lib/libgmp.a"


class LinkMap(unittest.TestCase):
    def test_reads_the_archive_from_apple_lld_and_gnu_maps(self):
        maps = {
            "ld64": ("# Object files:\n[  0] linker synthesized\n"
                     "[  5] /work/compiler/target/release/deps/libqleisli_gmp-1.rlib(mpz.o)\n"
                     f"[  6] {PINNED}[12](add.o)\n[  7] {PINNED}[13](mul.o)\n"),
            "lld": f"       0        0     0     1         {PINNED}(add.o):(.text.__gmpz_add)\n",
            "bfd": f"Archive member included to satisfy reference by file (symbol)\n\n{PINNED}(add.o)\n"
                   "                              /work/qleisli.o (__gmpz_add)\n",
        }
        for linker, text in maps.items():
            with self.subTest(linker=linker):
                self.assertEqual(map_archives(text), [PINNED])

    def test_names_every_other_gmp_library(self):
        text = (f"[  6] {PINNED}[12](add.o)\n[  7] /opt/homebrew/lib/libgmp.10.dylib\n"
                "/usr/lib/x86_64-linux-gnu/libgmp.so.10\n/stock/lib/libgmp.a(mul.o)\n")
        self.assertEqual(map_archives(text), sorted([PINNED, "/opt/homebrew/lib/libgmp.10.dylib",
                                                     "/usr/lib/x86_64-linux-gnu/libgmp.so.10",
                                                     "/stock/lib/libgmp.a"]))
        self.assertEqual(map_archives("[  5] /work/deps/libqleisli_gmp_shim.a(mpz.o)\n"), [])


class CheckerLink(unittest.TestCase):
    copy = Path("/work/lean-toolchain")

    def test_requires_one_link_by_the_copy(self):
        checker = Path("/work/checker-source/lean-kernel") / CHECKER_BUILD
        line = f"trace: .> MACOSX_DEPLOYMENT_TARGET=15.0 {self.copy}/bin/clang -o {checker} @{checker}.rsp"
        self.assertEqual(link_command(f"info\n{line}\n", self.copy, checker), line)
        with self.assertRaisesRegex(BuildError, "one checker link"):
            link_command(line, self.copy, Path("/wrong") / CHECKER_BUILD)
        with self.assertRaisesRegex(BuildError, "not linked by the toolchain copy"):
            link_command(line.replace(str(self.copy), "/home/runner/.elan/toolchains/lean"), self.copy, checker)

    def test_search_paths_stay_inside_the_copy(self):
        tokens = ["-L", f"{self.copy}/lib/lean", "--sysroot", str(self.copy), f"-L{self.copy}/lib", "-lleanrt",
                  "-lgmp"]
        self.assertEqual(link_search(tokens, self.copy),
                         dict(paths=[f"{self.copy}/lib/lean", f"{self.copy}/lib"], sysroots=[str(self.copy)],
                              gmp_flags=1))
        # Lean's Linux release flags name -lgmp in both its internal and extra linker flags.
        linux = tokens[:-1] + ["-Wl,-Bstatic", "-lgmp", "-lunwind", "-Wl,-Bdynamic", "-Wl,--as-needed", "-lgmp"]
        self.assertEqual(link_search(linux, self.copy)["gmp_flags"], 2)
        for extra in (["-L", "/usr/local/lib"], ["--sysroot", "/"], ["--sysroot=/opt/lean"]):
            with self.subTest(extra=extra), self.assertRaisesRegex(BuildError, "outside the toolchain copy"):
                link_search(tokens + extra, self.copy)
        for other in ("/usr/lib/x86_64-linux-gnu/libgmp.a", "-l:libgmp.so.10", "-lgmpxx"):
            with self.subTest(other=other), self.assertRaisesRegex(BuildError, "GMP only as -lgmp"):
                link_search(tokens + [other], self.copy)
        with self.assertRaisesRegex(BuildError, "GMP only as -lgmp"):
            link_search(tokens[:-1], self.copy)
        with self.assertRaisesRegex(BuildError, "outside the toolchain copy"):
            link_search(["-lgmp"], self.copy)

    def test_reads_the_link_arguments_from_the_response_file_or_the_command(self):
        with tempfile.TemporaryDirectory() as directory:
            response = Path(directory) / "qleisli-kernel.rsp"
            response.write_text(f'"-L"\n"{self.copy}/lib/lean"\n"-lgmp"\n')
            linked = f"trace: .> {self.copy}/bin/clang -o {CHECKER_BUILD} @{response}"
            self.assertEqual(link_tokens(linked, response), ["-L", f"{self.copy}/lib/lean", "-lgmp"])
            direct = f"trace: .> {self.copy}/bin/clang -o {CHECKER_BUILD} main.o -L {self.copy}/lib -lgmp"
            self.assertEqual(link_tokens(direct, response)[-3:], ["-L", f"{self.copy}/lib", "-lgmp"])

    def test_runtime_may_import_only_mpz_functions(self):
        listing = "U __gmpz_add\nU __gmpz_init\n                 U malloc\n"
        with patch("build_paired_native.output", return_value=listing):
            self.assertEqual(runtime_gmp_imports(self.copy, darwin=False), ["__gmpz_add", "__gmpz_init"])
        with patch("build_paired_native.output", return_value=listing + "U __gmpn_add_n\n"):
            with self.assertRaisesRegex(BuildError, "only mpz"):
                runtime_gmp_imports(self.copy, darwin=False)
        with patch("build_paired_native.output", return_value="U ___gmpz_add\n"):
            self.assertEqual(runtime_gmp_imports(self.copy, darwin=True), ["___gmpz_add"])

    def test_every_sized_symbol_comes_from_the_pinned_archive(self):
        pinned = {("__gmpz_add", "40"), ("__gmpn_add_n", "60")}
        stock = {("__gmpz_add", "48"), ("__gmpn_add_n", "60")}
        sizes = {"checker": pinned, "pinned": pinned, "stock": stock}
        with patch("build_paired_native.symbol_sizes", side_effect=lambda path: sizes[path]):
            self.assertEqual(compare_symbol_sizes("checker", "pinned", "stock"),
                             dict(compared=2, pinned_mismatches=0, stock_differences=1, conclusive=True))
            sizes["checker"] = stock
            with self.assertRaisesRegex(BuildError, "differ from the pinned archive"):
                compare_symbol_sizes("checker", "pinned", "stock")


class ToolchainCopy(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        root = Path(self.directory.name)
        self.stock, self.copy, self.pinned = root / "stock", root / "work/lean-toolchain", root / "libgmp.a"
        for name, data in (("bin/lake", b"lake"), ("lib/libgmp.a", b"stock gmp"),
                           ("lib/lean/libleanrt.a", b"runtime")):
            (self.stock / name).parent.mkdir(parents=True, exist_ok=True)
            (self.stock / name).write_bytes(data)
        os.symlink("lake", self.stock / "bin/lake-alias")
        self.copy.parent.mkdir()
        self.pinned.write_bytes(b"pinned gmp")

    def tearDown(self):
        self.directory.cleanup()

    def test_replaces_only_the_copy_archive(self):
        self.assertEqual(copy_toolchain(self.stock, self.copy, self.pinned, darwin=False), ["lib/libgmp.a"])
        self.assertEqual((self.copy / "lib/libgmp.a").read_bytes(), b"pinned gmp")
        self.assertEqual((self.stock / "lib/libgmp.a").read_bytes(), b"stock gmp")
        with self.assertRaisesRegex(BuildError, "new toolchain copy"):
            copy_toolchain(self.stock, self.copy, self.pinned, darwin=False)

    def test_refuses_a_second_gmp_or_a_link_out_of_the_copy(self):
        (self.stock / "lib/libgmp.so.10").write_bytes(b"shared")
        with self.assertRaisesRegex(BuildError, "only the pinned GMP archive"):
            copy_toolchain(self.stock, self.copy, self.pinned, darwin=False)
        (self.stock / "lib/libgmp.so.10").unlink()
        os.symlink(self.pinned, self.stock / "bin/outside")
        other = self.copy.with_name("second")
        with self.assertRaisesRegex(BuildError, "leaves the copy"):
            copy_toolchain(self.stock, other, self.pinned, darwin=False)


class Environment(unittest.TestCase):
    def test_refuses_flags_wrappers_and_linkers_that_bypass_the_receipt(self):
        refuse_ambient({"PATH": "/usr/bin", "RUSTFLAGS": ""})
        for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "RUSTC_WRAPPER",
                     "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
                     "RUSTC", "CARGO_BUILD_RUSTC", "CARGO_BUILD_TARGET", "CC", "AR", "LEAN_CC",
                     "LEAN_SYSROOT", "LEAN_PATH",
                     "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER", "CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS"):
            with self.subTest(name=name), self.assertRaisesRegex(BuildError, name):
                refuse_ambient({name: "set"})

    def test_cargo_and_the_shim_use_the_selected_tools_in_a_fresh_environment(self):
        paths = dict(HOME="/home/ci", CARGO_HOME="/cargo", TMPDIR="/scratch", CARGO_NET_OFFLINE="true")
        ambient = dict(paths, PATH="/other", RUSTC="", CC="", CARGO_PROFILE_RELEASE_LTO="off",
                       QLEISLI_KERNEL="/other/kernel", LIBRARY_PATH="/other/lib", MACOSX_DEPLOYMENT_TARGET="15.0")
        rust = Path("/rust/bin")
        expected = dict(paths, LC_ALL="C", PATH=f"{rust}:{SYSTEM_PATH}", RUSTC="/rust/bin/rustc",
                        CC="/usr/bin/cc", AR="/usr/bin/ar")
        self.assertEqual(cli_environment(ambient, rust, None), expected)
        self.assertEqual(cli_environment(ambient, rust, "15.0"), dict(expected, MACOSX_DEPLOYMENT_TARGET="15.0"))

    def test_macos_objcopy_uses_only_the_selected_toolchains_llvm(self):
        with tempfile.TemporaryDirectory() as directory:
            rust = Path(directory) / "bin"
            library = rust.parent / "lib"
            library.mkdir()
            key = "DYLD_FALLBACK_LIBRARY_PATH"
            self.assertNotIn(key, cli_environment({key: "/other"}, rust, "15.0"))
            (library / "libLLVM.dylib").touch()
            self.assertEqual(cli_environment({key: "/other"}, rust, "15.0")[key], str(library))
            self.assertNotIn(key, cli_environment({key: "/other"}, rust, None))


class CheckerReplay(unittest.TestCase):
    def test_source_rejection_in_the_selected_copy_prevents_lake_and_linking(self):
        work = Path("/work")
        prefix = work / "lean-toolchain"
        with (patch("build_paired_native.stage_checker"),
              patch("build_paired_native.source_paths"),
              patch("build_paired_native.stock_toolchain", return_value=(Path("/stock"), "4.35.0")),
              patch("build_paired_native.file_digest"),
              patch("build_paired_native.copy_toolchain"),
              patch("build_paired_native.runtime_gmp_imports"),
              patch("build_paired_native.audit", side_effect=ValueError("source rejected")) as check,
              patch("build_paired_native.run_logged") as run):
            with self.assertRaisesRegex(ValueError, "source rejected"):
                build_checker("a" * 40, work, work / "evidence", Path(PINNED), False, None, {"HOME": "/home"})
        run.assert_not_called()
        self.assertEqual(check.call_args.args, (work / "checker-source",))
        self.assertEqual(check.call_args.kwargs["expected_prefix"], prefix)
        self.assertEqual(check.call_args.kwargs["environment"]["PATH"], f"{prefix}/bin:{SYSTEM_PATH}")
        self.assertEqual(check.call_args.kwargs["original"], ROOT)

    def test_one_staged_source_audit_precedes_the_build_compiled_audit_and_both_replays(self):
        for change in (None, "before compiled audit", "after replay"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                staged = work / "checker-source"
                lake = work / "lean-toolchain/bin/lake"
                events = []
                review = object()
                environment = {}

                def source(path, **kwargs):
                    self.assertEqual((path, kwargs["original"], kwargs["expected_prefix"]),
                                     (staged, ROOT, work / "lean-toolchain"))
                    environment.update(kwargs["environment"])
                    events.append("source")
                    return review

                def command(argv, log, *, cwd, env):
                    self.assertEqual((argv[0], cwd, env), (str(lake), staged / "lean-kernel", environment))
                    events.append(argv[1:])
                    log.write_text("checked")

                def verify(path, report):
                    self.assertEqual((path, report), (staged, review))
                    phase = "before compiled audit" if len(events) == 2 else "after replay"
                    events.append(phase)
                    if change == phase:
                        raise ValueError("changed")

                with (patch("build_paired_native.stage_checker", return_value={"original": "bytes"}),
                      patch("build_paired_native.source_paths"),
                      patch("build_paired_native.stock_toolchain", return_value=(Path("/stock"), "4.35.0")),
                      patch("build_paired_native.file_digest"),
                      patch("build_paired_native.copy_toolchain"),
                      patch("build_paired_native.runtime_gmp_imports"),
                      patch("build_paired_native.audit", side_effect=source),
                      patch("build_paired_native.run_logged", side_effect=command),
                      patch("build_paired_native.verify_inputs", side_effect=verify),
                      patch("build_paired_native.verify_extracted_source") as extracted,
                      patch("build_paired_native.link_command") as link,
                      patch("build_paired_native.link_tokens"),
                      patch("build_paired_native.link_search")):
                    inputs = ("a" * 40, work, work, Path(PINNED), False, None, {"HOME": "/home"})
                    if change is None:
                        build_checker(*inputs)
                        extracted.assert_called_once_with({"original": "bytes"}, staged)
                        link.assert_called_once()
                    else:
                        with self.assertRaisesRegex(ValueError, "changed"):
                            build_checker(*inputs)
                        extracted.assert_not_called()
                        link.assert_not_called()
                expected = ["source", ["-v", "build", "QleisliKernel", "qleisli-kernel"],
                            "before compiled audit", ["env", "lean", "-DwarningAsError=true", "Audit.lean"],
                            ["env", "leanchecker", "--fresh", "QleisliKernel"],
                            ["env", "leanchecker", "--fresh", "Main"], "after replay"]
                self.assertEqual(events, expected[:3] if change == "before compiled audit" else expected)

    def test_replay_uses_the_staged_toolchain_and_stops_at_either_failure(self):
        kernel, evidence = Path("/stage/lean-kernel"), Path("/stage/evidence")
        lake, env = Path("/copy/bin/lake"), {"HOME": "/stage"}
        commands = [
            (["env", "lean", "-DwarningAsError=true", "Audit.lean"], "lean-audit.log"),
            (["env", "leanchecker", "--fresh", "QleisliKernel"], "lean-replay-QleisliKernel.log"),
            (["env", "leanchecker", "--fresh", "Main"], "lean-replay-Main.log"),
        ]
        for fail in (None, 0, 1, 2):
            with self.subTest(fail=fail):
                seen = []

                def run(command, log, *, cwd, env):
                    seen.append((command, log, cwd, env))
                    if fail == len(seen) - 1:
                        raise BuildError("audit or replay failed")

                with patch("build_paired_native.run_logged", side_effect=run):
                    if fail is None:
                        audit_checker(lake, kernel, evidence, env)
                    else:
                        with self.assertRaisesRegex(BuildError, "audit or replay failed"):
                            audit_checker(lake, kernel, evidence, env)
                stop = len(commands) if fail is None else fail + 1
                self.assertEqual(seen, [
                    ([str(lake), *args], evidence / log, kernel, env) for args, log in commands[:stop]
                ])


class CompilerSource(unittest.TestCase):
    MANIFEST = ('[package]\nname = "qleisli"\nversion = "0.3.2"\n\n[features]\npackaged-kernel = []\n'
                '\n[dependencies]\nqleisli-rinf-gmp = { path = "rinf-gmp/arithmetic" }\n')
    DIRECTORIES = {"src", "stdlib", "rinf-gmp/arithmetic", "rinf-gmp/backend"}

    def commit(self, root, manifest, omit=()):
        for name in COMPILER_INPUTS:
            if name in omit:
                continue
            path = root / name / "input" if name in self.DIRECTORIES else root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(manifest if name == "Cargo.toml" else name + "\n")
        (root / "unrelated.txt").write_text("not a compiler input\n")
        for name in ("lean-kernel/Audit.lean", "lean-kernel/Main.lean", *CHECKER_FIXTURES, *POLICY):
            if name in omit:
                continue
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)
        (root / ".gitignore").write_text("/lean-kernel/.lake/\n")
        for args in (("init", "-q"), ("add", "-A"),
                     ("-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
                      "commit", "-qm", "fixture")):
            subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)
        return subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], check=True,
                              capture_output=True, text=True).stdout.strip()

    def test_pair_refuses_dirty_checker_or_audit_before_building(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            self.commit(root, self.MANIFEST)
            args = SimpleNamespace(evidence=Path(directory))
            for name in ("lean-kernel/Main.lean", "lean-kernel/Audit.lean", *CHECKER_FIXTURES, *POLICY):
                with (self.subTest(name=name), patch("build_paired_native.ROOT", root),
                      patch("build_paired_native.build_checker") as build):
                    (root / name).write_text("uncommitted\n")
                    with self.assertRaisesRegex(DistributionError, "candidate is dirty"):
                        build_pair(args, {})
                    build.assert_not_called()
                    self.assertFalse((args.evidence / "paired-native-build.json").exists())
                    (root / name).write_text(name)

    def test_checker_staging_uses_the_commit_without_the_ignored_lake_cache(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            commit = self.commit(root, self.MANIFEST)
            staged = Path(directory) / "checker-source"
            cached = root / "lean-kernel" / CHECKER_BUILD
            cached.parent.mkdir(parents=True)
            cached.write_text("stale")
            (root / "lean-kernel/Audit.lean").write_text("changed")
            for name in (*CHECKER_FIXTURES, *POLICY):
                (root / name).write_text("local replacement")
            stage_checker(root, commit, staged)
            for name in ("lean-kernel/Main.lean", "lean-kernel/Audit.lean", *CHECKER_FIXTURES, *POLICY):
                self.assertEqual((staged / name).read_text(), name)
            self.assertFalse((staged / "lean-kernel/.lake").exists())

    def test_missing_external_fixture_in_commit_refuses_even_with_local_copy(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            name = next(f for f in CHECKER_FIXTURES if f.endswith("/project.qirf"))
            commit = self.commit(root, self.MANIFEST, omit=(name,))
            (root / name).write_text("not in commit")
            staged = Path(directory) / "checker-source"
            with self.assertRaisesRegex(BuildError, r"missing Lean inputs: .*project\.qirf"):
                stage_checker(root, commit, staged)
            self.assertFalse(staged.exists())

    def test_missing_structural_policy_never_uses_a_local_copy(self):
        for name in POLICY:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "repository"
                commit = self.commit(root, self.MANIFEST, omit=(name,))
                (root / name).write_text("local copy")
                staged = Path(directory) / "checker-source"
                with self.assertRaisesRegex(BuildError, "missing Lean inputs"):
                    stage_checker(root, commit, staged)
                self.assertFalse(staged.exists())

    def test_stages_the_exact_commit_inputs_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            commit = self.commit(root, self.MANIFEST)
            (root / "Cargo.toml").write_text("uncommitted\n")
            receipt = stage_compiler(root, commit, Path(directory) / "compiler")
            staged = Path(directory) / "compiler"
            self.assertEqual((staged / "Cargo.toml").read_text(), self.MANIFEST)
            self.assertTrue((staged / "rinf-gmp/backend/input").is_file())
            self.assertFalse((staged / "unrelated.txt").exists())
            self.assertEqual((receipt["format"], receipt["version"], receipt["product_version"],
                              receipt["source_commit"]), ("qleisli.cli-source", 1, "0.3.2", commit))

    def test_analysis_inputs_are_required_together_and_absent_from_historical_builds(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            earlier = self.commit(root, self.MANIFEST, omit=ANALYSIS_V035 + ANALYSIS_V036)
            staged = Path(directory) / "earlier"
            stage_compiler(root, earlier, staged)
            self.assertFalse((staged / "qdb").exists())
            incomplete = self.commit(root, self.MANIFEST, omit=("qdb/proof.py",))
            with self.assertRaisesRegex(BuildError, "missing compiler input: qdb/proof.py"):
                stage_compiler(root, incomplete, Path(directory) / "incomplete")

    def test_ordered_analysis_inputs_do_not_leak_into_older_relinks(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repository"
            earlier = self.commit(root, self.MANIFEST, omit=ANALYSIS_V036)
            stage_compiler(root, earlier, Path(directory) / "v035")
            self.assertTrue((Path(directory) / "v035/qdb/worker.py").is_file())
            self.assertFalse((Path(directory) / "v035/qdb/ordered.py").exists())
            incomplete = self.commit(root, self.MANIFEST, omit=("qdb/ordered.py",))
            with self.assertRaisesRegex(BuildError, "missing compiler input: qdb/ordered.py"):
                stage_compiler(root, incomplete, Path(directory) / "incomplete")

    def test_refuses_a_commit_without_the_reviewed_gmp_setup_or_an_input(self):
        for manifest, omit, message in (
                (self.MANIFEST.replace('path = "rinf-gmp/arithmetic"', 'path = "other"'), (),
                 "reviewed GMP and packaged-checker setup"),
                (self.MANIFEST, ("rinf-gmp/backend",), "missing compiler input: rinf-gmp/backend")):
            with self.subTest(message=message), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "repository"
                commit = self.commit(root, manifest, omit)
                with self.assertRaisesRegex((BuildError, DistributionError), message):
                    stage_compiler(root, commit, Path(directory) / "compiler")
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(BuildError, "exact Qleisli commit"):
                stage_compiler(Path(directory), "HEAD", Path(directory) / "compiler")


if __name__ == "__main__":
    unittest.main()
